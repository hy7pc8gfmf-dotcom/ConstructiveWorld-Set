#!/usr/bin/env python3
"""preflight_set.py -- fast screens for the PR lane (born-clean preflight).

Four screens, cheap-first; any red exits 1 and writes preflight_report.json
so the workflow stops before the 50-minute full-tree certification:

  S1 registry screens (seconds, text-only)
     - order.txt line count == tree .v count == _CoqProject count
     - every order line matches the anchor format
     - no ghost lines (order row without a file), no orphans (file without a row)
  S2 dependency closure (seconds, text-only)
     - every module required by the PR's new pieces exists in the registry
  S3 source-face word scan (seconds)
     - new pieces must not contain Obj.magic / Admitted / admit / Axiom
       (source-face; the extraction-face scan is S4)
  S4 new-piece extraction sweep (minutes; bounded)
     - compile the closure pieces needed by the new pieces (cap 25; above the
       cap this screen is skipped with an explicit note -- fail-open, S1-S3
       still hold), then run the official gate7 driver restricted to the new
       pieces: any Obj.magic in the extracted face = born-dirty, exit 1

New pieces = PR files with status added/modified and suffix .v (API list).
Everything else on the tree is trusted main-era content.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import urllib.request

REPO = "hy7pc8gfmf-dotcom/ConstructiveWorld-Set"
GATES = os.path.join("scripts", "gates", "gate7_extract_run.py")


def log(m):
    print(m, flush=True)


def gh_api(path, token):
    req = urllib.request.Request("https://api.github.com" + path)
    req.add_header("Authorization", "Bearer " + token)
    req.add_header("Accept", "application/vnd.github+json")
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.loads(r.read().decode())


def new_pieces(pr, token):
    files = gh_api("/repos/%s/pulls/%d/files?per_page=100" % (REPO, pr), token)
    out = []
    for f in files:
        name = f.get("filename", "")
        if name.endswith(".v") and f.get("status") in ("added", "modified", "changed"):
            out.append(os.path.basename(name)[:-2])
    return out


def read_lines(path):
    return open(path, "rb").read().decode("utf-8", errors="replace").splitlines()


def s1_registry(tree, out, reds):
    order_path = os.path.join(tree, "order.txt")
    coprj_path = os.path.join(tree, "_CoqProject")
    order = [l for l in read_lines(order_path) if l.strip()]
    coprj = [l.strip() for l in read_lines(coprj_path) if l.strip()]
    vs = sorted(f for f in os.listdir(tree) if f.endswith(".v"))
    anchors = {}
    fmt = re.compile(r"^(\S+\.v)#R\d+-[0-9A-Za-z_-]+$")  # suffix segments (r2ta/g1w era anchors) are legal
    bad_fmt = [l for l in order if not fmt.match(l)]
    if bad_fmt:
        reds.append({"screen": "S1", "what": "anchor format violations",
                     "detail": bad_fmt[:8]})
    for l in order:
        m = fmt.match(l)
        if m:
            anchors[m.group(1)] = l
    ghosts = [s for s in anchors if not os.path.exists(os.path.join(tree, s))]
    orphans = [v for v in vs if v not in anchors]
    if ghosts:
        reds.append({"screen": "S1", "what": "ghost registry rows (row, no file)",
                     "detail": ghosts[:8]})
    if orphans:
        reds.append({"screen": "S1", "what": "orphan sources (file, no row)",
                     "detail": orphans[:8]})
    if not (len(order) == len(vs) == len(coprj)):
        reds.append({"screen": "S1",
                     "what": "registry face mismatch: order=%d tree=%d _CoqProject=%d"
                             % (len(order), len(vs), len(coprj)),
                     "detail": []})
    coprj_set = set(coprj)
    missing_coprj = [v for v in vs if v not in coprj_set]
    if missing_coprj:
        reds.append({"screen": "S1", "what": "stems missing from _CoqProject",
                     "detail": missing_coprj[:8]})
    out.append({"screen": "S1", "order": len(order), "tree": len(vs),
                "coprj": len(coprj), "ghosts": len(ghosts),
                "orphans": len(orphans)})
    return anchors


def requires_of(path):
    mods = []
    pat = re.compile(r"(?:^|\s)(?:From\s+\S+\s+)?Require(?:\s+Import|\s+Export)?\s+(.+?)\.\s*(?:\(\*.*)?$")
    for ln in open(path, encoding="utf-8", errors="replace"):
        s = ln.strip()
        if s.startswith("From Stdlib"):
            continue  # stdlib modules never live on the tree
        s = re.sub(r"\([^)]*\)", "", s)  # drop (Import: members...) -- members are names, not modules
        m = pat.match(s)
        if m:
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
                mods.append(tok)
    return mods


def s2_closure(tree, pieces, anchors, out, reds):
    misses = {}
    for p in pieces:
        path = os.path.join(tree, p + ".v")
        for mod in requires_of(path):
            if mod + ".v" not in anchors:
                misses.setdefault(p, []).append(mod)
    if misses:
        reds.append({"screen": "S2", "what": "required module not in registry",
                     "detail": ["%s -> %s" % (k, v) for k, v in list(misses.items())[:8]]})
    out.append({"screen": "S2", "pieces": len(pieces), "missing": len(misses)})
    return misses


def s3_source_scan(tree, pieces, out, reds):
    pat = re.compile(r"Obj\.magic|\bAdmitted\b|\badmit\b|\bAxiom\b")
    comment = re.compile(r"\(\*.*?\*\)", re.S)
    hits = {}
    for p in pieces:
        path = os.path.join(tree, p + ".v")
        raw = open(path, encoding="utf-8", errors="replace").read()
        clean = comment.sub("", raw)  # prose like "Axiom-free" in comments must not trigger
        found = []
        for i, ln in enumerate(clean.split("\n"), 1):
            if pat.search(ln):
                found.append("~L%d" % i)
        if found:
            hits[p] = found[:5]
    if hits:
        reds.append({"screen": "S3", "what": "source-face poison words (magic/admit/axiom)",
                     "detail": ["%s @ %s" % (k, ",".join(v)) for k, v in hits.items()]})
    out.append({"screen": "S3", "hit_pieces": len(hits)})
    return hits


def compile_piece(coqc, tree, stem, workdir):
    cmd = [coqc, "-native-compiler", "no", "-q", "-Q", tree, "", stem + ".v"]
    r = subprocess.run(cmd, cwd=tree, capture_output=True, timeout=900)
    return r.returncode, (r.stdout + r.stderr).decode("utf-8", errors="replace")[-800:]


def s4_extraction(tree, pieces, coqc, out, reds):
    """Compile the new pieces (their deps arrive from the compile of earlier
    closure members in registry order), then run the official gate7 driver
    restricted to the new pieces. Cap: if the compile order must build more
    than 25 pieces to satisfy the closure, skip with a note (fail-open)."""
    if not pieces:
        out.append({"screen": "S4", "skipped": "no new pieces"})
        return
    anchors = {}
    fmt = re.compile(r"^(\S+\.v)#R\d+-[0-9A-Za-z_-]+$")  # suffix segments (r2ta/g1w era anchors) are legal
    for l in read_lines(os.path.join(tree, "order.txt")):
        m = fmt.match(l)
        if m:
            anchors[m.group(1)] = None
    order_stems = [s[:-2] for s in anchors]
    # transitive closure over Require lines (sources are all on the tree)
    need = set(pieces)
    stack = list(pieces)
    while stack:
        cur = stack.pop()
        for mod in requires_of(os.path.join(tree, cur + ".v")):
            if mod + ".v" in anchors and mod not in need:
                need.add(mod)
                stack.append(mod)
    build_order = [s for s in order_stems if s in need]
    if len(build_order) > 25:
        out.append({"screen": "S4", "skipped":
                    "closure too large (%d pieces) - full sweep left to the "
                    "certification lane" % len(build_order)})
        return
    fails = []
    for stem in build_order:
        rc, tail = compile_piece(coqc, tree, stem, tree)
        if rc != 0:
            fails.append({"stem": stem, "rc": rc, "tail": tail[-300:]})
            reds.append({"screen": "S4",
                         "what": "compile failure (dependency or piece)",
                         "detail": [fails[-1]["stem"]]})
            break
    if fails:
        out.append({"screen": "S4", "built": build_order.index(fails[0]["stem"]),
                    "of": len(build_order), "failed_at": fails[0]["stem"]})
        return
    # gate7 driver restricted to the new pieces (official census mode, no gate)
    order_path = os.path.join(tree, "order.txt")
    with open(order_path, "a", encoding="utf-8", newline="\n") as f:
        for p in pieces:
            f.write(p + ".v#R-PREFLIGHT-\n")
        scan_order = order_path + ".preflight"
    with open(scan_order, "w", encoding="utf-8", newline="\n") as f:
        for p in pieces:
            f.write(p + ".v#R-PREFLIGHT-\n")
    cmd = [sys.executable, GATES, "--tree", tree, "--order", scan_order,
           "--workdir", "_preflight_g7w", "--coqc", coqc,
           "--json", "preflight_g7.json"]
    r = subprocess.run(cmd, cwd=tree, capture_output=True, timeout=1800)
    txt = (r.stdout + r.stderr).decode("utf-8", errors="replace")
    dirty = []
    for ln in txt.splitlines():
        m = re.search(r"GATE7 \[\d+/\d+\] (\S+) names=\d+ rc=(\S+) magic=(\S+) missing=(\S+)", ln)
        if m:
            stem, rc_s, magic, missing = m.groups()
            if magic not in ("0/0", "None/None") or rc_s not in ("0", "None"):
                dirty.append({"stem": stem, "rc": rc_s, "magic": magic})
    if dirty:
        reds.append({"screen": "S4", "what": "extraction-face Obj.magic (born-dirty)",
                     "detail": ["%s magic=%s rc=%s" % (d["stem"], d["magic"], d["rc"])
                                for d in dirty]})
    out.append({"screen": "S4", "built": len(build_order),
                "scanned": len(pieces), "dirty": len(dirty)})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pr", type=int, required=True)
    ap.add_argument("--tree", default="ConstructiveWorld_Live")
    ap.add_argument("--coqc", required=True)
    ap.add_argument("--json", default="preflight_report.json")
    a = ap.parse_args()

    token = os.environ.get("GITHUB_TOKEN", "")
    pieces = new_pieces(a.pr, token) if token else []
    if not pieces:
        log("PREFLIGHT: no new pieces detected (or no token) - nothing to screen")
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump({"screens": [], "reds": [], "note": "no new pieces"}, f, indent=1)
        return 0
    log("PREFLIGHT: new pieces (%d): %s" % (len(pieces), ", ".join(pieces)))

    out, reds = [], []
    anchors = s1_registry(a.tree, out, reds)
    s2_closure(a.tree, pieces, anchors, out, reds)
    s3_source_scan(a.tree, pieces, out, reds)
    if not reds:  # S4 only when the cheap screens are clean
        s4_extraction(a.tree, pieces, a.coqc, out, reds)
    else:
        out.append({"screen": "S4", "skipped": "earlier screens red"})

    with open(a.json, "w", encoding="utf-8") as f:
        json.dump({"screens": out, "reds": reds, "verdict":
                   "RED" if reds else "GREEN"}, f, indent=1)
    for s in out:
        log("PREFLIGHT " + json.dumps(s))
    for r0 in reds:
        log("PREFLIGHT-RED " + json.dumps(r0))
    log("PREFLIGHT-VERDICT: %s" % ("RED" if reds else "GREEN"))
    return 1 if reds else 0


if __name__ == "__main__":
    sys.exit(main())
