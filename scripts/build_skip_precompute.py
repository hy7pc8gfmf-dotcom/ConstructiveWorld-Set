#!/usr/bin/env python3
# build-skip batch precompute for ci_build_live_cached.sh (20261229 seat: build批跳施工席).
#
# ONE python pass computes the SKIP/TODO verdict for every order.txt module, replacing
# the per-item spawned judgment (md5sum/cut/sort/md5sum per item ~= the ~40min process
# tax on a 1979-module order). The judgment semantics are a VERBATIM mirror of
# scripts/ci_build_live_cached.sh (line refs below are into the pre-patch file):
#   * order.txt parsing ............ :46-50 (loop-head copy :166-169): strip from first
#     '#', strip one trailing CR, skip empty; entry set = f minus trailing ".v".
#   * coqdep graph ................. :59-124: args = glob("LIVE/*.v") + existing
#     "LIVE/*/*.v" ([ -e ] filter, bash globs skip dotfiles), batched 150 per
#     invocation, `coqdep -Q LIVE ""`, stdout+stderr merged per batch; fail loud on
#     any batch rc!=0 (:78-87) or "has not been found in the loadpath" (:89-94);
#     DEPS_OF built from lines matching "LIVE/*.vo*:*" (:95-109); ORDER-MISSING
#     fail-fast (:110-121).
#   * fingerprints ................. :126-140: vo_md5 = memoised md5 of LIVE/<d>.vo
#     ("" when absent); closure_digest = md5 over sort -u of "<dep> <vo_md5>\n" lines,
#     "-" when the module has no tree-internal deps.
#   * load probe ................... :142-149: `Require <m>.` compiled by
#     coqc -native-compiler no -q -Q LIVE "" (legacy one-token sidecar migration).
#   * per-item decision tree ....... :185-207: skip iff .vo exists AND .vo newer than
#     .v AND own digest matches sidecar token 1 AND sidecar token 2 == closure digest
#     (or sidecar is legacy one-token and the load probe passes). why strings and the
#     STALE messages are byte-identical to the bash.
#   * mtime-suspect demotion ....... (SETCI-RSI-CIWATCHHEAL Rx-2a) after the skip
#     verdict above, one fail-safe guard re-checks the PRE-SEED SOURCE face (the dev
#     tree the workflow seed step copies from; seed cp lines :235-236 of
#     .github/workflows/set-ci-core.yml): if any direct dependency .vo is strictly
#     newer than this module's own .vo IN THAT FACE, the skip verdict is demoted to
#     TODO (counted todo_mtime_suspect) and the item re-runs the original loop body
#     instead of the lightweight branch. Why: the seed cp refreshes sandbox mtimes
#     (run-67 lesson: "seed cp refreshes mtimes") and destroys the source build
#     order, while a sidecar
#     re-stamped after the fact can certify a .vo whose binary linkage predates a
#     newer-generation dependency .vo (mixed-generation pair); dep-newer-than-own in
#     the source face is positive evidence of exactly that. Fail-safe direction only:
#     the demotion can only move an item from SKIP to TODO (more real compiles, zero
#     fewer checks); an absent or unreadable source face leaves every verdict
#     identical to the three-condition form.
#   * loop dynamics ................ :126 comment + :238 `unset VOMD5[$m]`: a
#     dependency that truly compiles mid-loop changes its .vo before its dependents
#     are judged ("deps are final when their dependents are processed"). A single
#     batch pass cannot know the post-compile .vo md5, so the old loop's observable
#     rule is mirrored structurally: a static-skip candidate with an upstream already
#     classified TODO is reclassified TODO. In the patched loop such items flow
#     through the UNTOUCHED original bash body, which re-derives the verdict with
#     post-compile state exactly as the pre-patch loop did -- including the
#     byte-identical-recompile corner where the original skip-check still fires
#     inside the body. The propagation therefore only routes items between the
#     lightweight branch and the original body; it never overrides the body.
# Counting contract: skip items take the lightweight (log+counter) branch; every
# TODO item runs the original compile path. todo_mtime_suspect counts the Rx-2a
# demotions; demoted items ride the original compile path like every other TODO.
# CACHE-BUILD-SUMMARY / CACHE-BUILD-DEPCHECK
# 口径 is decided by the bash loop exactly as before; this script only classifies.
# Outputs (repo root): _build_skip.txt  "<entry.v> <why>"  (skip set, order order)
#                      _build_todo.txt  "<entry.v>"         (compile set, order order)
#                      stdout summary line "SKIP-PRECOMPUTE: ..."
# Optional gate faces: --dump <file>       per-module "m cdig" (closure digest mirror)
#                      --dump-graph <file> per-module "m dep,dep,..." sorted
# Degradation contract (mirrors :78-94): on any coqdep failure this exits nonzero;
# the caller fails loud -- it refuses a degraded own-digest-only run.
import fnmatch
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

LIVE = "ConstructiveWorld_Live"
COQDEP_BATCH = 150  # :70 (20261203 ARG_MAX guard)
SKIP_FILE = "_build_skip.txt"
TODO_FILE = "_build_todo.txt"
# Rx-2a fourth-check face: the pre-seed SOURCE tree (dev tree) the workflow seed
# step copies from, in Windows-native form because this script runs under native
# python. Never the sandbox copy: the seed cp refreshes those mtimes. Override with
# SKIP_PRECOMPUTE_SOURCE_LIVE; a missing face leaves the fourth check inert.
SOURCE_LIVE = os.environ.get(
    "SKIP_PRECOMPUTE_SOURCE_LIVE",
    "D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live")


def md5_file(path):
    # mirror of `md5sum "$path" 2>/dev/null | cut -d' ' -f1` (:129, :185): "" on any failure
    try:
        h = hashlib.md5()
        with open(path, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return ""


def mtime_ns(path):
    # mirror of bash `[ a -nt b ]` (mtime compare; equal is NOT newer)
    try:
        return os.stat(path).st_mtime_ns
    except OSError:
        return None


def build_env():
    # mirror of :11-16 env derivation, applied to child processes even standalone
    env = dict(os.environ)
    coqc = env.get("COQC") or "D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqc.exe"
    coqdep = env.get("COQDEP") or (coqc[:-len("/coqc.exe")] + "/coqdep.exe"
                                   if coqc.endswith("/coqc.exe") else coqc + "/coqdep.exe")
    if coqc.endswith("/bin/coqc.exe"):
        root = coqc[:-len("/bin/coqc.exe")]
        env.setdefault("COQLIB", root + "/lib/coq")
    else:
        env.setdefault("COQLIB", "D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/lib/coq")
    env.setdefault("ROCQLIB", env["COQLIB"])
    return coqdep, coqc, env


def parse_order():
    # mirror of :46-50 / :166-169: '#'-comment strip, then one trailing CR strip, skip empty
    entries = []
    orderset = set()
    with open(os.path.join(LIVE, "order.txt"), "rb") as fh:
        for raw in fh.read().split(b"\n"):
            f = raw.decode("utf-8", "surrogateescape").split("#", 1)[0]
            if f.endswith("\r"):
                f = f[:-1]
            if f == "":
                continue
            entries.append(f)
            orderset.add(f[:-2] if f.endswith(".v") else f)
    return entries, orderset


def _bash_glob_v(dirpath, one_level):
    # bash `"$LIVE"/*.v` / `"$LIVE"/*/*.v`: dotfiles never match a glob; the one-level
    # form is existence-filtered with [ -e ] (:69) so it keeps any non-dot entry
    names = [n for n in os.listdir(dirpath) if not n.startswith(".")]
    if one_level:
        out = []
        for n in names:
            p = os.path.join(dirpath, n)
            if not os.path.isdir(p):
                continue
            for c in sorted(os.listdir(p)):
                if c.startswith(".") or not c.endswith(".v"):
                    continue
                cp = os.path.join(p, c)
                if os.path.exists(cp):  # :69 [ -e ] filter (file or dir)
                    out.append(cp)
        return sorted(out)
    return sorted(os.path.join(dirpath, n) for n in names if n.endswith(".v"))


def run_coqdep(coqdep, env):
    # mirror of :68-77: batches of 150, output = per-batch stdout+stderr merged with
    # newline joins (bash `2>&1` inside "$()" -- membership identical, interleave order
    # may differ; only presence checks and per-line parses consume it)
    args = _bash_glob_v(LIVE, one_level=False) + _bash_glob_v(LIVE, one_level=True)
    dep_out_parts = []
    dep_rc = 0
    for i in range(0, len(args), COQDEP_BATCH):
        chunk = args[i:i + COQDEP_BATCH]
        p = subprocess.run([coqdep, "-Q", LIVE, ""] + chunk,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
        if p.returncode != 0:
            dep_rc = p.returncode
        dep_out_parts.append(p.stdout.decode("utf-8", "replace"))
        dep_out_parts.append("\n")
        dep_out_parts.append(p.stderr.decode("utf-8", "replace"))
        dep_out_parts.append("\n")
    return "".join(dep_out_parts), dep_rc


def parse_deps(dep_out):
    # mirror of :95-109: whole-line pattern "LIVE/*.vo*:*"; tgt = first SPACE-token of
    # the pre-colon part (`%% *`), basename minus ".vo"; rhs tokens matching
    # "LIVE/*.vo" are deps, self-edges dropped. Dep sets are order-insensitive: the
    # bash digest sorts -u and ORDER-MISSING re-checks duplicates harmlessly.
    deps_of = {}
    for line in dep_out.split("\n"):
        if not fnmatch.fnmatch(line, LIVE + "/*.vo*:*"):
            continue
        lhs, _, rhs = line.partition(":")        # :97 up to FIRST colon
        lhs_t = lhs.partition(" ")[0]            # :98 first space-token
        tgt = lhs_t.rsplit("/", 1)[-1]
        if tgt.endswith(".vo"):
            tgt = tgt[:-3]
        deps_of.setdefault(tgt, set())
        for d in rhs.split():
            if fnmatch.fnmatch(d, LIVE + "/*.vo"):
                dm = d.rsplit("/", 1)[-1]
                if dm.endswith(".vo"):
                    dm = dm[:-3]
                if dm == tgt:
                    continue
                deps_of[tgt].add(dm)
    return deps_of


class Judge:
    # fingerprints :126-140 (memoised like the bash VOMD5 map)
    def __init__(self, deps_of):
        self.deps_of = deps_of
        self.vomd5 = {}
        self.srcmt = {}  # Rx-2a: memoised SOURCE-face mtimes (None = absent)

    def vo_md5(self, m):
        if m not in self.vomd5:
            self.vomd5[m] = md5_file(os.path.join(LIVE, m + ".vo"))
        return self.vomd5[m]

    def closure_digest(self, m):
        # :133-140: sorted -u deps, "<dep> <vo_md5>\n" lines; "-" when no deps
        acc = "".join("%s %s\n" % (d, self.vo_md5(d)) for d in sorted(self.deps_of.get(m, ())))
        if acc == "":
            return "-"
        return hashlib.md5(acc.encode("utf-8")).hexdigest()

    def src_mtime(self, m):
        # Rx-2a fourth check: mtime of SOURCE_LIVE/<m>.vo, i.e. the pre-seed source
        # face, never the sandbox copy (the seed cp refreshes those). None = the
        # face or the file is absent: no evidence, and the check must not demote.
        if m not in self.srcmt:
            self.srcmt[m] = mtime_ns(os.path.join(SOURCE_LIVE, m + ".vo"))
        return self.srcmt[m]

    def mtime_suspect(self, m):
        # true iff some direct dependency .vo is strictly newer than this module's
        # own .vo in the SOURCE face (bash -nt semantics: equal is NOT newer).
        # Demoting such skip candidates is the only effect; a False leaves the
        # three-condition verdict untouched, so the skip set can only shrink.
        own = self.src_mtime(m)
        if own is None:
            return False
        for d in self.deps_of.get(m, ()):
            dmt = self.src_mtime(d)
            if dmt is not None and dmt > own:
                return True
        return False

    def probe_load_ok(self, m, coqc, env):
        # :142-149 -- verdict-only mirror; the sidecar writeback stays with the caller
        probe_dir = tempfile.mkdtemp(prefix="_build_probe_py_")
        try:
            pv = os.path.join(probe_dir, "_probe.v")
            with open(pv, "w", encoding="ascii", newline="\n") as fh:
                fh.write("Require %s.\n" % m)
            p = subprocess.run([coqc, "-native-compiler", "no", "-q", "-Q", LIVE, "", pv],
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
            return p.returncode == 0
        finally:
            shutil.rmtree(probe_dir, ignore_errors=True)


def sidecar_tokens(sc_path):
    # mirror of :187-188 `[ -f "$sc" ] && read -r sc_own sc_dep _ < "$sc"`:
    # FIRST line only; IFS split on space/tab runs (leading/trailing dropped);
    # CR is NOT IFS whitespace -- a "tok\r" token keeps its CR (never matches a digest)
    sc_own = sc_dep = ""
    try:
        with open(sc_path, "rb") as fh:
            first = fh.read(1 << 16).split(b"\n", 1)[0]
    except OSError:
        return "", ""
    toks = [t for t in first.replace(b"\t", b" ").split(b" ") if t != b""]
    if len(toks) >= 1:
        sc_own = toks[0].decode("utf-8", "surrogateescape")
    if len(toks) >= 2:
        sc_dep = toks[1].decode("utf-8", "surrogateescape")
    return sc_own, sc_dep


def main():
    dump_path = None
    dump_graph_path = None
    argv = sys.argv[1:]
    i = 0
    while i < len(argv):
        if argv[i] == "--dump" and i + 1 < len(argv):
            dump_path = argv[i + 1]
            i += 2
        elif argv[i] == "--dump-graph" and i + 1 < len(argv):
            dump_graph_path = argv[i + 1]
            i += 2
        else:
            print("SKIP-PRECOMPUTE-FAIL: unknown argument %r" % argv[i])
            return 1
    if not os.path.isdir(LIVE):
        print("SKIP-PRECOMPUTE-FAIL: %s missing" % LIVE)
        return 1

    coqdep, coqc, env = build_env()
    if not os.path.isfile(coqdep):
        print("SKIP-PRECOMPUTE-FAIL: coqdep not found: %s" % coqdep)
        return 1

    entries, orderset = parse_order()

    dep_out, dep_rc = run_coqdep(coqdep, env)
    if dep_rc != 0:  # mirror :78-87 (fail loud, never degrade to own-digest-only)
        print("SKIP-PRECOMPUTE-FAIL: DEP-PRECHECK coqdep rc=%d -- closure fingerprint unavailable" % dep_rc)
        for l in dep_out.split("\n")[-10:]:
            print(l)
        return 1
    if "has not been found in the loadpath" in dep_out:  # mirror :89-94
        print("SKIP-PRECOMPUTE-FAIL: MISSING-DEP -- coqdep cannot locate required libraries")
        for line in dep_out.split("\n"):
            if "has not been found in the loadpath" in line:
                print("  " + line)
        return 1
    deps_of = parse_deps(dep_out)

    # mirror :110-121 ORDER-MISSING (defense in depth; the bash precheck exits first)
    for m in sorted(orderset):
        for d in sorted(deps_of.get(m, ())):
            if d not in orderset and os.path.isfile(os.path.join(LIVE, d + ".v")):
                print("SKIP-PRECOMPUTE-FAIL: ORDER-MISSING -- %s.v is in the tree and required by %s but absent from order.txt" % (d, m))
                return 1

    judge = Judge(deps_of)

    # Per-item verdicts in order.txt order, mirroring :185-207, plus the loop-dynamics
    # propagation (:126/:238): a dep classified TODO means its .vo WILL differ by the
    # time the dependent is judged, so the dependent is routed to the original body.
    skip_rows = []        # (entry, why) fast-path skip
    todo_rows = []        # entry, compile path
    cnt = {"plain": 0, "stale_closure": 0, "stale_legacy": 0, "missing_v": 0,
           "mtime_suspect": 0}
    skip_direct = 0
    skip_legacy_probe = 0
    propagated = 0
    legacy_writeback = 0
    todo_set = set()
    digests = {}
    for f in entries:
        m = f[:-2] if f.endswith(".v") else f
        vf = os.path.join(LIVE, f)
        if not os.path.isfile(vf):  # loop body :170-174 handles: BUILD-FAIL, fail=1
            todo_rows.append(f)
            todo_set.add(m)
            cnt["missing_v"] += 1
            continue
        v = os.path.join(LIVE, m + ".vo")
        sc = os.path.join(LIVE, "_" + m + ".vobuild.md5")
        cur = md5_file(vf)
        cdig = judge.closure_digest(m)
        digests[m] = cdig
        sc_own, sc_dep = sidecar_tokens(sc)
        deps_here = deps_of.get(m, ())
        verdict = None  # "skip <why>" | "stale_closure" | "stale_legacy" | None=plain todo
        if (os.path.isfile(v) and mtime_ns(v) > mtime_ns(vf) and cur != "" and sc_own == cur):
            if sc_dep == cdig:                       # :193-194
                verdict = "skip vo-newer+digest+closure"
            elif sc_dep == "":                       # :195-201 legacy one-token sidecar
                if any(d in todo_set for d in deps_here):
                    # upstream rebuilt before this item's loop position: the probe
                    # would load against the rebuilt .vo and fail (:200 message)
                    verdict = "stale_legacy"
                elif judge.probe_load_ok(m, coqc, env):
                    verdict = "skip legacy-sidecar load-validated"
                    try:
                        # :197 sidecar migration write; a failed redirection in the
                        # bash (missing parent dir) simply leaves no sidecar either
                        with open(sc, "w", newline="\n") as fh:
                            fh.write("%s %s\n" % (cur, cdig))
                        legacy_writeback += 1
                    except OSError:
                        pass
                else:
                    verdict = "stale_legacy"
            else:                                    # :203-205
                verdict = "stale_closure"
        if verdict is None:                          # plain todo: original compile path
            todo_rows.append(f)
            todo_set.add(m)
            cnt["plain"] += 1
        elif verdict.startswith("stale_"):
            todo_rows.append(f)
            todo_set.add(m)
            cnt[verdict] += 1
        elif any(d in todo_set for d in deps_here):
            # dynamics propagation: reclassified TODO; the original body re-derives
            # the verdict (normally its :203-205/:200 STALE branch, stale counter
            # included; byte-identical upstream recompiles still skip inside the body)
            todo_rows.append(f)
            todo_set.add(m)
            propagated += 1
            cnt["stale_legacy" if sc_dep == "" else "stale_closure"] += 1
        elif judge.mtime_suspect(m):
            # Rx-2a demotion (fail-safe: only ever converts a would-be SKIP into a
            # TODO; the verdicts above are untouched). The item re-runs the original
            # loop body, which re-derives the verdict on the sandbox state exactly
            # as pre-patch; todo_mtime_suspect counts the demotion.
            todo_rows.append(f)
            todo_set.add(m)
            cnt["mtime_suspect"] += 1
        else:
            skip_rows.append((f, verdict[len("skip "):]))
            if verdict.startswith("skip legacy"):
                skip_legacy_probe += 1
            else:
                skip_direct += 1

    with open(SKIP_FILE, "w", newline="\n") as fh:
        for f, why in skip_rows:
            fh.write("%s %s\n" % (f, why))
    with open(TODO_FILE, "w", newline="\n") as fh:
        for f in todo_rows:
            fh.write("%s\n" % f)
    if dump_path:
        with open(dump_path, "w", newline="\n") as fh:
            for f in entries:
                m = f[:-2] if f.endswith(".v") else f
                if m in digests:
                    fh.write("%s %s\n" % (m, digests[m]))
    if dump_graph_path:
        with open(dump_graph_path, "w", newline="\n") as fh:
            for m in sorted(deps_of):
                fh.write("%s %s\n" % (m, ",".join(sorted(deps_of[m]))))

    print("SKIP-PRECOMPUTE-DEP: graph_nodes=%d order_entries=%d" % (len(deps_of), len(entries)))
    print("SKIP-PRECOMPUTE: order=%d skip=%d todo=%d todo_plain=%d todo_stale_closure=%d "
          "todo_stale_legacy=%d missing_v=%d skip_direct=%d skip_legacy_probe=%d propagated=%d "
          "legacy_sidecar_writeback=%d todo_mtime_suspect=%d" % (
              len(entries), len(skip_rows), len(todo_rows),
              cnt["plain"], cnt["stale_closure"], cnt["stale_legacy"], cnt["missing_v"],
              skip_direct, skip_legacy_probe, propagated, legacy_writeback,
              cnt["mtime_suspect"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
