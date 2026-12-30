# -*- coding: utf-8 -*-
# seed_sidecars.py — regenerate vo-build sidecars over the SEEDED sandbox state (SETCI-RSI-SKIPRESTORE-001).
#
# Disease: the trust-cache seed copies .vo + sidecars from the dev-tree mirror, but multiple
# writers (local closure rebuilds, wave batteries) recompile .vo files WITHOUT maintaining
# sidecars; the seeded sidecars then mismatch the seeded vos and the skip precompute marks
# hundreds of healthy files STALE (furnace #158: skip=1160 stale_closure=852 -> 632 cold
# compiles, 10-12h furnaces). The three-shortcut skip is not broken - its ledger was.
#
# Fix: after seeding, recompute EVERY sidecar from the seeded state itself:
#   sc_own = md5(<stem>.v)            (unchanged semantics)
#   sc_dep = md5("dep vo_md5" lines)  (closure digest over the seeded vos, same formula as
#                                      scripts/build_skip_precompute.py Judge.closure_digest)
# Skip coherence is restored in one stroke; genuine stale-generation pairs still surface at
# compile time and are handled by the build-loop inconsistent-assumptions self-heal (r1 patch).
# Run AFTER the seed copy + purges, BEFORE build skip precompute.
import subprocess, sys, os, hashlib, io
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "scripts" else os.path.dirname(os.path.abspath(__file__))
LIVE = os.path.join(REPO, "ConstructiveWorld_Live")
BIN = r"D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin"
COQD = os.path.join(BIN, "coqdep.exe")
os.environ["PATH"] = BIN + os.pathsep + r"C:/Program Files/Git/mingw64/bin" + os.pathsep + os.environ.get("PATH", "")

vfiles = sorted(f for f in os.listdir(LIVE) if f.endswith(".v"))
deps_of = {}
CHUNK = 150  # argv 32K CreateProcess cap: 2016 files in one call = spawn refusal (coqchk -admit precedent)
for i in range(0, len(vfiles), CHUNK):
    batch = vfiles[i:i + CHUNK]
    r = subprocess.run([COQD, "-Q", "ConstructiveWorld_Live", "", *[os.path.join("ConstructiveWorld_Live", f) for f in batch]],
                       cwd=REPO, capture_output=True, timeout=1200)
    out = (r.stdout or b"").decode("utf-8", "replace")
    for line in out.splitlines():
        if ":" not in line or not line.startswith("ConstructiveWorld_Live"):
            continue
        lhs, _, rhs = line.partition(":")
        tgt = lhs.partition(" ")[0].rsplit("/", 1)[-1]
        if tgt.endswith(".vo"):
            tgt = tgt[:-3]
        deps_of.setdefault(tgt, set())
        for tok in rhs.split():
            if tok.startswith("ConstructiveWorld_Live") and tok.endswith(".vo"):
                dm = tok.rsplit("/", 1)[-1][:-3]
                if dm != tgt:
                    deps_of[tgt].add(dm)

vomd5 = {}
def vo_md5(m):
    if m not in vomd5:
        p = os.path.join(LIVE, m + ".vo")
        vomd5[m] = hashlib.md5(io.open(p, "rb").read()).hexdigest() if os.path.exists(p) else ""
    return vomd5[m]

written, skipped_novo = 0, 0
for m, ds in sorted(deps_of.items()):
    vf = os.path.join(LIVE, m + ".v")
    if not os.path.exists(vf):
        continue
    acc = "".join("%s %s\n" % (d, vo_md5(d)) for d in sorted(ds))
    cdig = hashlib.md5(acc.encode("utf-8")).hexdigest() if acc else "-"
    own = hashlib.md5(io.open(vf, "rb").read()).hexdigest()
    sc = os.path.join(LIVE, "_" + m + ".vobuild.md5")
    io.open(sc, "w", encoding="ascii", newline="\n").write("%s %s\n" % (own, cdig))
    written += 1
for f in os.listdir(LIVE):
    if f.endswith(".vo"):
        stem = f[:-3]
        if stem not in deps_of and os.path.exists(os.path.join(LIVE, stem + ".v")):
            own = hashlib.md5(io.open(os.path.join(LIVE, stem + ".v"), "rb").read()).hexdigest()
            io.open(os.path.join(LIVE, "_" + stem + ".vobuild.md5"), "w", encoding="ascii", newline="\n").write("%s -\n" % own)
            skipped_novo += 1
print("SEED-SIDECAR-REGEN: written=%d zero-dep=%d graph_nodes=%d" % (written, skipped_novo, len(deps_of)))
