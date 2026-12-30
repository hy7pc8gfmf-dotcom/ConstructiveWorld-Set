# -*- coding: utf-8 -*-
# vo_key_cache.py — content-addressed vo cache (SETCI-RSI-SKIPRESTORE-002, user order 20261230:
# abolish the sidecar ledger, compile in the trust cache).
#
# The product is addressed by its inputs' fingerprint:
#   key = md5("<md5 of stem.v>|<closure digest>")
#   closure digest = md5("<dep> <dep vo md5>\n" lines over sorted direct deps) or "-" when none
#   (identical formula to scripts/build_skip_precompute.py Judge + ci_build_live_cached.sh).
# A cache entry _vocache/<key>.vo is exactly "the vo compiled from these inputs" - there is no
# external state ledger to desync; concurrent writers never conflict (same key = same content).
#
# Subcommands:
#   migrate             census the cache face against current-input keys WITHOUT blessing
#                       anything (Rx-4a: flat <stem>.vo products carry no compile provenance,
#                       so entries grow only from furnace rc0 keyed stores; still run at
#                       furnace seed over the sandbox; declined products are counted)
#   prune [--days 30]   delete cache entries older than N days
#   abolish-sidecars    delete legacy *.vobuild.md5 sidecars (they are dead after the skip
#                       judgment switched to keyed lookups)
import subprocess, sys, os, hashlib, io, time
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "scripts" else os.path.dirname(os.path.abspath(__file__))
LIVE = os.path.join(REPO, "ConstructiveWorld_Live")
CACHE = os.path.join(LIVE, "_vocache")
BIN = r"D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin"
COQD = os.path.join(BIN, "coqdep.exe")
os.environ["PATH"] = BIN + os.pathsep + r"C:/Program Files/Git/mingw64/bin" + os.pathsep + os.environ.get("PATH", "")

vomd5 = {}
def vo_md5(m):
    if m not in vomd5:
        p = os.path.join(LIVE, m + ".vo")
        vomd5[m] = hashlib.md5(io.open(p, "rb").read()).hexdigest() if os.path.exists(p) else ""
    return vomd5[m]

def graph():
    vfiles = sorted(f for f in os.listdir(LIVE) if f.endswith(".v"))
    deps_of = {}
    CHUNK = 150  # argv 32K CreateProcess cap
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
    return deps_of

def key_of(stem, deps):
    own = hashlib.md5(io.open(os.path.join(LIVE, stem + ".v"), "rb").read()).hexdigest()
    acc = "".join("%s %s\n" % (d, vo_md5(d)) for d in sorted(deps))
    cdig = hashlib.md5(acc.encode("utf-8")).hexdigest() if acc else "-"
    return hashlib.md5(("%s|%s" % (own, cdig)).encode()).hexdigest()

def migrate():
    # SETCI-RSI-CIWATCHHEAL Rx-4a (triage receipt _receipt_ciwatch_triage_r4.json P3):
    # the bless face is restricted to the furnace-produced keyed face itself. A flat
    # <stem>.vo carries no compile provenance: a dev-tree product can predate a newer
    # generation of one of its dependency .vo files, and copying it in under
    # key_of(current inputs) would mint a false "compiled from these inputs" entry
    # (the #162 wound: migrate blessed a stale-generation planb3_g1_g2_design.vo; the
    # keyed lookup then skipped it and the consumer cascade died on Require-load).
    # So migrate no longer copies product bytes: a key already covered by the cache
    # face is counted as had; a key missing from it with a flat product on disk is
    # counted as declined_flat and that item compiles honestly against the current
    # dependency chain (the driver keyed lookup misses and any tear self-consumes in
    # the furnace). Fail-safe direction only: the cache can never grow from unproven
    # products, so the downstream skip set can only shrink, never widen.
    os.makedirs(CACHE, exist_ok=True)
    deps_of = graph()
    stored = 0  # Rx-4a: the bless face is gone; the field stays so the furnace-log line keeps its shape
    had = declined_flat = 0
    for m, ds in sorted(deps_of.items()):
        k = key_of(m, ds)
        if os.path.exists(os.path.join(CACHE, k + ".vo")):
            had += 1
        elif os.path.exists(os.path.join(LIVE, m + ".vo")):
            declined_flat += 1
    print("VOKEYCACHE-MIGRATE stored=%d had=%d declined_flat=%d entries_now=%d" % (stored, had, declined_flat, len(os.listdir(CACHE))))

def prune(days):
    cut = time.time() - days * 86400
    removed = 0
    for f in os.listdir(CACHE):
        p = os.path.join(CACHE, f)
        if os.path.getmtime(p) < cut:
            os.remove(p)
            removed += 1
    print("VOKEYCACHE-PRUNE removed=%d entries_now=%d" % (removed, len(os.listdir(CACHE))))

def abolish():
    removed = 0
    for f in os.listdir(LIVE):
        if f.endswith(".vobuild.md5"):
            os.remove(os.path.join(LIVE, f))
            removed += 1
    print("VOKEYCACHE-ABOLISH-SIDECARS removed=%d" % removed)

argv = sys.argv[1:]
cmd = argv[0] if argv else "migrate"
if cmd == "migrate":
    migrate()
elif cmd == "prune":
    days = 30
    if "--days" in argv:
        days = int(argv[argv.index("--days") + 1])
    prune(days)
elif cmd == "abolish-sidecars":
    abolish()
else:
    print("usage: vo_key_cache.py migrate|prune [--days N]|abolish-sidecars")
    sys.exit(2)
