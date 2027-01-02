# -*- coding: utf-8 -*-
# extraction_freeze.py — deterministic frozen-extraction zip builder (SETCI-RSI-FRZ-001)
# Members: extraction/modules/**/*.ml|.mli (skip .tmp.*) + extraction/rounds/* (fp-skip ledger).
# Determinism: sorted paths, fixed date_time 1980-01-01, ZIP_DEFLATED -> byte-identical reruns
# for identical member bytes. Output: frozen-cache/extraction_frozen.zip + FROZEN-MANIFEST.md.
# Regeneration law (K-rhythm): re-run when accumulated extraction churn exceeds the K threshold;
# each regen rewrites zip+manifest in ONE commit so the yml seed step's pinned-md5 check stays valid.
import zipfile, hashlib, os, sys, io, time
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "scripts" else os.path.dirname(os.path.abspath(__file__))
EXTR = os.path.join(REPO, "extraction")
OUT_DIR = os.path.join(REPO, "frozen-cache")
OUT_ZIP = os.path.join(OUT_DIR, "extraction_frozen.zip")

members = []
for root, dirs, files in os.walk(os.path.join(EXTR, "modules")):
    for f in sorted(files):
        if not (f.endswith(".ml") or f.endswith(".mli")):
            continue
        if f.startswith(".tmp.") or f.startswith("tmp"):
            continue
        rel = os.path.relpath(os.path.join(root, f), EXTR).replace("\\", "/")
        members.append(rel)
for root, dirs, files in os.walk(os.path.join(EXTR, "rounds")):
    for f in sorted(files):
        rel = os.path.relpath(os.path.join(root, f), EXTR).replace("\\", "/")
        members.append(rel)
members.sort()

os.makedirs(OUT_DIR, exist_ok=True)
with zipfile.ZipFile(OUT_ZIP, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
    for rel in members:
        src = os.path.join(EXTR, rel)
        info = zipfile.ZipInfo(rel, date_time=(1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        with io.open(src, "rb") as fh:
            z.writestr(info, fh.read())

md5 = hashlib.md5(io.open(OUT_ZIP, "rb").read()).hexdigest()
n_mod = sum(1 for m in members if m.startswith("modules/"))
n_rounds = sum(1 for m in members if m.startswith("rounds/"))

# ---- SETCI-RSI-FRZ-002 (20270103): tree_fp + per-module SOURCE-MD5 registration.
# tree_fp = sha256 over the sorted "name.v md5hex" lines of every tree .v at
# mint time.  The gate7 driver's tree_fp face compares this against the live
# tree: match -> the whole extraction stage carries over from the frozen
# account (sources byte-identical to the green anchor that minted the zip);
# mismatch -> the normal per-module closure-fp path (fail-safe).
vdir = os.path.join(REPO, "ConstructiveWorld_Live")
src_lines = []
for name in sorted(f for f in os.listdir(vdir) if f.endswith(".v")):
    md = hashlib.md5(open(os.path.join(vdir, name), "rb").read()).hexdigest()
    src_lines.append("%s %s" % (name, md))
tf = hashlib.sha256()
for sl in src_lines:
    tf.update((sl + "\n").encode())
tree_fp = tf.hexdigest()
io.open(os.path.join(OUT_DIR, "SOURCE-MD5.txt"), "w", encoding="utf-8",
        newline="\n").write("\n".join(src_lines) + "\n")

manifest = (
    "# FROZEN-MANIFEST (SETCI-RSI-FRZ-001; deterministic; regen via scripts/extraction_freeze.py)\n"
    "zip: frozen-cache/extraction_frozen.zip\n"
    "zip_md5: %s\n"
    "members: %d (modules=%d extraction .ml/.mli, rounds=%d fp-skip ledger files)\n"
    "generated_utc: %s\n"
    "consume: yml seed step verifies zip md5 against this pin, then unzips into sandbox extraction/\n"
    "  (cold face only: sandbox extraction/modules sparse or rounds absent).\n"
    "  gate7 fingerprint-skip then mass-skips unchanged modules per the restored rounds ledger.\n"
    "regen_law: K-rhythm — re-freeze in ONE commit (zip+manifest together) when extraction churn\n"
    "  since last freeze exceeds the threshold; pinned md5 below must always match the zip bytes.\n"
    "tree_fp: %s\n"
    "source_md5_count: %d\n"
    "source_md5_file: frozen-cache/SOURCE-MD5.txt\n"
) % (md5, len(members), n_mod, n_rounds, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
     tree_fp, len(src_lines))
io.open(os.path.join(OUT_DIR, "FROZEN-MANIFEST.md"), "w", encoding="utf-8", newline="\n").write(manifest)
print("FREEZE-OK zip=%s md5=%s members=%d (modules=%d rounds=%d) size=%d tree_fp=%s" % (
    OUT_ZIP, md5, len(members), n_mod, n_rounds, os.path.getsize(OUT_ZIP), tree_fp[:12]))
