"""gen_vo_harvest_manifest.py -- per-file fingerprint manifest for the vo
trust-cache artifact (20261205 design ruling: the cache is published on EVERY
run outcome; whole-run green confers tree-level certification, not cache
membership).

For every ConstructiveWorld_Live/*.vo this records the content-addressed facts
a remote consumer needs before ingesting:
  module     stem
  v_md5      md5 of the current .v source
  vo_md5     md5 of the product
  header_ok  first 8 bytes == Rocq 9.3 magic 43 6f 71 21 00 01 60 bc
  sidecar    own-md5 token of the compile-time sidecar ("" when absent;
             presence of a matching sidecar is the rc=0 certificate)
  registered True when the stem has an order.txt row

Exit codes: 0 always (record-only; the gates themselves stay in the build/gate
steps). The manifest is advisory metadata for harvest admission, not a gate.
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

MAGIC = bytes.fromhex("436f7121000160bc")


def md5(p: Path) -> str:
    h = hashlib.md5()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def registered_stems(order: Path) -> set:
    out = set()
    for line in order.read_text(encoding="utf-8", errors="replace").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        base = s.split("#", 1)[0].strip()
        if base.endswith(".v"):
            out.add(base[:-2])
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", default="ConstructiveWorld_Live")
    ap.add_argument("--order", default="ConstructiveWorld_Live/order.txt")
    ap.add_argument("--json", required=True)
    a = ap.parse_args()
    tree, order = Path(a.tree), Path(a.order)
    reg = registered_stems(order) if order.exists() else set()
    rows = []
    for vo in sorted(tree.glob("*.vo")):
        stem = vo.stem
        vp = tree / (stem + ".v")
        sc = tree / ("_" + stem + ".vobuild.md5")
        header = vo.read_bytes()[:8]
        own = ""
        if sc.exists():
            m = re.match(r"([0-9a-f]{32})", sc.read_text(encoding="utf-8", errors="replace"))
            own = m.group(1) if m else ""
        rows.append({
            "module": stem,
            "v_md5": md5(vp) if vp.exists() else "",
            "vo_md5": md5(vo),
            "header_ok": header == MAGIC,
            "sidecar": own,
            "registered": stem in reg,
        })
    doc = {
        "magic": MAGIC.hex(),
        "tree": str(tree),
        "count": len(rows),
        "rows": rows,
    }
    Path(a.json).write_text(json.dumps(doc, ensure_ascii=False, indent=1), encoding="utf-8")
    ok = sum(1 for r in rows if r["header_ok"] and r["sidecar"] and r["registered"])
    print("VO-HARVEST-MANIFEST: rows=%d fully-certified=%d -> %s" % (len(rows), ok, a.json))
    return 0


if __name__ == "__main__":
    sys.exit(main())
