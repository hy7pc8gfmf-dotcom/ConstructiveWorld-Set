# -*- coding: utf-8 -*-
"""G7FP-INHERIT-001 seed-baseline guard (20270101).

Decides whether the gate7 extraction gate may consume the SEEDED fresh
fingerprint account (extraction/gate7_extract_baseline.next.json, restored
by the seed block from the real cache face) instead of the COMMITTED
scripts/gates/gate7_extract_baseline.json.

Red-round partial-account guard: the seeded account is consumed only when
it parses, carries >= 2000 module entries and the driver's own GATE_VER
(g7fp2).  Exit 0 = consume the seeded account; exit 1 = the committed
baseline stays authoritative.  Never writes anything (read-only gate).
"""
import json
import sys

GATE_VER = "g7fp2"
MIN_ENTRIES = 2000
SEEDED = "extraction/gate7_extract_baseline.next.json"


def main():
    try:
        with open(SEEDED, encoding="utf-8") as f:
            d = json.load(f)
        mods = d.get("modules") or {}
        if isinstance(mods, dict) and len(mods) >= MIN_ENTRIES and d.get("gate_ver") == GATE_VER:
            print("G7FP-INHERIT: seeded fresh account accepted (%d entries, gate_ver %s)" % (len(mods), GATE_VER))
            return 0
        print("G7FP-INHERIT: seeded account incomplete (entries=%s gate_ver=%s) - committed baseline authoritative"
              % (len(mods) if isinstance(mods, dict) else "?", d.get("gate_ver")))
        return 1
    except FileNotFoundError:
        print("G7FP-INHERIT: seeded account absent - committed baseline authoritative")
        return 1
    except Exception as e:
        print("G7FP-INHERIT: seeded account unreadable (%r) - committed baseline authoritative" % e)
        return 1


if __name__ == "__main__":
    sys.exit(main())
