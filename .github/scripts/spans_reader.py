#!/usr/bin/env python3
# SETCI-LHFRUIT-001 T2/F1 patch-spans-reader: spans Gantt overlap table.
# In: spans.jsonl lines "TS\tEVENT\t[module]" (writer: set-ci-core.yml harvest
# step) + rounds/gate7-*.json per-round summaries (writer: gate7
# --extraction-dir) + spans-gate7.jsonl JSON spans (v7 E-6 face, fields
# phase/start/end/dur_s/detail; consumed only on explicit --spans).
# Out: ONE merged markdown Gantt table to STDOUT ONLY
# (zero disk writes, record-only, never gates): harvest-leg vs gate7-leg,
# two UTC wall clocks side by side, overlap/clock-skew made visible so the
# "2+3=8h" account reconciles. Absent inputs are loud but stay rc0.
import argparse
import glob
import json
import sys
from datetime import datetime, timezone

SPAN_FACES = ("ConstructiveWorld_Live/extraction/rounds/spans.jsonl",   # local-dev face
              "extraction/rounds/spans.jsonl")                          # CI repo-root face
ROUND_FACES = ("ConstructiveWorld_Live/extraction/rounds/gate7-*.json",
               "extraction/rounds/gate7-*.json")


def _ts(s):
    for f in ("%Y-%m-%dT%H:%M:%SZ", "%Y%m%dT%H%M%SZ"):
        try:
            return datetime.strptime(s, f).replace(tzinfo=timezone.utc)
        except ValueError:
            pass
    raise ValueError("bad ts %r" % s)


def _fmt(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ") if t else "-"


def parse_lines(lines):
    """Pair *-start/*-end keyed by event base + module; leftovers loud.
    v7: also accepts the gate7 E-6 JSON face (one COMPLETED span per line,
    fields exactly phase/start/end/dur_s/detail -- writer: gate7_extract_run
    span_write, extraction/rounds/spans-gate7.jsonl), rendered as its own leg
    without touching the -start/-end pairing face."""
    rows, opens = [], {}
    for ln in lines:
        if ln.lstrip().startswith("{"):
            try:
                r = json.loads(ln)
                t0 = _ts(str(r["start"]))
                t1 = _ts(str(r["end"])) if r.get("end") else None
                dur = r.get("dur_s")
                if dur is None and t1 is not None:
                    dur = (t1 - t0).total_seconds()
                rows.append(("gate7-span-leg", str(r["phase"]),
                             str(r.get("detail") or "-"), t0, t1, dur))
            except (ValueError, KeyError, TypeError) as e:
                print("SPAN-SKIP: malformed json span %r (%s)" % (ln[:60], e))
            continue
        f = ln.split()  # writer (yml echo) emits spaces; tabs accepted alike
        if not ln.strip():
            continue
        if len(f) < 2:
            print("SPAN-SKIP: malformed line %r" % ln)
            continue
        t, ev, mod = _ts(f[0]), f[1], (f[2] if len(f) > 2 else "-")
        if ev.endswith("-start"):
            opens[ev[:-6] + "|" + mod] = (t, ev[:-6], mod)
        elif ev.endswith("-end") and (ev[:-4] + "|" + mod) in opens:
            t0, base, m = opens.pop(ev[:-4] + "|" + mod)
            rows.append(("harvest-leg", base, m, t0, t, (t - t0).total_seconds()))
        else:
            rows.append(("harvest-leg", ev, mod, t, None, None))  # point / unpaired-end
    rows += [("harvest-leg", b + "(unclosed)", m, t0, None, None)
             for t0, b, m in opens.values()]
    return sorted(rows, key=lambda r: (r[3], r[1]))


def collect(span_faces, round_faces):
    rows = []
    for p in span_faces:
        try:
            lines = open(p, encoding="utf-8").read().splitlines()
        except OSError:
            continue
        print("SOURCE: spans.jsonl face=%s lines=%d" % (p, len(lines)))
        rows += parse_lines(lines)
        break
    else:
        print("SPANS-ABSENT: no spans.jsonl on any known face (0 events yet)")
    for pat in round_faces:
        hits = sorted(glob.glob(pat))
        if not hits:
            continue
        print("SOURCE: rounds face=%s files=%d" % (pat, len(hits)))
        for p in hits:
            try:
                r = json.loads(open(p, encoding="utf-8").read())
                rows.append(("gate7-leg", "gate7-round",
                             "ver=%s mods=%s skip=%s cold=%s (%s)" % (
                                 r.get("gate_ver"), r.get("modules_total"),
                                 r.get("skip_hits"), r.get("cold"), p),
                             _ts(str(r.get("ts"))), None, None))
            except (OSError, ValueError) as e:
                print("ROUND-SKIP: %s (%s)" % (p, e))
        break
    else:
        print("ROUNDS-ABSENT: no gate7-*.json on any known face")
    return sorted(rows, key=lambda r: (r[3], r[0]))


def render(rows):
    g7 = [r[3] for r in rows if r[0] == "gate7-leg"]
    out = ["## spans Gantt overlap (UTC; harvest-leg vs gate7-leg, two wall clocks)", "",
           "| leg | phase | module/source | t0(UTC) | t1(UTC) | dur(s) | overlap |",
           "|---|---|---|---|---|---|---|"]
    for leg, ph, src, t0, t1, d in rows:
        ov = next(("gate7-round@%s inside" % _fmt(r) for r in g7
                   if leg != "gate7-leg" and t0 <= r <= (t1 or t0)), "")
        out.append("| %s | %s | %s | %s | %s | %s | %s |" % (
            leg, ph, src, _fmt(t0), _fmt(t1), "-" if d is None else "%.0f" % d, ov))
    if rows:
        wall = (max(r[4] or r[3] for r in rows) - min(r[3] for r in rows)).total_seconds()
        legs = sum(r[5] or 0 for r in rows)
        out += ["", "WALL-RECON: wall-span=%.0fs sum-leg-durs=%.0fs%s" % (
            wall, legs, " -> concurrent legs / clock skew (the 2+3=8h face)"
            if wall > legs + 1 else " -> serial, consistent")]
    else:
        out += ["", "NO-DATA: nothing to tabulate (both faces absent)"]
    return out


def selftest():
    sample = ["2026-12-21T00:00:00Z\tspan-harvest-start",
              "2026-12-21T00:02:30Z\tspan-harvest-end",
              "2026-12-21T00:01:15Z\tspan-gate7-start\tCI"]  # 3-line synthetic
    txt = "\n".join(render(parse_lines(sample)))
    print(txt)
    ok = all(m in txt for m in ("| leg |", "150", "unclosed", "2026-12-21T00:00:00Z"))
    print("SELFTEST: %s" % ("PASS" if ok else "FAIL: marker missing"))
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description="spans Gantt overlap reader (stdout only)")
    ap.add_argument("--spans", action="append", default=[],
                    help="explicit spans.jsonl path (repeatable; overrides faces)")
    ap.add_argument("--rounds-glob", action="append", default=[],
                    help="explicit gate7-*.json glob (repeatable; overrides faces)")
    ap.add_argument("--selftest", action="store_true",
                    help="in-memory synthetic 3-line sample, rc0 on pass")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    print("\n".join(render(collect(a.spans or list(SPAN_FACES),
                                   a.rounds_glob or list(ROUND_FACES)))))
    return 0  # record-only: absent data is loud but never gates


if __name__ == "__main__":
    sys.exit(main())
