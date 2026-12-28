#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ANCH-INHERIT-001 C-1 · coqchk 双通道决策引擎（20261229）
========================================================
双通道语义（用户裁 20261228/29，CI_Set.md §十五 D-N1 ①）：
  锚炉（anchor）= 全树 kernel 认证，语义零变动，重铸 verdict 账；
  常规炉（incremental）= 只 kernel 重验「变动 vo ∪ 新 vo ∪ 其消费闭包 ∪ 金丝雀」，
  其余模块凭 verdict 账继承（.vo md5 位等 ⇒ 上轮 kernel 认证位有效）。

两个子命令：

  decide（默认）：
    python coqchk_incremental.py --tree ConstructiveWorld_Live \
        --order ConstructiveWorld_Live/order.txt \
        --ledger extraction/coqchk/verdict_ledger.json \
        --out ConstructiveWorld_Live/_coqchk_reverify.txt
    读账 diff → 写重验清单 → stdout 契约行：
      COQCHK-INCR-DECISION reverify=N inherited=M total=T mode=incremental|anchor
    防呆：账缺失/损坏/形状非法/gate_ver 异代/任一 .vo 缺 .v/order.txt 缺席
          —— 任一输入不完备即回退 mode=anchor 全树（只收紧不放松，禁弱化）。

  merge（由 ci_coqchk_live_parallel.sh 在道全过后调用）：
    python coqchk_incremental.py merge --tree ... --ledger ... \
        [--modules-file F] --run-id "$RUN_ID"
    原子合并账（同卷 tmp + os.replace rename）：
      重验件更新 {vo_md5, verdict:'ok', run:$RUN_ID}；继承件原样保留。
    --modules-file 缺省 = 全树皆重验件（锚炉/回退炉语义，账由此播种）。
    stdout 契约行：COQCHK-INCREMENTAL reverify=N inherited=M

账格式（种子步依赖·共享契约）：
  {"version":1,"gate_ver":"c1","entries":{模块名:{"vo_md5":"...","verdict":"ok","run":148}}}

安全方向律（本脚本全程遵守）：
  一切不确定（输入缺失、形状存疑、图不完整）都倒向「多验」——
  消费闭包取保守上界（注释中的 Require 词面也计边、dotted 名做前缀匹配），
  继承只对「账面 md5 与盘面 md5 位等 且 verdict=ok 且 .v/.vo 齐备」的模块放行。
"""
import argparse
import hashlib
import json
import os
import re
import sys

LEDGER_VERSION = 1
GATE_VER = "c1"

# ---- Require 图扫描（保守上界方向）------------------------------------------
# 全文扫描（非逐行）：vernacular 可跨行（Require\nImport Foo.），
# 逐行会漏真边=欠近似=弱化；全文扫描连注释里的 Require 词面也计边=超近似=安全。
REQUIRE_RE = re.compile(r"\bRequire\b")
NAME_TOK_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*")
SEGMENT_MAX = 2000  # Require 后读到句点/截断的最远距离（防病态文件失控）


def md5_of_file(path):
    h = hashlib.md5()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def scan_tree(tree):
    """返回 (modules 排序清单, md5s{mod}, vo_without_v 排序清单)。模块名=文件基名，
    下划线开头（内部产物）与现役脚本同款排除（scripts/ci_coqchk_live_parallel.sh L30）。"""
    modules, md5s, no_v = [], {}, []
    for name in sorted(os.listdir(tree)):
        if not name.endswith(".vo"):
            continue
        mod = name[:-3]
        if mod.startswith("_"):
            continue
        modules.append(mod)
        md5s[mod] = md5_of_file(os.path.join(tree, name))
        if not os.path.isfile(os.path.join(tree, mod + ".v")):
            no_v.append(mod)
    return modules, md5s, no_v


def order_stems(order_path):
    """order.txt 行形如 `Stem.v#R###-hash`（与 set-ci-core.yml 播种步同款解析：
    去 # 注释尾、去空行/注释行，stem 去掉 .v 后缀=模块基名）。返回基名有序清单。"""
    stems = []
    with open(order_path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            row = line.split("#", 1)[0].strip()
            if not row:
                continue
            stem = row[:-2] if row.endswith(".v") else row
            stems.append(stem)
    return stems


def require_graph(tree, modules):
    """反查用 Require 图。requires[M]=M 的 Require 目标（限定树内模块名）。
    dotted 名做前缀匹配（A.B.C → A.B → A），首个命中树内模块者计边——超近似方向。
    返回 (requires, corrupt_files)：corrupt 非空=图不完整，调用方回退 anchor。"""
    modset = set(modules)
    requires = {m: set() for m in modules}
    corrupt = []
    for mod in modules:
        path = os.path.join(tree, mod + ".v")
        try:
            with open(path, encoding="utf-8", errors="replace") as f:
                text = f.read()
        except OSError as e:
            corrupt.append(f"{mod}.v: {e}")
            continue
        pos = 0
        while True:
            m = REQUIRE_RE.search(text, pos)
            if m is None:
                break
            seg_end = min(len(text), m.end() + SEGMENT_MAX)
            dot = text.find(".", m.end(), seg_end)
            segment = text[m.end(): dot + 1 if dot != -1 else seg_end]
            for tok in NAME_TOK_RE.findall(segment):
                if tok in modset:
                    requires[mod].add(tok)
                    continue
                parts = tok.split(".")
                hit = None
                for k in range(len(parts) - 1, 0, -1):
                    cand = ".".join(parts[:k])
                    if cand in modset:
                        hit = cand
                        break
                if hit is not None:
                    requires[mod].add(hit)
            pos = m.end()
    return requires, corrupt


def consumer_closure(seeds, requires):
    """消费闭包：反边 BFS——直接/传递 Require 了 seeds 的模块并集（seeds 自含）。"""
    consumers = {}
    for m, reqs in requires.items():
        for r in reqs:
            consumers.setdefault(r, set()).add(m)
    closure = set(seeds)
    frontier = list(seeds)
    while frontier:
        nxt = []
        for s in frontier:
            for c in consumers.get(s, ()):  # c Requires s
                if c not in closure:
                    closure.add(c)
                    nxt.append(c)
        frontier = nxt
    return closure


def load_ledger(path):
    """返回 (ledger dict|None, reason)。None+reason=不可继承，须回退 anchor。"""
    if not os.path.isfile(path):
        return None, "ledger-missing"
    try:
        with open(path, encoding="utf-8") as f:
            ledger = json.load(f)
    except (OSError, ValueError) as e:
        return None, f"ledger-unreadable: {e}"
    if not isinstance(ledger, dict):
        return None, "ledger-shape: root not an object"
    if ledger.get("version") != LEDGER_VERSION:
        return None, f"ledger-version: {ledger.get('version')!r} != {LEDGER_VERSION}"
    if ledger.get("gate_ver") != GATE_VER:
        return None, f"ledger-gate-ver: {ledger.get('gate_ver')!r} != {GATE_VER}（异代 verdict 禁继承）"
    entries = ledger.get("entries")
    if not isinstance(entries, dict):
        return None, "ledger-shape: entries not an object"
    return ledger, None


def write_ledger_atomic(ledger, path):
    """同卷 tmp + os.replace：torn 文件永不落正本（EXTRACTION-PERSIST v5 E-3 同律）。"""
    d = os.path.dirname(os.path.abspath(path))
    os.makedirs(d, exist_ok=True)
    tmp = os.path.join(d, f".verdict_ledger.json.tmp.{os.getpid()}")
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(ledger, f, ensure_ascii=False, indent=1, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def cmd_decide(args):
    tree, ledger_path, out = args.tree, args.ledger, args.out
    if not os.path.isdir(tree):
        print(f"COQCHK-INCR-FAIL: tree dir missing: {tree}", file=sys.stderr)
        return 2

    modules, md5s, no_v = scan_tree(tree)
    if not modules:
        print("COQCHK-INCR-FAIL: zero certifiable .vo modules in tree (build step missing?)", file=sys.stderr)
        return 2

    def anchor(reason):
        # 防呆回退：任何输入不完备都判 anchor 全树（只收紧不放松）。
        for m in sorted(no_v):
            print(f"COQCHK-INCR-WARN: .vo without .v: {m}")
        print(f"COQCHK-INCR-FALLBACK: {reason}")
        with open(out, "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(modules) + "\n")
        print(f"COQCHK-INCR-DECISION reverify={len(modules)} inherited=0 "
              f"total={len(modules)} mode=anchor")
        return 0

    if no_v:
        return anchor("vo-without-v: require graph would be incomplete (under-approximation forbidden)")
    requires, corrupt = require_graph(tree, modules)
    if corrupt:
        return anchor(f"require-graph incomplete: {corrupt[:3]}")

    if not os.path.isfile(args.order):
        return anchor(f"order.txt missing: {args.order}")
    stems = order_stems(args.order)
    if not stems:
        return anchor(f"order.txt parsed to zero rows: {args.order}")
    canary = []
    for s in stems[:5] + stems[-5:]:
        if s in md5s and s not in canary:
            canary.append(s)
    if len(canary) < 10:
        print(f"COQCHK-INCR-WARN: canary shrank to {len(canary)}/10 "
              f"(order rows absent from vo surface)")

    ledger, reason = load_ledger(ledger_path)
    if ledger is None:
        return anchor(reason)
    entries = ledger["entries"]

    changed, new = [], []
    for m in modules:
        e = entries.get(m)
        if not isinstance(e, dict):
            new.append(m)          # 账无此件=新 vo
            continue
        if e.get("verdict") != "ok" or e.get("vo_md5") != md5s[m]:
            changed.append(m)      # verdict 非 ok 或 md5 位异=变动 vo（形状存疑同倒向重验）
    seeds = sorted(set(changed) | set(new))
    closure = consumer_closure(seeds, requires)
    reverify = sorted(set(closure) | set(canary))
    inherited = sorted(set(modules) - set(reverify))

    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(reverify) + "\n")
    print(f"COQCHK-INCR-FACTS changed={len(changed)} new={len(new)} "
          f"closure={len(closure)} canary={len(canary)}")
    print(f"COQCHK-INCR-DECISION reverify={len(reverify)} inherited={len(inherited)} "
          f"total={len(modules)} mode=incremental")
    return 0


def cmd_merge(args):
    tree, ledger_path = args.tree, args.ledger
    if not os.path.isdir(tree):
        print("COQCHK-LEDGER-MERGE-FAIL: tree dir missing", file=sys.stderr)
        return 2
    modules, md5s, _ = scan_tree(tree)
    if not modules:
        print("COQCHK-LEDGER-MERGE-FAIL: zero .vo modules in tree", file=sys.stderr)
        return 2
    modset = set(modules)

    reverified = modules  # 缺省=全树皆重验件（锚炉/回退炉=账播种）
    if args.modules_file:
        listed = []
        with open(args.modules_file, encoding="utf-8", errors="replace") as f:
            for line in f:
                m = line.strip()
                if not m or m.startswith("#"):
                    continue
                listed.append(m)
        bad = [m for m in listed if m not in modset or m.startswith("_")]
        if not listed:
            print("COQCHK-LEDGER-MERGE-FAIL: modules-file empty", file=sys.stderr)
            return 2
        if bad:
            print(f"COQCHK-LEDGER-MERGE-FAIL: modules-file lists {len(bad)} unknown/undistributable modules: {bad[:5]}", file=sys.stderr)
            return 2
        reverified = listed

    reverified_set = set(reverified)
    inherited = [m for m in modules if m not in reverified_set]

    ledger = None
    if args.modules_file:
        # 增量炉：账必须已存在且可继承（决策步已把关；此处不一致=管线缺陷，fail-loud）
        ledger, reason = load_ledger(ledger_path)
        if ledger is None:
            print(f"COQCHK-LEDGER-MERGE-FAIL: incremental merge needs a valid ledger, got {reason}", file=sys.stderr)
            return 2
        missing_inherited = [m for m in inherited if m not in ledger["entries"]
                             or not isinstance(ledger["entries"][m], dict)]
        if missing_inherited:
            print("COQCHK-LEDGER-MERGE-FAIL: inherited modules without ledger entry "
                  f"(decision/merge disagree): {missing_inherited[:5]}", file=sys.stderr)
            return 2
    else:
        # 锚炉：账可缺（首播）/可损坏（重建）——全树重验事实整体重铸
        ledger, reason = load_ledger(ledger_path)
        if ledger is None:
            ledger = {"version": LEDGER_VERSION, "gate_ver": GATE_VER, "entries": {}}

    entries = ledger["entries"]
    pruned = 0
    for m in sorted(entries.keys()):
        if m not in modset:
            del entries[m]     # 已撤件：账面退役（决策面只看在树模块，撤账只为账实相符）
            pruned += 1
    run_id = int(args.run_id) if str(args.run_id).isdigit() else args.run_id
    for m in reverified:
        entries[m] = {"vo_md5": md5s[m], "verdict": "ok", "run": run_id}
    # 继承件：原样保留（不重写 vo_md5/verdict/run——继承语义=上轮 kernel 认证位有效）

    write_ledger_atomic(ledger, ledger_path)
    print(f"COQCHK-INCREMENTAL reverify={len(reverified)} inherited={len(inherited)}")
    print(f"COQCHK-LEDGER-MERGED path={ledger_path} entries={len(entries)} "
          f"pruned_withdrawn={pruned} run={run_id} "
          f"mode={'incremental' if args.modules_file else 'anchor'}")
    return 0


def main():
    ap = argparse.ArgumentParser(description="ANCH-INHERIT-001 coqchk dual-channel engine")
    ap.add_argument("cmd", nargs="?", default="decide", choices=["decide", "merge"])
    ap.add_argument("--tree", default="ConstructiveWorld_Live")
    ap.add_argument("--order", default=None,
                    help="default: <tree>/order.txt")
    ap.add_argument("--ledger", default="extraction/coqchk/verdict_ledger.json")
    ap.add_argument("--out", default=None,
                    help="decide: reverify list path (default <tree>/_coqchk_reverify.txt)")
    ap.add_argument("--modules-file", default=None,
                    help="merge: the reverify list decided this round; absent = anchor (whole tree)")
    ap.add_argument("--run-id", default="0", help="merge: run id stamped into reverified entries")
    args = ap.parse_args()
    args.order = args.order or os.path.join(args.tree, "order.txt")
    args.out = args.out or os.path.join(args.tree, "_coqchk_reverify.txt")
    if args.cmd == "merge":
        return cmd_merge(args)
    return cmd_decide(args)


if __name__ == "__main__":
    sys.exit(main())
