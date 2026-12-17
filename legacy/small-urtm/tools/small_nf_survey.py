#!/usr/bin/env python3
"""T3（小さい URTM の非存在）の下調べ: (m,n) の正規形の RTM の表を標本に取り、(3,2) の証明の段階 1 の
証明書（窓の外への訪問の模様が有限集合で閉じる。`lean/URTM/ThreeCheck.lean` の check3）と、
段階 2 の安い帰着（群 A: 入る規則の無い状態、群 B: 初めにしか居られない状態、群 C: 0 シフトで入られる状態）で
残る表の割合を測る。**層 3 の見積もり**（Python の写しで、Lean の検査ではない）。

正規形（`ThreeEnum.lean` の一般化）: 働く状態 0..m−1、記号 0..n−1。欄は状態 i・記号 s で i*n+s 番目。
符号 0 は「規則が無い」、符号 c ≥ 1 は c−1 = n*j + t として「t を書き、状態 j へ入る」。
状態 j へ入る向きは D[j] ∈ {L,Z,R}（可逆性から状態ごとに 1 つ）。0 でない符号は重ならない（可逆性）。
表の数は (部分単射 mn→mn の数)·3^m。(3,2): 13,327·27 = 359,829、(4,2): 116,780,049、(3,3): 474,447,078。

    python3 small_nf_survey.py --m 3 --n 2 --sample 2000 --seed 1          # 標本
    python3 small_nf_survey.py --m 3 --n 2 --validate ../lean/URTM/ThreeExc.lean --sample 3000
        # (3,2) で Lean の例外の鍵（excKeys）と、check3 が立たない表の一致を確かめる
"""
import argparse
import json
import random
import re
import sys
import time
from collections import Counter

L, Z, R = -1, 0, 1
DIRS = [L, Z, R]
VISIT_FUEL = 16
CLOSURE_FUEL = 12


# ---------------------------------------------------------------- 表
def realize(es, D, m, n):
    """{(state, sym): (write, dir, next)}。"""
    tbl = {}
    for idx, c in enumerate(es):
        if c:
            j, t = divmod(c - 1, n)
            tbl[(idx // n, idx % n)] = (t, D[j], j)
    return tbl


def mirror(tbl):
    return {k: (t, -d, q) for k, (t, d, q) in tbl.items()}


# ---------------------------------------------------------------- 訪問（ThreeCheck.visitAux の写し）
def shift_match(x1, x2, lo):
    s1, p1, t1 = x1
    s2, p2, t2 = x2
    if not (s1 == s2 and p1 <= p2 and 1 <= lo <= p1):
        return False
    delta = p2 - p1
    nn = max(len(t1) + 1, len(t2) + 1)
    g = lambda t, i: t[i] if 0 <= i < len(t) else 0  # noqa: E731
    return all(g(t1, lo - 1 + i) == g(t2, lo - 1 + delta + i) for i in range(nn))


def trim(t):
    t = list(t)
    while t and t[-1] == 0:
        t.pop()
    return tuple(t)


def visit(tbl, e, P, fuel=None):
    fuel = VISIT_FUEL if fuel is None else fuel
    x = (e, 1, tuple(P))
    hist = []        # [(conf, minpos)]、新しい順
    k, mp = 0, 1
    for _ in range(fuel):
        st, pos, tape = x
        sym = tape[pos - 1] if pos - 1 < len(tape) else 0
        r = tbl.get((st, sym))
        if r is None:
            return ("halt", k, mp)
        t, d, q = r
        tape2 = list(tape)
        if pos - 1 < len(tape2):
            tape2[pos - 1] = t
        else:
            tape2 += [0] * (pos - 1 - len(tape2)) + [t]
        npos = pos + d
        y = (q, npos, tuple(tape2))
        if npos == 0:
            return ("ret", q, trim(tape2), k + 1, mp)
        hist = [(c, min(mn, npos)) for c, mn in [(x, pos)] + hist]
        if any(shift_match(c, y, min(mn, npos)) for c, mn in hist):
            return ("div",)
        x = y
        k += 1
        mp = max(mp, npos)
    return ("unk",)


def entR(tbl):
    return [q for (t, d, q) in tbl.values() if d == R]


def self_only(tbl, e):
    return all(q != e or p == e for (p, s), (t, d, q) in tbl.items())


def ent_ok(tbl, e, P):
    return (not self_only(tbl, e)) or len(P) == 0


def out_mp(o):
    if o[0] == "ret":
        return o[4]
    if o[0] == "halt":
        return o[2]
    return 0


def closure(tbl):
    C = [()]
    work = [()]
    M = 1
    ents = entR(tbl)
    for _ in range(CLOSURE_FUEL):
        if not work:
            return C, M
        P = work.pop(0)
        outs = [visit(tbl, e, P) for e in ents if ent_ok(tbl, e, P)]
        if any(o[0] == "unk" for o in outs):
            return None
        new = []
        for o in outs:
            if o[0] == "ret" and o[2] not in C and o[2] not in new:
                new.append(o[2])
        M = max([M, len(P)] + [out_mp(o) for o in outs])
        work += new
        C += new
    return None if work else (C, M)


def closedR(tbl, C, M):
    if () not in C:
        return False
    ents = entR(tbl)
    for P in C:
        if len(P) > M:
            return False
        for e in ents:
            if not ent_ok(tbl, e, P):
                continue
            o = visit(tbl, e, P)
            if o[0] == "unk":
                return False
            if o[0] == "ret" and (o[2] not in C or o[4] > M):
                return False
            if o[0] == "halt" and o[2] > M:
                return False
    return True


def checkR(tbl):
    c = closure(tbl)
    return c is not None and closedR(tbl, *c)


def check(tbl):
    return checkR(tbl) and checkR(mirror(tbl))


# ---------------------------------------------------------------- 段階 2 の安い帰着（判定だけ。Lean の群 A・B・C の条件の一般化）
def grpA(tbl, m):
    """入る規則の無い働く状態がある（1 歩の後は m−1 状態の機械）。"""
    entered = {q for (t, d, q) in tbl.values() if q < m}
    return any(i not in entered for i in range(m))


def grpB(tbl, m):
    """入る規則がどれも自分から出る働く状態がある（初めにしか居られない、離れたら戻らない）。"""
    return any(any(q == e for (t, d, q) in tbl.values()) and self_only(tbl, e) for e in range(m))


def grpC(tbl, m, D):
    """0 シフトで入られる働く状態がある（入る規則とその先をまとめて状態を消せる）。"""
    entered = {q for (t, d, q) in tbl.values() if q < m}
    return any(D[j] == Z for j in entered)


# ---------------------------------------------------------------- 列挙と標本
def count_tables(m, n):
    cells = codes = m * n
    from math import comb, perm
    return sum(comb(cells, k) * perm(codes, k) for k in range(cells + 1)) * 3 ** m


def random_table(m, n, rng):
    """一様な標本（部分単射を一様に引くため、全数の重みで k を選ぶ）。"""
    from math import comb, perm
    cells = codes = m * n
    w = [comb(cells, k) * perm(codes, k) for k in range(cells + 1)]
    k = rng.choices(range(cells + 1), weights=w)[0]
    pos = rng.sample(range(cells), k)
    vals = rng.sample(range(1, codes + 1), k)
    es = [0] * cells
    for p, v in zip(pos, vals):
        es[p] = v
    D = [rng.choice(DIRS) for _ in range(m)]
    return es, D


def key32(es, D):
    dn = {L: 0, Z: 1, R: 2}
    # Lean の key: es0 + 7*(es1 + 7*(... + 7*(es5 + 7*(d0 + 3*(d1 + 3*d2)))))
    v = dn[D[0]] + 3 * (dn[D[1]] + 3 * dn[D[2]])
    for i in reversed(range(6)):
        v = es[i] + 7 * v
    return v


def all_tables(m, n, shard=(0, 1)):
    """全数。shard=(i, N): 先頭 2 欄の符号の組（妥当なものの並び）の番号が i mod N のものだけ。"""
    import itertools
    cells = codes = m * n
    si, sn = shard
    heads = [(a, b) for a in range(codes + 1) for b in range(codes + 1) if not (a and a == b)]
    mine = [h for idx, h in enumerate(heads) if idx % sn == si]

    def rec(pre, used):
        if len(pre) == cells:
            yield list(pre)
            return
        for c in range(codes + 1):
            if c and c in used:
                continue
            yield from rec(pre + [c], used | {c} if c else used)
    for h0, h1 in mine:
        for es in rec([h0, h1], frozenset(x for x in (h0, h1) if x)):
            for D in itertools.product(DIRS, repeat=m):
                yield es, list(D)


def gkey(es, D, m, n):
    """一般の鍵: es を (mn+1) 進、続けて D を 3 進（L=0, Z=1, R=2）。"""
    b = m * n + 1
    v = 0
    for d in reversed(D):
        v = v * 3 + {L: 0, Z: 1, R: 2}[d]
    for c in reversed(es):
        v = v * b + c
    return v


def ungkey(v, m, n):
    b = m * n + 1
    es = []
    for _ in range(m * n):
        es.append(v % b)
        v //= b
    inv = {0: L, 1: Z, 2: R}
    D = []
    for _ in range(m):
        D.append(inv[v % 3])
        v //= 3
    return es, D


def transforms(m, n):
    """状態の付け替え π、空白以外の記号の付け替え ρ、左右反転 μ の組（全部で m!·(n−1)!·2）。"""
    import itertools
    out = []
    for pi in itertools.permutations(range(m)):
        for rho0 in itertools.permutations(range(1, n)):
            rho = (0,) + rho0
            for mu in (1, -1):
                out.append((pi, rho, mu))
    return out


def apply_t(es, D, m, n, tr):
    pi, rho, mu = tr
    es2 = [0] * (m * n)
    for idx, c in enumerate(es):
        i, s = divmod(idx, n)
        if c:
            j, t = divmod(c - 1, n)
            es2[pi[i] * n + rho[s]] = n * pi[j] + rho[t] + 1
    D2 = [0] * m
    for j in range(m):
        D2[pi[j]] = D[j] * mu
    return es2, D2


def canon(v, m, n, trs):
    es, D = ungkey(v, m, n)
    return min(gkey(*apply_t(es, D, m, n, tr), m, n) for tr in trs)


def classify(es, D, m, n):
    tbl = realize(es, D, m, n)
    if all(c != 0 for c in es):
        return "noHalt"
    if check(tbl):
        return "cert"
    if grpA(tbl, m):
        return "A"
    if grpB(tbl, m):
        return "B"
    if grpC(tbl, m, D):
        return "C"
    return "rest"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--sample", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--validate", help="(3,2) のとき ThreeExc.lean の excKeys と、check の不成立の一致を確かめる")
    ap.add_argument("--json", help="結果を JSON で書く")
    ap.add_argument("--all", action="store_true", help="全数（(3,2) の検算用。(4,2)・(3,3) は艦隊で）")
    ap.add_argument("--fuel", default="16,12", help="訪問の歩数と閉包の反復の上限（Lean は 16,12）")
    ap.add_argument("--shard", default="0/1", help="全数のとき i/N: 先頭 2 欄の符号の組で N 個に割った i 番目")
    ap.add_argument("--rest-out", help="残った表（rest）の鍵を gzip で書く")
    ap.add_argument("--classes", nargs="+", help="rest の鍵の gzip（複数可）を対称性で類に分けて数える")
    a = ap.parse_args()
    if a.classes:
        import gzip
        trs = transforms(a.m, a.n)
        cls = Counter()
        nk = 0
        for p in a.classes:
            with gzip.open(p, "rt") as f:
                for ln in f:
                    if ln.strip():
                        cls[canon(int(ln), a.m, a.n, trs)] += 1
                        nk += 1
        res = {"m": a.m, "n": a.n, "rest_tables": nk, "rest_classes": len(cls), "group": len(trs),
               "class_size_hist": dict(Counter(cls.values()))}
        print(json.dumps(res))
        if a.json:
            json.dump(res, open(a.json, "w"), indent=1)
            with gzip.open(a.json + ".classes.gz", "wt") as g:
                for c in sorted(cls):
                    g.write(f"{c} {cls[c]}\n")
        return
    global VISIT_FUEL, CLOSURE_FUEL
    VISIT_FUEL, CLOSURE_FUEL = map(int, a.fuel.split(","))
    rng = random.Random(a.seed)
    total = count_tables(a.m, a.n)
    t0 = time.time()
    cnt = Counter()
    mism = 0
    exc = None
    if a.validate:
        assert (a.m, a.n) == (3, 2)
        txt = open(a.validate).read()
        body = txt.split("def excKeys")[1].split("]")[0]
        exc = set(int(x) for x in re.findall(r"\d+", body.split(":=", 1)[1]))
    shard = tuple(map(int, a.shard.split("/")))
    restf = None
    if a.rest_out:
        import gzip
        restf = gzip.open(a.rest_out, "wt")
    it = all_tables(a.m, a.n, shard) if a.all else (random_table(a.m, a.n, rng) for _ in range(a.sample))
    nseen = 0
    for es, D in it:
        nseen += 1
        c = classify(es, D, a.m, a.n)
        cnt[c] += 1
        if restf is not None and c == "rest":
            restf.write(f"{gkey(es, D, a.m, a.n)}\n")
        if exc is not None:
            tbl = realize(es, D, 3, 2)
            ok = all(x != 0 for x in es) or check(tbl)
            if ok == (key32(es, D) in exc):
                mism += 1
    res = {"m": a.m, "n": a.n, "tables": total, "sample": a.sample, "seed": a.seed,
           "seen": nseen, "counts": dict(cnt), "frac": {k: round(v / nseen, 5) for k, v in cnt.items()},
           "est_rest_tables": round(cnt["rest"] / nseen * total), "sec": round(time.time() - t0, 1),
           "fuel": [VISIT_FUEL, CLOSURE_FUEL]}
    if exc is not None:
        res["validate_mismatch"] = mism
        res["exc_keys"] = len(exc)
    print(json.dumps(res, ensure_ascii=False))
    if restf is not None:
        restf.close()
    res["shard"] = a.shard
    if a.json:
        json.dump(res, open(a.json, "w"), ensure_ascii=False, indent=1)
    sys.exit(1 if mism else 0)


if __name__ == "__main__":
    main()
