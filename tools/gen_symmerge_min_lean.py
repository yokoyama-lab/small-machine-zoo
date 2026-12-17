#!/usr/bin/env python3
"""T30 (2026-11-09): the minimum number of symbols among the symbol merges of a FIXED block table.

For each record of results/symmerge-2026-10-05 (the block table `UB` of `LeanUniv/SymMerge<k>_<m>.lean`):

* the conflict graph of the symbols of UB. Merges are the relaxed ones (`mapQ g UB`, repeated quintuples
  allowed, `Spec.Deterministic` / `Spec.Reversible`). Merging a and b forces further merges: two quintuples
  with the same source state and merged read symbols must coincide (so their written symbols merge, and
  their directions and targets must agree), two quintuples with the same target and merged written symbols
  must coincide (so their read symbols merge, and their states and directions must agree). The pair
  conflicts when this closure forces two quintuples with different fixed parts to coincide. The closure is
  exact for one pair (when it ends without a clash, the quotient by its classes is a valid merge), provided
  the rules entering each state of UB already agree in direction (true for the 17 tables, which have
  reversible merges; the Lean lower bound does not use this), so the
  graph is the exact pairwise conflict graph; a clique of it is a lower bound, not necessarily the minimum;
* a maximum clique K (Bron-Kerbosch with pivoting; exact);
* for each pair of K, the chain of forced merges as a certificate for `SymMergeMin.check`, replayed here by a
  second implementation of the Lean checker before it is written.

Writes
  lean-univ/LeanUniv/SymMergeMin<k>_<m>.lean   K, the certificates, `cert` (decide +kernel), the bound
  lean-univ/LeanUniv/FinalSymMergeMin.lean     the final theorems `min_<k>_<m>`
  results/symmerge-min-2026-11-09/summary.json the computation record (also the strict conflict graph, where
                                               merged quintuples may not coincide, for comparison)
Usage:
  python3 tools/gen_symmerge_min_lean.py write     # (re)generate the files above
  python3 tools/gen_symmerge_min_lean.py check     # regenerate in memory and compare (exit 1 on a difference)
  python3 tools/gen_symmerge_min_lean.py names     # the final theorem names (for check.sh)
Needs data/urtm/*.txt (gitignored), as tools/gen_symmerge_lean.py.
"""
import glob
import json
import os
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import gen_symmerge_lean as G  # noqa: E402

RESULTS = "results/symmerge-2026-10-05/records"
OUTDIR = "results/symmerge-min-2026-11-09"
LEANDIR = "lean-univ/LeanUniv"
NOTE = "tools/gen_symmerge_min_lean.py"


# ---------------------------------------------------------------- closure and conflicts

class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        p = self.p
        while p.get(x, x) != x:
            p[x] = p.get(p[x], p[x])
            x = p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b
        return True


# quintuples are (p, s, t, d, q); det: same p, merged s -> merged t, equal d and q;
# rev: same q, merged t -> merged s, equal p and d
RULES = (("D", 0, 1, 2, (3, 4)), ("R", 4, 2, 1, (0, 3)))


def derive(UB, a, b, strict=False):
    """Closure from a = b. Returns the certificate steps ending in a clash, or None (no clash).
    strict: a forced coincidence of two different quintuples is already a clash."""
    uf = UF()
    adj, why = {}, {}

    def path(x, y):
        if x == y:
            return [x]
        prev = {x: None}
        dq = deque([x])
        while dq:
            v = dq.popleft()
            for w in adj.get(v, ()):
                if w not in prev:
                    prev[w] = v
                    if w == y:
                        out = [y]
                        while prev[out[-1]] is not None:
                            out.append(prev[out[-1]])
                        return out[::-1]
                    dq.append(w)
        raise AssertionError("no path inside one class")

    def add(x, y, w):
        uf.union(x, y)
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
        why[frozenset((x, y))] = w

    add(a, b, ("seed",))
    groups = {}
    for kind, key, _, _, _ in RULES:
        g = {}
        for i, r in enumerate(UB):
            g.setdefault(r[key], []).append(i)
        groups[kind] = [v for _, v in sorted(g.items())]
    clash, changed = None, True
    while changed and clash is None:
        changed = False
        for kind, _, kin, kout, fixed in RULES:
            for grp in groups[kind]:
                for x in range(len(grp)):
                    for y in range(x + 1, len(grp)):
                        i, j = grp[x], grp[y]
                        ri, rj = UB[i], UB[j]
                        if ri == rj or uf.find(ri[kin]) != uf.find(rj[kin]):
                            continue
                        pth = path(ri[kin], rj[kin])
                        if strict or any(ri[f] != rj[f] for f in fixed):
                            clash = (kind, i, j, pth)
                            break
                        if uf.find(ri[kout]) != uf.find(rj[kout]):
                            add(ri[kout], rj[kout], (kind, i, j, pth))
                            changed = True
                    if clash:
                        break
                if clash:
                    break
            if clash:
                break
    if clash is None:
        return None
    steps, done = [], set()

    def need_edge(x, y):
        e = frozenset((x, y))
        if e in done:
            return
        w = why[e]
        if w[0] != "seed":
            need_path(w[3])
            steps.append((w[0], w[1], w[2]))
        done.add(e)

    def need_path(p):
        for u, v in zip(p, p[1:]):
            need_edge(u, v)
        for k in range(2, len(p)):
            steps.append(("T", p[0], p[k - 1], p[k]))

    need_path(clash[3])
    steps.append((clash[0], clash[1], clash[2]))
    return steps


def replay(UB, a, b, steps):
    """Second implementation of SymMergeMin.run (fact list, newest first): True iff a clash is reached."""
    F = [(a, b)]

    def holds(x, y):
        return x == y or (x, y) in F or (y, x) in F

    for s in steps:
        if s[0] == "T":
            _, x, y, z = s
            if not (holds(x, y) and holds(y, z)):
                return False
            F.insert(0, (x, z))
            continue
        _, i, j = s
        if not (0 <= i < len(UB) and 0 <= j < len(UB)):
            return False
        r1, r2 = UB[i], UB[j]
        if s[0] == "D":
            if not (r1[0] == r2[0] and holds(r1[1], r2[1])):
                return False
            if r1[3] == r2[3] and r1[4] == r2[4]:
                F.insert(0, (r1[2], r2[2]))
            else:
                return True
        else:
            if not (r1[4] == r2[4] and holds(r1[2], r2[2])):
                return False
            if r1[0] == r2[0] and r1[3] == r2[3]:
                F.insert(0, (r1[1], r2[1]))
            else:
                return True
    return False


def conflict_graph(UB, syms, strict=False):
    adj = {s: set() for s in syms}
    for x in range(len(syms)):
        for y in range(x + 1, len(syms)):
            if derive(UB, syms[x], syms[y], strict) is not None:
                adj[syms[x]].add(syms[y])
                adj[syms[y]].add(syms[x])
    return adj


def max_clique(adj):
    best = []

    def expand(R, P, X):
        nonlocal best
        if not P and not X:
            if len(R) > len(best):
                best = list(R)
            return
        if len(R) + len(P) <= len(best):
            return
        u = max(sorted(P | X), key=lambda v: len(adj[v] & P))
        for v in sorted(P - adj[u]):
            expand(R + [v], P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}

    expand([], set(adj), set())
    return sorted(best)


# ---------------------------------------------------------------- per record

def analyse(path):
    R = G.Rec(path)
    UB, U0 = R.numbered()
    syms = sorted({r[1] for r in UB} | {r[2] for r in UB})
    adj = conflict_graph(UB, syms)
    K = max_clique(adj)
    certs = []
    for x in range(len(K)):
        for y in range(x + 1, len(K)):
            st = derive(UB, K[x], K[y])
            if st is None or not replay(UB, K[x], K[y], st):
                raise SystemExit(f"FAIL: {R.stem}: no replayable certificate for ({K[x]}, {K[y]})")
            certs.append(st)
    adjS = conflict_graph(UB, syms, strict=True)
    KS = max_clique(adjS)
    nsyms_U = len({0} | {r[1] for r in U0} | {r[2] for r in U0})
    if nsyms_U != R.m:
        raise SystemExit(f"FAIL: {R.stem}: NSyms of the merged table is {nsyms_U}, the record says {R.m}")
    return dict(R=R, UB=UB, K=K, certs=certs, KS=KS,
                row=dict(record=R.stem, name=R.name, states=R.k, symbols_UB=len(set(syms) | {0}),
                         quintuples_UB=len(UB), symbols_merged=nsyms_U, repeats=R.has_repeats(),
                         edges=sum(len(v) for v in adj.values()) // 2, clique=len(K), K=K,
                         pairs=len(certs), steps=sum(len(c) for c in certs),
                         clique_strict=len(KS), edges_strict=sum(len(v) for v in adjS.values()) // 2))


def lean_step(s):
    if s[0] == "T":
        return f".trans {s[1]} {s[2]} {s[3]}"
    return f".{'det' if s[0] == 'D' else 'rev'} {s[1]} {s[2]}"


def gen_instance(a):
    R, K, row = a["R"], a["K"], a["row"]
    n = R.name
    rep = row["repeats"]
    lines = [f"[{', '.join(lean_step(s) for s in c)}]" for c in a["certs"]]
    certs = ",\n  ".join(lines)
    gap = row["symbols_merged"] - len(K)
    return f"""/-
  Generated by {NOTE} from {os.path.relpath(R.path, ROOT)}. Do not edit.

  **The symbol merges of the fixed block table `SymMerge{n}.UB`** ({R.k} states, {row['symbols_UB']} symbols,
  {row['quintuples_UB']} quintuples): a clique `K` of {len(K)} symbols that pairwise conflict (merging any two of them
  makes every merged table non-deterministic or non-reversible), with one certificate per pair
  ({row['pairs']} pairs, {row['steps']} steps), checked by `decide +kernel` on `SymMergeMin.check`.

  * `lowerBound`: every deterministic and reversible table that contains the image of `UB` under some symbol
    map has at least {len(K)} symbols (`Spec.NSyms`).
  * `witness`: the merge of the record (`SymMerge{n}.U`, {row['symbols_merged']} symbols) is such a table.
  The gap between the two is {gap}. Scope: merges of this one table (states and block choice fixed); nothing
  about other block conversions, state merges or URTMs in general.
-/
import LeanUniv.SymMergeMin
import LeanUniv.SymMerge{n}

namespace URTM.Univ.SymMergeMin{n}
open URTM URTM.Spec URTM.Univ.SymMerge URTM.Univ.SymMergeMin

/-- A clique of pairwise conflicting symbols of `SymMerge{n}.UB` (Lean numbers). -/
def K : List ℕ := [{', '.join(map(str, K))}]

/-- One certificate per pair `(K[i], K[j])`, `i < j`, row by row. -/
def C : List (List CStep) := [
  {certs}]

theorem cert : check SymMerge{n}.UB K C = true := by decide +kernel

theorem K_length : K.length = {len(K)} := rfl

/-- **Lower bound**: at least {len(K)} symbols in every deterministic, reversible table that contains the
    image of `SymMerge{n}.UB` under a symbol map. -/
theorem lowerBound (g : ℕ → ℕ) (T : List Quint) (hmem : ∀ r ∈ SymMerge{n}.UB, mapR g r ∈ T)
    (hD : Deterministic T) (hR : Reversible T) : {len(K)} ≤ NSyms T := by
  have h := SymMergeMin.lowerBound cert g T hmem hD hR
  rwa [K_length] at h

/-- The record's table is a merge of `SymMerge{n}.UB` (same members as `mapQ h UB`). -/
theorem U_mem : ∀ r, r ∈ SymMerge{n}.U ↔ r ∈ mapQ SymMerge{n}.h SymMerge{n}.UB :=
  {"SymMerge" + n + ".U_mem" if rep else "fun _ => Iff.rfl"}

end URTM.Univ.SymMergeMin{n}
"""


def theorem_name(a):
    return f"min_{a['R'].name}"


def gen_final(results):
    imports = "\n".join(f"import LeanUniv.SymMergeMin{a['R'].name}" for a in results)
    body = []
    for a in results:
        n, R, row = a["R"].name, a["R"], a["row"]
        m, kk = row["symbols_merged"], len(a["K"])
        det_rev = f"SymMerge{n}.U_det, SymMerge{n}.U_rev"
        body.append(f"""/-- **({R.k},{m})**, block table `SymMerge{n}.UB` ({row['symbols_UB']} symbols): among the deterministic
    reversible tables made by merging symbols of this table, the least number of symbols is
    {"exactly " + str(m) if m == kk else f"between {kk} and {m}"}, attained by a URTM. -/
theorem {theorem_name(a)} :
    (∃ g : ℕ → ℕ, ∃ T : List Quint, (∀ r, r ∈ T ↔ r ∈ mapQ g SymMerge{n}.UB) ∧
      Deterministic T ∧ Reversible T ∧ NStates T = {R.k} ∧ NSyms T = {m} ∧ IsUTMStrict T) ∧
    ∀ g : ℕ → ℕ, ∀ T : List Quint, (∀ r ∈ SymMerge{n}.UB, mapR g r ∈ T) →
      Deterministic T → Reversible T → {kk} ≤ NSyms T :=
  ⟨⟨SymMerge{n}.h, SymMerge{n}.U, SymMergeMin{n}.U_mem, {det_rev}, SymMerge{n}.U_counts.1,
      SymMerge{n}.U_counts.2, SymMerge{n}.isUTMStrict_U⟩, SymMergeMin{n}.lowerBound⟩
""")
    return f"""/-
  Generated by {NOTE} from {RESULTS}/*.json. Do not edit.

  **The least number of symbols among the symbol merges of a fixed block table** (T30, 2026-11-09).
  For each record of results/symmerge-2026-10-05 (block table `SymMerge<k>_<m>.UB`):
  * some symbol map `g` turns `UB` into a deterministic, reversible table (the members of `mapQ g UB`;
    repeated quintuples allowed) with `k` states and `m` symbols that is a UTM in the strict sense of Morita
    Def. 7.1 (`SymMerge<k>_<m>.U`), and
  * every deterministic, reversible table that contains the image of `UB` under any symbol map has at least
    `|K|` symbols, where `K` is a clique of pairwise conflicting symbols (`SymMergeMin`, the certificates in
    `SymMergeMin<k>_<m>`).
  Where `|K| = m` this is the exact minimum **within the merges of that one table**: the block conversion
  (block lengths, groups, counters) and the states are fixed. Nothing is said about other block conversions,
  merging states, or the least number of symbols of a URTM with `k` states.
-/
import LeanUniv.SymMergeMin
{imports}

namespace URTM.Univ.FinalSymMergeMin
open URTM URTM.Spec URTM.Univ.SymMerge

{chr(10).join(body)}
end URTM.Univ.FinalSymMergeMin
"""


def records():
    return sorted(glob.glob(os.path.join(ROOT, RESULTS, "*.json")))


def build_all():
    results = [analyse(p) for p in records()]
    files = {os.path.join(LEANDIR, f"SymMergeMin{a['R'].name}.lean"): gen_instance(a) for a in results}
    files[os.path.join(LEANDIR, "FinalSymMergeMin.lean")] = gen_final(results)
    summary = dict(note=("T30, 2026-11-09. Conflict graph of the symbols of each fixed block table UB "
                         "(relaxed merges: repeated quintuples allowed), maximum clique, certificates for "
                         "LeanUniv/SymMergeMin.lean. clique_strict: the same with merged quintuples not "
                         f"allowed to coincide (for comparison only). Generated by {NOTE}."),
                   records=[a["row"] for a in results])
    files[os.path.join(OUTDIR, "summary.json")] = json.dumps(summary, indent=1) + "\n"
    return results, files


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    os.chdir(ROOT)
    if cmd == "names":
        for p in records():
            print(f"URTM.Univ.FinalSymMergeMin.min_{G.Rec(p).name}")
        return
    results, files = build_all()
    if cmd == "write":
        os.makedirs(OUTDIR, exist_ok=True)
        for f, text in files.items():
            with open(f, "w", encoding="utf-8") as fh:
                fh.write(text)
        for a in results:
            r = a["row"]
            print(f"{r['record']:22} UB {r['symbols_UB']:2} merged {r['symbols_merged']:2} clique {r['clique']:2} "
                  f"strict {r['clique_strict']:2} pairs {r['pairs']:3} steps {r['steps']}")
        return
    bad = 0
    for f, text in files.items():
        cur = open(f, encoding="utf-8").read() if os.path.exists(f) else None
        if cur != text:
            print(f"FAIL: {f} missing or differs from {NOTE} output")
            bad = 1
    if not bad:
        print(f"ok: {len(files)} files = {NOTE} output")
    sys.exit(bad)


if __name__ == "__main__":
    main()
