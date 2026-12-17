"""T31 (2026-11-11): for every class of the map's C and F, check the hypothesis of the Lean theorem that closes it.

  C (category 2, not strongly connected): there is a nonempty proper set Q of states, closed under the rules
    (p in Q -> q in Q).  Then the rules leaving Q start in Q and the other rules start outside Q, so both
    sides have at most 3 starting states: the hypotheses of URTM.Meta.no_URTMStrict_staySrc_twoBlock
    (lean-meta/URTMMeta/FourCStrict.lean), with the missing state names padded by unused numbers.
  F (category 5 with no positive and no negative cycle): there is phi with shift(d) = phi(q) - phi(p) for every
    rule: the hypothesis HasPotential (staySrc U) phi of URTM.Spec.no_UTMStrict_staySrc_potential
    (lean-meta/URTMMeta/PotentialBridge.lean).

The representatives and the category byte come from tools/lb42/census.c; the closed set and phi are computed here
independently from the 8-slot table.  This is a finite computation, not a Lean proof.  Since 2026-11-11 it is an independent cross-check only: the Lean theorems
URTM.Meta.MapCF.no_URTMStrict_notSC / no_URTMStrict_zeroCycles (lean-meta/URTMMeta/MapCF.lean) take the class
definitions themselves as hypotheses and build Q and phi inside the proof.

usage: python3 -I tools/lb42/check_cf.py reps.bin
exit 1 on a malformed file, a wrong class count, or any class of C or F without a witness.
"""
import struct
import sys

EXPECTED = {"classes": 2071479, "C": 1047870, "F": 12143}


def dec(c):
    c -= 1
    return c // 6, (c % 6) // 3, c % 3 - 1


def unpack(x):
    return tuple((x >> (5 * (7 - i))) & 31 for i in range(8))


def rules_of(t):
    return [(i >> 1, i & 1) + dec(c) for i, c in enumerate(t) if c]


def closed_block(rules):
    """A nonempty proper subset of {0..3} closed under p -> q, or None."""
    adj = {p: set() for p in range(4)}
    for p, s, q, w, d in rules:
        adj[p].add(q)
    for v in range(4):
        seen, st = {v}, [v]
        while st:
            for u in adj[st.pop()]:
                if u not in seen:
                    seen.add(u)
                    st.append(u)
        if len(seen) < 4:
            return seen
    return None


def potential(rules):
    """phi : state -> int with d = phi(q) - phi(p) for every rule (over the states the rules touch), or None."""
    phi = {}
    adj = {}
    for p, s, q, w, d in rules:
        adj.setdefault(p, []).append((q, d))
        adj.setdefault(q, []).append((p, -d))
    for root in adj:
        if root in phi:
            continue
        phi[root] = 0
        st = [root]
        while st:
            u = st.pop()
            for v, d in adj[u]:
                if v not in phi:
                    phi[v] = phi[u] + d
                    st.append(v)
    for p, s, q, w, d in rules:
        if phi[q] - phi[p] != d:
            return None
    return phi


def block_ok(rules, Q):
    """The hypotheses of no_URTMStrict_staySrc_twoBlock for this Q."""
    inside = {p for p, s, q, w, d in rules if p in Q}
    outside = {p for p, s, q, w, d in rules if q not in Q}
    closed = all(q in Q for p, s, q, w, d in rules if p in Q)
    return closed and len(inside) <= 3 and len(outside) <= 3


def main():
    raw = open(sys.argv[1], "rb").read()
    if not raw or len(raw) % 9:
        print("FAIL: the file is empty or its length is not a multiple of 9 bytes")
        return 1
    n = len(raw) // 9
    if n != EXPECTED["classes"]:
        print("FAIL: expected", EXPECTED["classes"], "classes, got", n)
        return 1
    cnt = {"C": 0, "F": 0}
    bad = {"C": 0, "F": 0}
    for i in range(n):
        code, feat = struct.unpack_from("<QB", raw, 9 * i)
        if code >> 40:
            print("FAIL: a code has bits above the eight 5-bit fields:", code)
            return 1
        cat, pos, neg = feat & 7, (feat >> 3) & 1, (feat >> 4) & 1
        if cat == 2:
            cnt["C"] += 1
            rules = rules_of(unpack(code))
            Q = closed_block(rules)
            if Q is None or not block_ok(rules, Q):
                bad["C"] += 1
        elif cat == 5 and not pos and not neg:
            cnt["F"] += 1
            if potential(rules_of(unpack(code))) is None:
                bad["F"] += 1
    print("C", cnt["C"], "without a closed block", bad["C"])
    print("F", cnt["F"], "without a potential", bad["F"])
    ok = cnt["C"] == EXPECTED["C"] and cnt["F"] == EXPECTED["F"] and not bad["C"] and not bad["F"]
    if not ok:
        print("FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
