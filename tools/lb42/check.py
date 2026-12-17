"""T31 (2026-11-09): independent re-implementation (Python) of the class representative and the map
categories of tools/lb42/census.c, checked on a random sample of the classes.  Optionally compares the
representative set with dot's canonical shards (n4/branch*/canonical.u64le, slot 0 in the low field).

usage: python3 -I tools/lb42/check.py reps.bin [SAMPLE] [DOT_FULL4_DIR]
"""
import glob
import itertools
import os
import random
import struct
import sys

PERMS = list(itertools.permutations(range(4)))
# Number of classes for n = 4 (Burnside; independently rechecked, docs/LOWER_BOUND_4_2_MAP.md section 2).
EXPECTED_CLASSES = 2071479


def enc(q, w, d):
    return 1 + 6 * q + 3 * w + (d + 1)


def dec(c):
    c -= 1
    return c // 6, (c % 6) // 3, c % 3 - 1


def image(t, pi, mirror):
    img = [0] * 8
    for i, c in enumerate(t):
        if c:
            q, w, d = dec(c)
            c = enc(pi[q], w, -d if mirror else d)
        img[2 * pi[i >> 1] + (i & 1)] = c
    return tuple(img)


def canon(t):
    return min(image(t, pi, m) for pi in PERMS for m in (0, 1))


def unpack(x, low_first=False):
    if low_first:
        return tuple((x >> (5 * i)) & 31 for i in range(8))
    return tuple((x >> (5 * (7 - i))) & 31 for i in range(8))


def pack(t):
    x = 0
    for c in t:
        x = (x << 5) | c
    return x


def valid(t):
    ports, dirs = set(), {}
    for c in t:
        if c:
            q, w, d = dec(c)
            if (q, w) in ports or dirs.setdefault(q, d) != d:
                return False
            ports.add((q, w))
    return True


def category(t):
    rules = [(i >> 1, i & 1) + dec(c) for i, c in enumerate(t) if c]
    adj = {p: set() for p in range(4)}
    dq = {}
    for p, s, q, w, d in rules:
        adj[p].add(q)
        dq[q] = d

    def reach(a):
        seen, st = {a}, [a]
        while st:
            for u in adj[st.pop()]:
                if u not in seen:
                    seen.add(u)
                    st.append(u)
        return seen

    sc = all(len(reach(v)) == 4 for v in range(4))
    Ls = [r for r in rules if r[4] < 0]
    Rs = [r for r in rules if r[4] > 0]

    def one(X):
        if len(X) > 1:
            return False
        return not X or not any(d == 0 and q == X[0][0] for p, s, q, w, d in rules)

    pos = neg = False
    for n in range(1, 5):
        for cyc in itertools.permutations(range(4), n):
            if cyc[0] == min(cyc) and all(cyc[(j + 1) % n] in adj[cyc[j]] for j in range(n)):
                s = sum(dq[v] for v in cyc)
                pos |= s > 0
                neg |= s < 0
    # S: every SCC has its internal rules moving only R/Z or only L/Z
    R = {v: reach(v) for v in range(4)}
    S = True
    for v in range(4):
        comp = {u for u in range(4) if u in R[v] and v in R[u]}
        ds = {d for p, s, q, w, d in rules if p in comp and q in comp}
        if -1 in ds and 1 in ds:
            S = False
    if all(s == 0 and w == 0 for p, s, q, w, d in rules):
        c = 0
    elif len({r[0] for r in rules}) <= 3:
        c = 1
    elif not sc:
        c = 2
    elif len(rules) == 8:
        c = 3
    elif one(Ls) or one(Rs):
        c = 4
    else:
        c = 5
    return c | pos << 3 | neg << 4 | bool(Ls) << 5 | bool(Rs) << 6 | S << 7


def main():
    raw = open(sys.argv[1], 'rb').read()
    if not raw or len(raw) % 9:
        print('FAIL: the file is empty or its length is not a multiple of 9 bytes')
        return 1
    reps = {}
    for i in range(len(raw) // 9):
        code, feat = struct.unpack_from('<QB', raw, 9 * i)
        if code >> 40:
            print('FAIL: a code has bits above the eight 5-bit fields:', code)
            return 1
        if code in reps:
            print('FAIL: duplicate representative', code)
            return 1
        reps[code] = feat
    print('classes', len(reps))
    if len(reps) != EXPECTED_CLASSES:
        print('FAIL: expected', EXPECTED_CLASSES, 'classes')
        return 1
    sample = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    random.seed(31)
    bad = 0
    for code in random.sample(sorted(reps), min(sample, len(reps))):
        t = unpack(code)
        if not valid(t) or canon(t) != t or category(t) != reps[code]:
            bad += 1
    print('sample', sample, 'mismatches', bad)
    if len(sys.argv) > 3:
        parts = sorted(glob.glob(os.path.join(sys.argv[3], 'n4', 'branch*', 'canonical.u64le')))
        theirs, count = set(), 0
        for p in parts:
            b = open(p, 'rb').read()
            if len(b) % 8:
                print('FAIL: dot shard length is not a multiple of 8 bytes:', p)
                return 1
            for i in range(len(b) // 8):
                x = struct.unpack_from('<Q', b, 8 * i)[0]
                if x >> 40:
                    print('FAIL: a dot code has bits above the eight 5-bit fields:', x)
                    return 1
                theirs.add(pack(unpack(x, low_first=True)))
                count += 1
        if count != len(theirs):
            print('FAIL: dot shards contain duplicates')
            return 1
        equal = bool(parts) and theirs == set(reps)
        print('dot shards', len(parts), 'classes', len(theirs), 'equal', equal)
        if not equal:
            print('FAIL: no dot shards found, or the representative sets differ')
            return 1
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
