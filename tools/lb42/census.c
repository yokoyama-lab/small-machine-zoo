/*
 * T31 (2026-11-09): census of normalized n-state binary RTM tables for the (4,2) lower-bound map
 * (docs/LOWER_BOUND_4_2_MAP.md).  Finite enumeration only; this program proves nothing by itself.
 *
 * Domain D(n): states 0..n-1, symbols 0 (blank) and 1.  Slot i = 2p+s (state p reads s) is missing
 * or holds (q, w, d): go to state q, write w, move d in {-1,0,+1}.  Conditions (Morita Def. 5.4 for
 * quintuples, restricted to the slots): the pairs (q, w) of the defined slots are pairwise distinct,
 * and all rules entering the same q have the same d.  Missing rules halt.  Exits to halting
 * pseudo-states are not in D: they are replaced by missing rules (halting is unchanged, see the doc).
 * Classes = orbits of S_n (renaming states, sources and targets together) x C_2 (mirror L <-> R).
 * The blank is fixed, so no symbol swap is used.
 *
 * Slot code: 0 missing, else 1 + 6q + 3w + (d+1).  A table is packed as 8 five-bit fields with
 * slot 0 in the most significant field; the representative is the lexicographic minimum of the
 * orbit (slot 0 first), i.e. the numeric minimum of this packing.
 *
 * usage: census N [reps.bin]   (reps.bin: little-endian u64 code + 1 feature byte per class:
 *        bits 0-2 category A..R, 3 positive cycle, 4 negative cycle, 5 has L, 6 has R, 7 family S)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, NS;
static int tbl[8];
static int portUsed[4][2], dirSet[4], dirCnt[4];
static int perms[24][4], nperm;
static unsigned long long labeled, reps, orbitSum, byK[9];
static unsigned long long cat[6], catK[6][9], catCyc[6][4], overlap[128];
static FILE *repout;
static int ioerr;

/* write the 8-byte code little-endian and the feature byte; remember any write error */
static void put_rep(unsigned long long code, unsigned char f) {
  unsigned char b[9];
  for (int i = 0; i < 8; i++) b[i] = (unsigned char)(code >> (8 * i));
  b[8] = f;
  if (fwrite(b, 1, 9, repout) != 9) ioerr = 1;
}

static void gen_perms(void) {
  int idx[4];
  for (int i = 0; i < N; i++) idx[i] = i;
  nperm = 0;
  for (;;) {
    for (int i = 0; i < N; i++) perms[nperm][i] = idx[i];
    nperm++;
    int i = N - 2;
    while (i >= 0 && idx[i] > idx[i + 1]) i--;
    if (i < 0) break;
    int j = N - 1;
    while (idx[j] < idx[i]) j--;
    int t = idx[i]; idx[i] = idx[j]; idx[j] = t;
    for (int l = i + 1, r = N - 1; l < r; l++, r--) { t = idx[l]; idx[l] = idx[r]; idx[r] = t; }
  }
}

static int xform(int code, const int *pi, int mir) {
  if (!code) return 0;
  int c = code - 1, q = c / 6, w = (c % 6) / 3, d = c % 3 - 1;
  return 1 + 6 * pi[q] + 3 * w + ((mir ? -d : d) + 1);
}

/* 1 iff tbl is the lexicographic minimum of its orbit; *stab = size of its stabilizer */
static int is_rep(int *stab) {
  int img[8], st = 0;
  for (int g = 0; g < nperm; g++)
    for (int m = 0; m < 2; m++) {
      for (int i = 0; i < NS; i++) img[2 * perms[g][i >> 1] + (i & 1)] = xform(tbl[i], perms[g], m);
      int cmp = 0;
      for (int i = 0; i < NS && !cmp; i++) if (img[i] != tbl[i]) cmp = img[i] < tbl[i] ? -1 : 1;
      if (cmp < 0) return 0;
      if (!cmp) st++;
    }
  *stab = st;
  return 1;
}

static void features(void) {
  int k = 0, srcmask = 0, nL = 0, nR = 0, any1 = 0, Lp = -1, Rp = -1;
  int adj[4] = {0, 0, 0, 0}, dq[4] = {0, 0, 0, 0};
  for (int i = 0; i < NS; i++) {
    if (!tbl[i]) continue;
    int c = tbl[i] - 1, p = i >> 1, s = i & 1, q = c / 6, w = (c % 6) / 3, d = c % 3 - 1;
    k++; srcmask |= 1 << p; adj[p] |= 1 << q; dq[q] = d;
    if (s || w) any1 = 1;
    if (d < 0) { nL++; Lp = p; }
    if (d > 0) { nR++; Rp = p; }
  }
  int nsrc = __builtin_popcount(srcmask);
  /* strong connectivity of the state graph on all N states */
  int reach[4];
  for (int i = 0; i < N; i++) reach[i] = adj[i] | (1 << i);
  for (int it = 0; it < N; it++)
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++) if (reach[i] >> j & 1) reach[i] |= reach[j];
  int sc = 1;
  for (int i = 0; i < N; i++) if (reach[i] != (1 << N) - 1) sc = 0;
  /* Pav73 (lean-meta Pav73.lean): at most one L rule l and no Z rule entering l.p; or the mirror */
  int oneL = nL <= 1, oneR = nR <= 1;
  for (int i = 0; i < NS; i++) {
    if (!tbl[i]) continue;
    int c = tbl[i] - 1, q = c / 6, d = c % 3 - 1;
    if (d == 0 && nL == 1 && q == Lp) oneL = 0;
    if (d == 0 && nR == 1 && q == Rp) oneR = 0;
  }
  /* signed simple cycles: the displacement of a cycle is the sum of d over the states it enters */
  int pos = 0, neg = 0;
  for (int start = 0; start < N; start++) {
    int path[5], nxt[5], sum[5], used = 1 << start, depth = 0;
    path[0] = start; nxt[0] = 0; sum[0] = 0;
    while (depth >= 0) {
      int v = path[depth];
      if (nxt[depth] >= N) { used &= ~(1 << v); depth--; continue; }
      int w = nxt[depth]++;
      if (!(adj[v] >> w & 1)) continue;
      if (w == start) { int s = sum[depth] + dq[start]; if (s > 0) pos = 1; if (s < 0) neg = 1; continue; }
      if (w < start || (used >> w & 1)) continue;
      depth++; path[depth] = w; nxt[depth] = 0; sum[depth] = sum[depth - 1] + dq[w]; used |= 1 << w;
    }
  }
  /* S: every SCC has its internal rules (both ends in the SCC) moving only R/Z or only L/Z
     (the family of the mixed-rank decider of Sakurai, MixedRankDecider_v1.lean) */
  int S = 1;
  for (int v = 0; v < N; v++) {
    int hasl = 0, hasr = 0;
    for (int i = 0; i < NS; i++) {
      if (!tbl[i]) continue;
      int c = tbl[i] - 1, p = i >> 1, q = c / 6, d = c % 3 - 1;
      int inV = (reach[v] >> p & 1) && (reach[p] >> v & 1) && (reach[v] >> q & 1) && (reach[q] >> v & 1);
      if (inV && d < 0) hasl = 1;
      if (inV && d > 0) hasr = 1;
    }
    if (hasl && hasr) S = 0;
  }
  int A = !any1, B = nsrc <= N - 1, C = !sc, D = k == NS, E = oneL || oneR, Z = !pos && !neg;
  int c = A ? 0 : B ? 1 : C ? 2 : D ? 3 : E ? 4 : 5;
  cat[c]++; catK[c][k]++; catCyc[c][pos * 2 + neg]++;
  overlap[(S << 6) | (A << 5) | (B << 4) | (C << 3) | (D << 2) | (E << 1) | Z]++;
  if (repout) {
    unsigned long long code = 0;
    for (int i = 0; i < NS; i++) code = (code << 5) | (unsigned)tbl[i];
    unsigned char f = (unsigned char)(c | pos << 3 | neg << 4 | (nL > 0) << 5 | (nR > 0) << 6 | S << 7);
    put_rep(code, f);
  }
}

static void rec(int i) {
  if (i == NS) {
    int st, k = 0;
    labeled++;
    if (is_rep(&st)) {
      reps++; orbitSum += (unsigned long long)(2 * nperm / st);
      for (int j = 0; j < NS; j++) k += tbl[j] != 0;
      byK[k]++; features();
    }
    return;
  }
  tbl[i] = 0; rec(i + 1);
  for (int q = 0; q < N; q++)
    for (int w = 0; w < 2; w++) {
      if (portUsed[q][w]) continue;
      portUsed[q][w] = 1;
      if (dirCnt[q]) { dirCnt[q]++; tbl[i] = 1 + 6 * q + 3 * w + dirSet[q] + 1; rec(i + 1); dirCnt[q]--; }
      else for (int d = -1; d <= 1; d++) { dirSet[q] = d; dirCnt[q] = 1; tbl[i] = 1 + 6 * q + 3 * w + d + 1; rec(i + 1); dirCnt[q] = 0; }
      portUsed[q][w] = 0;
    }
  tbl[i] = 0;
}

int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 4;
  if (N < 1 || N > 4) { fprintf(stderr, "N must be 1..4\n"); return 2; }
  NS = 2 * N;
  repout = NULL;
  if (argc > 2 && !(repout = fopen(argv[2], "wb"))) { perror(argv[2]); return 2; }
  gen_perms();
  rec(0);
  printf("n=%d labeled=%llu classes=%llu group=%d orbit_check=%s\n", N, labeled, reps, 2 * nperm,
         orbitSum == labeled ? "ok" : "FAILED");
  printf("classes_by_rules:");
  for (int k = 0; k <= NS; k++) printf(" %llu", byK[k]);
  printf("\n");
  static const char *nm[6] = {"A_no_symbol1", "B_le3_sources", "C_not_strongly_connected",
                              "D_total", "E_pav73", "R_residual"};
  for (int c = 0; c < 6; c++) {
    printf("%s %llu rules:", nm[c], cat[c]);
    for (int k = 0; k <= NS; k++) printf(" %llu", catK[c][k]);
    printf(" cycles(none,neg_only,pos_only,both): %llu %llu %llu %llu\n", catCyc[c][0], catCyc[c][1], catCyc[c][2], catCyc[c][3]);
  }
  for (int m = 0; m < 128; m++) if (overlap[m]) printf("overlap SABCDEZ=%d%d%d%d%d%d%d %llu\n",
      m >> 6 & 1, m >> 5 & 1, m >> 4 & 1, m >> 3 & 1, m >> 2 & 1, m >> 1 & 1, m & 1, overlap[m]);
  if (repout && fclose(repout) != 0) ioerr = 1;
  if (ioerr) { fprintf(stderr, "error: writing %s failed\n", argv[2]); return 2; }
  return orbitSum == labeled ? 0 : 1;
}
