/* Local minimum of 2 n KL(phat || p) over UC laws, with the average effect fixed at d (have_d = 1) or free.
   EM algorithm on (alpha, beta, pi), pi[i, j] = P(X = 0 | Z type i, Y type j), with SQUAREM acceleration.
   Every value returned is the LR of a law of the model with effect d, so it is an UPPER bound on T(d).
   Types 1..4 respond (0,0), (1,0), (0,1), (1,1) to X = 0, 1. Cells: p000, p100, p010, p110, p001, p101, p011, p111.
   Build: R CMD SHLIB em.c */
#include <R.h>
#include <Rinternals.h>
#include <Rmath.h>
#include <R_ext/Random.h>
#include <math.h>
#include <string.h>

#define NP 24
static const int b0[4] = {0, 1, 0, 1}, b1[4] = {0, 0, 1, 1};
static int c0[4][4], c1[4][4];

static void cells(void) {
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    c0[i][j] = 2 * b0[j] + 4 * b0[i];
    c1[i][j] = 1 + 2 * b1[j] + 4 * b1[i];
  }
}

static void law(const double *t, double *p) {
  const double *a = t, *b = t + 4, *q = t + 8;
  memset(p, 0, 8 * sizeof(double));
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    double m = a[i] * b[j];
    p[c0[i][j]] += m * q[4 * i + j];
    p[c1[i][j]] += m * (1 - q[4 * i + j]);
  }
}

static double lr(const double *x, double n, const double *p) {
  double s = 0;
  for (int k = 0; k < 8; k++) if (x[k] > 0) {
    if (p[k] <= 0) return INFINITY;
    s += x[k] * log(x[k] / (n * p[k]));
  }
  return 2 * s;
}

/* Maximise sum B log beta with sum(beta) = 1 and beta[2] - beta[1] = d. */
static void mbeta(const double *B, double n, int have_d, double d, double *b) {
  if (!have_d) { for (int j = 0; j < 4; j++) b[j] = B[j] / n; return; }
  int lo = d >= 0 ? 1 : 2, hi = 3 - lo;
  double e = fabs(d), C = B[0] + B[3];
  double q1 = (B[1] + B[2]) * (1 - e) - 2 * B[lo] * e - 2 * C * e, q0 = B[lo] * e * (1 - e);
  double t = (q1 + sqrt(q1 * q1 + 8 * n * q0)) / (4 * n);
  if (t < 0) t = 0;
  if (t > (1 - e) / 2) t = (1 - e) / 2;
  double r = 1 - e - 2 * t;
  if (r < 0) r = 0;
  b[lo] = t; b[hi] = t + e;
  if (C > 0) { b[0] = r * B[0] / C; b[3] = r * B[3] / C; } else b[0] = b[3] = r / 2;
}

/* One EM step from t to s; returns LR at t. */
static double em(const double *x, double n, int have_d, double d, const double *t, double *s) {
  double p[8], g[8], A[4] = {0}, B[4] = {0};
  law(t, p);
  double v = lr(x, n, p);
  if (!R_FINITE(v)) return v;
  for (int k = 0; k < 8; k++) g[k] = x[k] > 0 ? x[k] / p[k] : 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) {
    double m = t[i] * t[4 + j], q = t[8 + 4 * i + j];
    double u = m * q * g[c0[i][j]], w = m * (1 - q) * g[c1[i][j]];
    A[i] += u + w; B[j] += u + w;
    s[8 + 4 * i + j] = u + w > 0 ? u / (u + w) : q;
  }
  for (int i = 0; i < 4; i++) s[i] = A[i] / n;
  mbeta(B, n, have_d, d, s + 4);
  return v;
}

static double fit(const double *x, double n, int have_d, double d, double *t, int maxit, double tol, double stop) {
  double t1[NP], t2[NP], t3[NP], t4[NP], p[8], v = INFINITY, old = INFINITY;
  int calm = 0;
  for (int it = 0; it < maxit; it++) {
    v = em(x, n, have_d, d, t, t1);
    if (!R_FINITE(v)) return v;
    if (v <= stop) return v;
    if (old - v < tol) { if (++calm >= 5) return v; } else calm = 0;
    old = v;
    double v1 = em(x, n, have_d, d, t1, t2);
    double rr = 0, vv = 0;
    for (int k = 0; k < NP; k++) { double r = t1[k] - t[k], w = t2[k] - t1[k] - r; rr += r * r; vv += w * w; }
    if (rr < 1e-28 || vv < 1e-28 || !R_FINITE(v1)) { memcpy(t, t2, sizeof t2); continue; }
    double a = sqrt(rr / vv);
    if (a < 1) a = 1;
    /* longest step that keeps all shares non-negative */
    int ok = 0;
    for (int half = 0; half < 6 && !ok; half++) {
      ok = 1;
      for (int k = 0; k < NP; k++) {
        double r = t1[k] - t[k], w = t2[k] - t1[k] - r;
        t3[k] = t[k] + 2 * a * r + a * a * w;
        if (k >= 8) t3[k] = fmin2(fmax2(t3[k], 0), 1);
        else if (t3[k] < 0) { ok = 0; break; }
      }
      if (!ok) a = (a + 1) / 2;
    }
    if (!ok) { memcpy(t, t2, sizeof t2); continue; }
    double v3 = em(x, n, have_d, d, t3, t4);
    if (R_FINITE(v3) && v3 <= v1) memcpy(t, t4, sizeof t4); else memcpy(t, t2, sizeof t2);
  }
  law(t, p);
  return lr(x, n, p);
}

/* X: 8 x R matrix of counts; D: effects (length R; NA = free); start: 24 x S matrix of starting values, tried first;
   nr: number of further random starts; stop: a value at or below it ends the search for that sample.
   Returns list(T, par): the smallest LR found and its law's parameters. */
SEXP em_T(SEXP X_, SEXP D_, SEXP start_, SEXP nr_, SEXP maxit_, SEXP tol_, SEXP stop_) {
  cells();
  int R = ncols(X_), S = ncols(start_), nr = asInteger(nr_), maxit = asInteger(maxit_);
  double tol = asReal(tol_), stop = asReal(stop_), *X = REAL(X_), *D = REAL(D_);
  SEXP T = PROTECT(allocVector(REALSXP, R)), P = PROTECT(allocMatrix(REALSXP, NP, R));
  GetRNGstate();
  for (int r = 0; r < R; r++) {
    const double *x = X + 8 * r;
    double n = 0, best = INFINITY, d = D[r];
    int have = !ISNAN(d);
    for (int k = 0; k < 8; k++) n += x[k];
    for (int k = 0; k < NP; k++) REAL(P)[NP * r + k] = NA_REAL;
    for (int s = 0; s < S + nr && best > stop; s++) {
      double t[NP];
      if (s < S) {
        memcpy(t, REAL(start_) + NP * s, sizeof t);
        if (have && fabs(t[6] - t[5] - d) > 1e-12) {   /* give the start the effect d */
          double B[4], z = 0;
          for (int k = 0; k < 4; k++) z += B[k] = t[4 + k] + 1e-3;
          mbeta(B, z, 1, d, t + 4);
        }
      } else {
        double sh = s % 2 ? 0.3 : 1, z = 0;
        for (int k = 0; k < 4; k++) { t[k] = rgamma(sh, 1) + 1e-4; z += t[k]; }
        for (int k = 0; k < 4; k++) t[k] /= z;
        double B[4]; z = 0;
        for (int k = 0; k < 4; k++) { B[k] = rgamma(sh, 1) + 1e-4; z += B[k]; }
        for (int k = 0; k < 4; k++) B[k] /= z;
        mbeta(B, 1, have, d, t + 4);
        for (int k = 8; k < NP; k++) t[k] = 0.02 + 0.96 * unif_rand();
      }
      double v = fit(x, n, have, d, t, maxit, tol, stop);
      if (v < best) { best = v; memcpy(REAL(P) + NP * r, t, sizeof t); }
    }
    REAL(T)[r] = best;
    if (r % 64 == 0) R_CheckUserInterrupt();
  }
  PutRNGstate();
  SEXP out = PROTECT(allocVector(VECSXP, 2)), nm = PROTECT(allocVector(STRSXP, 2));
  SET_VECTOR_ELT(out, 0, T); SET_VECTOR_ELT(out, 1, P);
  SET_STRING_ELT(nm, 0, mkChar("T")); SET_STRING_ELT(nm, 1, mkChar("par"));
  setAttrib(out, R_NamesSymbol, nm);
  UNPROTECT(4);
  return out;
}
