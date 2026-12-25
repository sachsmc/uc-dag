// Exact distribution of LR = 2 n KL(phat || p) for X ~ multinomial(n, p), on a grid of step H.
//
// LR is a sum of Poisson deviances d(x, mu) = 2 (x log(x / mu) - (x - mu)) >= 0 with mu = n p_i,
// given that independent Poisson(mu) counts sum to n. The dynamic programme runs over
// (running count, running statistic). Every deviance is rounded to a multiple of H:
// mode 1 up, 0 to nearest, -1 down. Returns F[j] = P(rounded LR <= j H), j = 0, ..., J.
// Rounding up gives F[j] <= P(LR <= j H), so 1 - F[j] is an upper bound on the tail, up to
// floating-point error. No Poisson tail is dropped: cells or running totals left out have a
// deviance above J H, which 1 - F counts as "above" (for a running total this is the
// log-sum inequality).
#include <Rcpp.h>
using namespace Rcpp;

static inline double dev(double x, double mu) {
  return (x > 0 ? 2 * (x * std::log(x / mu) - (x - mu)) : 2 * mu);
}
static inline int cell(double d, double H, int mode) {
  double v = mode > 0 ? std::ceil(d / H) : mode < 0 ? std::floor(d / H) : std::floor(d / H + 0.5);
  return v > 1e9 ? 1000000000 : (int) v;
}
// Smallest and largest count in 0..n with deviance at most D.
static void range(double mu, double D, int n, int &lo, int &hi) {
  int a = 0, b = (int) std::min((double) n, std::floor(mu));
  if (dev(0, mu) > D) { while (b - a > 1) { int m = a + (b - a) / 2; if (dev(m, mu) > D) a = m; else b = m; } lo = b; } else lo = 0;
  a = (int) std::min((double) n, std::floor(mu)); b = n;
  if (dev(n, mu) > D) { while (b - a > 1) { int m = a + (b - a) / 2; if (dev(m, mu) > D) b = m; else a = m; } hi = a; } else hi = n;
}

// [[Rcpp::export]]
NumericVector lr_cdf(NumericVector p, int n, double cmax, double H, int mode) {
  std::vector<double> q;
  double tot = 0;
  for (double v : p) if (v > 0) { q.push_back(v); tot += v; }
  std::sort(q.begin(), q.end());
  const int k = q.size(), J = (int) std::floor(cmax / H + 1e-9), W = J + 1;
  const double D = (J + 1) * H;                     // slack of one step, so that modes 0 and -1 lose nothing
  const double Dt = D + k * H;
  std::vector<double> S(W, 0.0), T;
  S[0] = 1; int lo = 0, hi = 0; double M = 0;
  for (int i = 0; i < k - 1; i++) {
    const double mu = n * (q[i] / tot); M += mu;
    int xl, xh, nl, nh; range(mu, Dt, n, xl, xh); range(M, Dt, n, nl, nh);
    nl = std::max(nl, lo + xl); nh = std::min(nh, hi + xh);
    if (nl > nh) return NumericVector(W, 0.0);
    T.assign((size_t) (nh - nl + 1) * W, 0.0);
    for (int x = xl; x <= xh; x++) {
      const int s = cell(dev(x, mu), H, mode); if (s > J) continue;
      const double w = R::dpois(x, mu, 0);
      for (int c = std::max(lo, nl - x); c <= std::min(hi, nh - x); c++) {
        const double *__restrict a = &S[(size_t) (c - lo) * W];
        double *__restrict b = &T[(size_t) (c + x - nl) * W + s];
        for (int j = 0; j < W - s; j++) b[j] += w * a[j];
      }
    }
    S.swap(T); lo = nl; hi = nh;
  }
  NumericVector F(W);
  const double mu = n * (q[k - 1] / tot);
  for (int c = lo; c <= hi; c++) {
    const int x = n - c; if (x < 0) continue;
    const int s = cell(dev(x, mu), H, mode); if (s > J) continue;
    const double w = R::dpois(x, mu, 0); const double *a = &S[(size_t) (c - lo) * W];
    for (int j = 0; j < W - s; j++) F[j + s] += w * a[j];
  }
  const double z = R::dpois(n, n, 0);
  double acc = 0;
  for (int j = 0; j < W; j++) { acc += F[j] / z; F[j] = acc; }
  return F;
}
