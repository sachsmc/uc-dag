# Step 4A (R track): Test exact p-only bounds from g300 ({1, 2, 13, 17}), d175 ({1, 15, 17}),
# and {1, 24} (general eps >= 0) across the 28-gap benchmark + 5,000 true sparse UC draws!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

# Check g300's 5-cut algebraic constraint in (a0, a1, s, b0, b1, t):
#   1) a0*(1-b0) >= p010, a1*b1 >= p100, (1-a1)*(1-b1) >= p111
#   2) (a0 - s)*b1 + (1 - a0 - a1 + s)*(b1 - t) <= U27
#   3) s*(1 - b0) + (a1 - s)*(1 - b0 - b1 + t) <= U39
# Notice:
#   Add (2) + (3):
#     (a0 - s)*b1 + s*(1 - b0) + (1 - a0 - a1 + s)*(b1 - t) + (a1 - s)*(1 - b0 - b1 + t) <= U27 + U39!
#   Also notice directly from (2) and (3):
#     (2) >= (1 - a1)*beta_10  AND  (3) >= a1 * beta_11,
#     Wait: at g300, U27 = 0.04748, U39 = 0.05339, p010 = 0.04673, p100 = 0.10995, p111 = 0.27864!
#     Check: 1 - b0 = beta_10 + beta_11 <= U27 / (1 - a1) + U39 / a1  (ALWAYS TRUE!!)!
#     Wait: WHY didn't g300 violate `p010 <= 1 - b0 <= U27/(1-a1) + U39/a1`?
#     Because if `1 - b0` is small, `a0` must be close to 1 (since `a0*(1-b0) >= p010`),
#     AND when `a0` is large (`a0 = alpha_00 + alpha_01`), check:
#       `cut 27` = (a0 - s)*b1 + (1 - a0 - a1 + s)*(b1 - t) >= (a0 - s)*b1
#       `cut 39` = s*(1 - b0) + (a1 - s)*(1 - b0 - b1 + t) >= s*(1 - b0)!
#     AND look at the weighted sum `cut 27 / b1 + cut 39 / (1 - b0)`:
#       `(a0 - s) + s = a0`!!
#     WAIT A SECOND!! STOP AND CHECK THAT!!
#       cut 27 >= (a0 - s) * b1      ==>  (a0 - s) <= U27 / b1 !!
#       cut 39 >= s * (1 - b0)       ==>  s        <= U39 / (1 - b0) !!
#     ADD THEM TOGETHER:
#       a0 = (a0 - s) + s <= U27 / b1 + U39 / (1 - b0) !!
#     AND `cut 203` says a0 * (1 - b0) >= p010  ==>  a0 >= p010 / (1 - b0) !!
#     WAIT A SECOND!! PLUG THAT IN!!
#       p010 / (1 - b0) <= a0 <= U27 / b1 + U39 / (1 - b0)
#       ==>  (p010 - U39) / (1 - b0) <= U27 / b1  (Wait: on g300, p010 = 0.04673 < 0.05339 = U39!)
#     WAIT: why didn't `a0 <= U27/b1 + U39/(1-b0)` contradict on g300? Because `p010 < U39`!
#     Then WHY did g300 fail `{27, 39, 203, 1, 195}`?!
#     Let's print the EXACT optimal `(alpha, beta)` on `g300` for `{27, 39, 203, 1, 195}`!
set.seed(999); draws <- lapply(1:300, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
g300 <- draws[[300]]
cat("\n=== g300 values ===\n")
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
print(setNames(round(g300, 5), p_names))

# Optimize (a0, a1, s, b0, b1, t) on ONLY the 5 cuts of g300 to see what pinches!
sub5 <- c(27, 39, 203, 1, 195)
best <- Inf; best_par <- NULL
for (r in 1:60) {
  par0 <- rnorm(6, 0, 1.5)
  fit <- optim(par0, function(par) {
    a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
    b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
    max(as.numeric(canon_M[sub5, ] %*% as.numeric(outer(a, b))) - as.numeric(canon_P[sub5, ] %*% g300))
  }, method = "Nelder-Mead", control = list(maxit = 1000))
  if (fit$value < best) { best <- fit$value; best_par <- fit$par }
}
a <- exp(c(0, best_par[1:3]) - max(c(0, best_par[1:3]))); a <- a / sum(a)
b <- exp(c(0, best_par[4:6]) - max(c(0, best_par[4:6]))); b <- b / sum(b)
cat(sprintf("g300 5-cut min_viol = %.6f\n", best))
cat("alpha =", round(a, 5), "\nbeta  =", round(b, 5), "\n")
cat("a0=", a[1]+a[3], "a1=", a[1]+a[2], "s=", a[1], "| b0=", b[1]+b[3], "b1=", b[1]+b[2], "t=", b[1], "\n")
cat("slacks on {27, 39, 203, 1, 195}:",
    round(as.numeric(canon_P[sub5, ] %*% g300) - as.numeric(canon_M[sub5, ] %*% as.numeric(outer(a, b))), 6), "\n")
