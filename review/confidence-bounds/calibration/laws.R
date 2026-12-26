# Laws used by simulate.R, widths.R, split.R and resample.R. Source after common.R.
.cells_law <- function(y, z, x = 0) {           # X constant; Y and Z independent
  p <- numeric(8)
  for (i in 0:1) for (j in 0:1) p[uc_idx(x, i, j)] <- (if (i) y else 1 - y) * (if (j) z else 1 - z)
  p
}
.pw <- function(w) c(w, w, .45 - w, .05 - w, .05 - w, .45 - w, w, w)
.sim <- readRDS("../../../r-pkg/inst/extdata/uc_confint_simulation.rds")
.ends <- function(name) as.numeric(regmatches(.sim$laws$pieces[.sim$laws$law == name], gregexpr("-?[0-9.]+", .sim$laws$pieces[.sim$laws$law == name]))[[1L]])

# name, p, d (effects of the identified set to test), what (their description), kind
study_laws <- function(n) {
  u <- 1.66; L <- list()
  add <- function(name, p, d, what) L[[length(L) + 1L]] <<- list(name = name, p = p / sum(p), d = d, what = what)
  add("pStar", c(.36, .01, .09, .04, .04, .09, .01, .36), c(-.2, .3, .8), c("end", "middle", "end"))
  add("two_interval", .pw(.01), c(-37 / 44, -.75, -.25, 1 / 44), c("end", "end at gap", "end at gap", "end"))
  add("near_gap", .pw(u / 100), c(-(36 + u) / (45 - u), -(4 - u) / (5 - u), -u / (5 - u), u / (45 - u)), c("end", "end at gap", "end at gap", "end"))
  add("gap_closed", .pw(1 / 60), c(-.6, -11 / 15), c("isolated curve", "isolated curve"))
  add("p4545", .pw(0), c(-.8, 0), c("single point", "single point"))
  add("quarter", c(.25, .25, .25, 0, 0, 0, 0, .25), 0, "single point")
  add("vitA", .sim$law_p$vitA, .ends("vitA"), c("end", "end"))
  for (k in paste0("uc", 1:6)) {
    e <- .ends(k); a <- .sim$laws$ate[.sim$laws$law == k]
    add(k, .sim$law_p[[k]], c(e, a), c("end", "end", "true effect"))
  }
  add("X=0, half", .cells_law(.5, .5), c(-.5, .5), c("end", "end"))
  add("X=0, rare Y", .cells_law(7.4 / n, .5), c(-7.4 / n, 1 - 7.4 / n), c("end", "end"))
  add("X=Z=0, rare Y", .cells_law(1.36 / n, 0), -1.36 / n, "end")
  L
}
# Parameters of a law with effect d closest to p (for starting EM); LR at n = 1000 in attribute "T".
near_par <- function(p, d) {
  s <- em_T(1000 * p, d, nr = 30L, maxit = 20000L, tol = 1e-9, stop = 1e-7, par = TRUE)
  structure(s$par, T = s$T)
}
