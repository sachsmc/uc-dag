suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
job <- function(k) { set.seed(1000 + k)
  iv <- k %% 4 == 0; n <- sample(c(1, 5, 10, 30, 100, 1000, 10000, 1e5, 5e6, 1e8), 1); method <- sample(c("lr", "lr_chisq", "lr_finite", "box"), 1); level <- sample(c(.5, .8, .9, .95, .99), 1)
  sh <- sample(c(.1, .3, 1), 1); g <- function() { a <- rgamma(4, sh) + 1e-12; a / sum(a) }
  al <- g(); if (iv) { al[2:3] <- 0; al <- al / sum(al) }; be <- g(); w0 <- outer(al, be) * matrix(if (runif(1) < .5) runif(16) else rbinom(16, 1, .5), 4)
  p <- .uc_law_from_types(al, be, w0); x <- rmultinom(1, n, p)[, 1]
  r <- suppressMessages(uc_confidence_region(x, level, method)); inside <- .uc_region_contains(r, p)
  model <- if (iv) "iv" else "uc"; d <- be[3] - be[2]
  t <- system.time({ lo <- .uc_region_bracket(r, "lower", model, time_limit = 60); hi <- .uc_region_bracket(r, "upper", model, time_limit = 60) })[[3]]
  e <- d
  if (inside) { if (iv) { b <- uc_balke_pearl_bounds(p); if (b$ok) e <- c(d, b$ate_lo, b$ate_hi) } else e <- c(d, uc_ate_bracket(p, "lower", gap_tol = 1e-3, time_limit = 10)$inner, uc_ate_bracket(p, "upper", gap_tol = 1e-3, time_limit = 10)$inner) }
  viol <- if (inside) max(lo$outer - e, e - hi$outer, na.rm = TRUE) else NA
  if (inside && (is.na(lo$outer) || is.na(hi$outer))) viol <- Inf
  # witness: shares, law from masses, membership, effect; written out here
  wit <- function(b) { w <- b$witness; if (is.null(w)) return(0); max(abs(sum(w$alpha) - 1), abs(sum(w$beta) - 1), -w$w0, w$w0 - outer(w$alpha, w$beta), abs(w$ate - (w$beta[3] - w$beta[2])), abs(b$inner - w$ate), abs(sum(w$law) - 1), if (iv) w$alpha[2:3]) }
  ex <- function(b) { w <- b$witness; if (is.null(w)) return(-Inf); if (method == "box") max(r$G %*% w$law - r$g) else 2 * sum(ifelse(x > 0, x * log(x / (n * w$law)), 0)) - r$critical_value }
  # the effect of the true law is allowed; a range beyond the outer bound is excluded
  q <- if (inside) .uc_region_bracket(r, "upper", model, ate_range = d + c(-1, 1) * 1e-3, time_limit = 30)$status else NA
  z <- if (!is.na(hi$outer) && hi$outer < .99) .uc_region_bracket(r, "upper", model, ate_range = c(hi$outer + 1e-3, 1), time_limit = 30)$status else NA
  data.frame(k, model, n, method, level, inside, viol, wit = max(wit(lo), wit(hi)), excess = max(ex(lo), ex(hi)), lo = lo$status, hi = hi$status, done = lo$complete && hi$complete, gap = max(hi$outer - hi$inner, lo$inner - lo$outer), q, z, fail = lo$lp_failures + hi$lp_failures, nodes = lo$nodes + hi$nodes, sec = t) }
N <- 600L; L <- parallel::mclapply(1:N, function(k) tryCatch(job(k), error = function(e) paste(k, conditionMessage(e))), mc.cores = 14, mc.preschedule = FALSE)
bad <- vapply(L, is.character, NA); print(unlist(L[bad])); D <- do.call(rbind, L[!bad]);
cat("cases", nrow(D), "true law inside", sum(D$inside), "\nworst violation", max(D$viol, na.rm = TRUE), "\nworst witness error", max(D$wit), "\nworst region excess (lr)", max(D$excess[D$method != "box"]), "(box)", max(D$excess[D$method == "box"]), "\nLP failures", sum(D$fail), "\n")
print(table(D$model, D$lo)); print(table(D$model, D$hi)); print(table(true_effect = D$q, useNA = "i")); print(table(beyond = D$z, useNA = "i"))
print(D[!D$done, ]); print(round(quantile(D$sec, c(.5, .9, .99, 1)), 2)); print(D[which(D$viol > 1e-6 | D$q == "excluded" | D$z == "allowed"), ])
