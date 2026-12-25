# Run from review/confidence-bounds/: Rscript probe.R
# Feasibility probe for confidence bounds: let p range over a convex confidence region in the node LP.
# The slacks give the realized law m = phat - e_plus + e_minus, so a region {G m <= g} is just rows on them.
suppressMessages(pkgload::load_all("../../r-pkg", quiet = TRUE))
CRIT <- qchisq(.95, 7)
EP <- 41:48; EM <- 49:56
region_rows <- function(G, g, ph, nv) { A <- matrix(0, nrow(G), nv); A[, EP] <- -G; A[, EM] <- G; list(G = A, h = as.numeric(g - G %*% ph)) }
lr <- function(m, ph, N) { k <- ph > 0; if (any(m[k] <= 0)) return(Inf); 2 * N * sum(ph[k] * log(ph[k] / m[k])) }
# Tangent cut of the convex LR region at the boundary point between phat and an outside point m.
tangent <- function(m, ph, N, crit) {
  f <- function(t) { v <- lr(ph + t * (m - ph), ph, N); if (is.finite(v)) v - crit else 1e6 }
  t <- uniroot(f, c(0, 1), tol = 1e-12)$root; m0 <- ph + t * (m - ph)
  k <- ph > 0; a <- numeric(8); a[k] <- -2 * N * ph[k] / m0[k]
  list(a = a / max(abs(a)), b = (crit - lr(m0, ph, N) + sum(a * m0)) / max(abs(a)))
}
cp_box <- function(n, alpha = .05) { N <- sum(n); a <- alpha / 16
  lo <- ifelse(n == 0, 0, qbeta(a, n, N - n + 1)); hi <- ifelse(n == N, 1, qbeta(1 - a, n + 1, N - n))
  list(G = rbind(diag(8), -diag(8)), g = c(hi, -lo)) }
bracket <- function(ph, N, side, type = "lr", crit = CRIT, gap_tol = 1e-3, max_nodes = 3000L, range = NULL) {
  sgn <- if (side == "upper") 1 else -1
  prob <- .uc_bnb_problem(ph, "full"); nv <- prob$nv
  cv <- numeric(nv); cv[7] <- -sgn; cv[6] <- sgn
  if (type == "box") { b <- cp_box(round(ph * N)); G <- b$G; g <- b$g } else {
    b <- cp_box(round(ph * N), 1e-6); G <- b$G; g <- b$g          # loose start; the tangents do the work
    G <- rbind(diag(8), -diag(8)); g <- c(rep(1, 8), rep(0, 8)) }
  if (!is.null(range)) { }
  lps <- 0L
  solve_box <- function(box) {
    for (it in 1:60) {
      ex <- region_rows(G, g, ph, nv); ex$cvec <- cv
      if (!is.null(range)) { R <- matrix(0, 2, nv); R[1, 6] <- 1; R[1, 7] <- -1; R[2, 6] <- -1; R[2, 7] <- 1
        ex$G <- rbind(ex$G, R); ex$h <- c(ex$h, -range[1], range[2]) }
      r <- .uc_node_lp(prob, box, extra = ex); lps <<- lps + 1L
      if (r$status != 0L || type == "box") return(r)
      m <- pmax(0, ph - r$x[EP] + r$x[EM])
      if (lr(m, ph, N) <= crit * (1 + 1e-4)) return(r)
      ct <- tangent(m, ph, N, crit); G <<- rbind(G, ct$a); g <<- c(g, ct$b)
    }
    r
  }
  inc <- -Inf
  boxes <- list(.uc_full_box()); r0 <- solve_box(boxes[[1]])
  if (r0$status != 0L) return(list(outer = NA, inner = NA, nodes = 0, lps = lps, cuts = nrow(G) - 16, complete = TRUE))
  xs <- list(r0$x); ub <- -r0$obj; alive <- TRUE; nodes <- 0L; pruned <- -Inf; complete <- TRUE
  repeat {
    live <- which(alive); if (!length(live)) break
    k <- live[which.max(ub[live])]; if (ub[k] <= inc + gap_tol) break
    if (nodes >= max_nodes) { complete <- FALSE; break }
    alive[k] <- FALSE; nodes <- nodes + 1L; box <- boxes[[k]]; x <- xs[[k]]
    al <- pmax(0, x[1:4]); al <- al / sum(al); b <- .uc_full_box(); b$aL <- b$aU <- al
    r <- solve_box(b); if (r$status == 0L) inc <- max(inc, -r$obj)
    if (!is.null(range) && is.finite(inc)) break
    gap <- abs(matrix(x[9:24], 4, 4) - outer(x[1:4], x[5:8])); ij <- arrayInd(which.max(gap), c(4, 4))
    sa <- (box$aU[ij[1]] - box$aL[ij[1]]) >= (box$bU[ij[2]] - box$bL[ij[2]])
    co <- if (sa) ij[1] else ij[2] + 4L
    if (max(gap) < 1e-12) co <- which.max(c(box$aU - box$aL, box$bU - box$bL))
    for (nb in .uc_split_box(box, co)) {
      if (!.uc_box_ok(nb)) next
      r <- solve_box(nb); if (r$status == 2L) next
      v <- if (r$status == 0L) -r$obj else ub[k]
      if (v <= inc + gap_tol) { pruned <- max(pruned, v); next }
      boxes[[length(boxes) + 1]] <- nb; xs[[length(xs) + 1]] <- if (r$status == 0L) r$x else x; ub <- c(ub, v); alive <- c(alive, TRUE)
    }
  }
  open <- if (any(alive)) max(ub[alive]) else -Inf
  list(outer = sgn * max(open, pruned, inc), inner = sgn * inc, nodes = nodes, lps = lps, cuts = nrow(G) - 16, complete = complete)
}
laws <- list(pStar = c(.36, .01, .09, .04, .04, .09, .01, .36), two_int = c(.01, .01, .44, .04, .04, .44, .01, .01),
             vitA = c(74, 0, 11514, 0, 34, 12, 2385, 9663) / 23682, uc_not_iv = c(.25, .25, .25, 0, 0, 0, 0, .25))
Ns <- list(pStar = c(200, 1000, 10000), two_int = c(200, 1000, 10000), vitA = 23682, uc_not_iv = c(200, 1000))
jobs <- list(); for (l in names(laws)) for (N in Ns[[l]]) for (ty in c("lr", "box")) jobs[[length(jobs) + 1]] <- list(l = l, N = N, ty = ty)
res <- parallel::mclapply(jobs, function(j) {
  t0 <- proc.time()[["elapsed"]]; p <- laws[[j$l]]
  a <- bracket(p, j$N, "lower", j$ty); b <- bracket(p, j$N, "upper", j$ty)
  m <- uc_manski_ate_bounds(p)
  data.frame(law = j$l, N = j$N, region = j$ty, lo = a$outer, hi = b$outer, lo_in = a$inner, hi_in = b$inner, manski_lo = m$ate_lo, manski_hi = m$ate_hi,
             nodes = a$nodes + b$nodes, lps = a$lps + b$lps, cuts = a$cuts + b$cuts, done = a$complete && b$complete, sec = proc.time()[["elapsed"]] - t0)
}, mc.cores = 8, mc.preschedule = FALSE)
options(width = 200)
bad <- vapply(res, inherits, NA, "try-error"); if (any(bad)) print(res[bad])
d <- do.call(rbind, res[!bad]); d[, 4:9] <- round(d[, 4:9], 4); d$sec <- round(d$sec, 1); print(d)
# Does the gap of the two-interval law survive sampling error?  Range [-0.6, -0.4] is inside the gap (-0.75, -0.25).
gp <- parallel::mclapply(c(100, 200, 500, 1000, 2000, 5000), function(N) { t0 <- proc.time()[["elapsed"]]
  r <- bracket(laws$two_int, N, "upper", "lr", range = c(-.6, -.4))
  data.frame(N = N, excluded = r$complete && !is.finite(r$inner), complete = r$complete, nodes = r$nodes, sec = round(proc.time()[["elapsed"]] - t0, 1)) }, mc.cores = 6)
print(do.call(rbind, gp))
