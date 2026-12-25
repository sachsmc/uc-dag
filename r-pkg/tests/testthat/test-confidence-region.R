# Confidence regions for the cell probabilities: cut-offs, membership, tangent rows, coverage.

p_star <- c(.36, .01, .09, .04, .04, .09, .01, .36)
rlaw <- function(shape = 0.5, zeros = 0) {
  p <- rgamma(8, shape) + 1e-8
  if (zeros > 0) p[sample(8, zeros)] <- 0
  p / sum(p)
}
# For each column m of M, the last law inside the region on the segment from phat to m. The
# statistic is written out here, independently of the package helpers.
boundary_laws <- function(r, M) {
  M <- as.matrix(M); ph <- r$phat; k <- ph > 0
  inside <- function(P) {
    if (r$method == "box") return(colSums(r$G %*% P > r$g) == 0)
    2 * r$n * colSums(ph[k] * log(ph[k] / P[k, , drop = FALSE])) <= r$critical_value
  }
  at <- function(t) ph + rep(t, each = 8) * (M - ph)
  lo <- numeric(ncol(M)); hi <- lo + 1
  for (i in 1:50) { t <- (lo + hi) / 2; o <- inside(at(t)); lo[o] <- t[o]; hi[!o] <- t[!o] }
  at(lo)
}
rlaws <- function(k, shapes) vapply(1:k, function(i) rlaw(sample(shapes, 1), zeros = i %% 6), numeric(8))

test_that("counts and level are validated", {
  f <- uc_confidence_region
  expect_error(f(rep(0.125, 8)), "whole numbers, not proportions")
  expect_error(f(c(NA, 1:7)), "finite")
  expect_error(f(c(Inf, 1:7)), "finite")
  expect_error(f(c(-1, 1:7)), "non-negative")
  expect_error(f(rep(0, 8)), "all be zero")
  expect_error(f(1:7), "length 8")
  expect_error(f(array(1, c(2, 4))), "2 x 2 x 2")
  expect_error(f(as.character(1:8)), "numeric")
  expect_error(f(setNames(1:8, rev(.uc_cells))), "order")
  for (l in list(0, 1, 95, NA_real_, c(.9, .95), "0.95")) expect_error(f(10 * 1:8, level = l), "level")
  expect_error(f(1:8, method = "wald"))
})

test_that("a table and a vector give the same region in the canonical order", {
  d <- expand.grid(x = 0:1, y = 0:1, z = 0:1)
  counts <- c(10, 20, 30, 40, 50, 60, 70, 81)
  tab <- table(d[rep(1:8, counts), ])
  a <- uc_confidence_region(tab); b <- uc_confidence_region(counts)
  expect_equal(a, b)
  expect_s3_class(a, "uc_confidence_region")
  expect_identical(names(a), c("counts", "n", "phat", "level", "method", "critical_value", "G", "g"))
  expect_identical(unname(a$counts), counts)
  expect_identical(a$counts[[uc_idx(1, 0, 1)]], 60)
  expect_identical(dim(a$G), c(16L, 8L))
  expect_error(uc_confidence_region(aperm(tab, c(3, 2, 1))), "\\[x, y, z\\]")
  expect_error(uc_confidence_region(tab[2:1, , ]), "0, 1")
})

test_that("stored lr cut-offs have the expected size and worst case", {
  cut95 <- function(n) uc_confidence_region(c(n, rep(0, 7)))$critical_value
  expect_lte(abs(cut95(20) - 15.8), 0.15 + 1e-9)
  v <- vapply(c(30:60, 77, 100, 200, 1000, 2345, 23682, 1e5), cut95, 0)
  expect_lte(max(abs(v - 15.6)), 0.15 + 1e-9)
  tab <- utils::read.csv(system.file("extdata", "uc_lr_cutoffs.csv", package = "ucbinary"))
  expect_setequal(tab$level, c(.90, .95, .99))
  expect_true(all(tab$worst_tail <= 1 - tab$level + 1e-12))
  expect_true(all(tab$cutoff > tab$found))
  # The chi-square value is too small in the worst case. (At n = 10 and level 0.99 it is not.)
  expect_true(all((tab$cutoff > qchisq(tab$level, 7))[tab$n >= 20]))
})

test_that("lr takes the larger neighbour between sample sizes and falls back outside the table", {
  tab <- utils::read.csv(system.file("extdata", "uc_lr_cutoffs.csv", package = "ucbinary"))
  for (l in c(.90, .95, .99)) {
    t1 <- tab[tab$level == l, ]
    i <- which(diff(t1$n) > 1)
    expect_identical(vapply(t1$n[i] + 1, .uc_lr_cutoff, 0, level = l), as.numeric(pmax(t1$cutoff[i], t1$cutoff[i + 1])))
    expect_identical(vapply(t1$n, .uc_lr_cutoff, 0, level = l), as.numeric(t1$cutoff))
  }
  expect_message(r <- uc_confidence_region(c(3, 1, 0, 0, 0, 0, 0, 1)), "lr_finite")
  expect_identical(r$method, "lr_finite")
  expect_message(uc_confidence_region(1e5 * 1:8), "n = 3600000 and level = 0.95")
  expect_message(r <- uc_confidence_region(10 * 1:8, level = 0.8), "lr_finite")
  expect_equal(r, uc_confidence_region(10 * 1:8, level = 0.8, method = "lr_finite"))
  expect_silent(uc_confidence_region(10 * 1:8, level = 1 - 0.05))
})

test_that("lr_finite and lr_chisq critical values match the reference values", {
  crit <- function(n, m, ...) uc_confidence_region(c(n, rep(0, 7)), method = m, ...)$critical_value
  v <- vapply(c(100, 200, 1000, 23682), crit, 0, m = "lr_finite") / 2
  expect_lte(max(abs(v - c(14.81, 15.22, 15.53, 15.61))), 0.01)
  expect_true(is.finite(crit(1, "lr_finite")) && is.finite(crit(1e8, "lr_finite")))
  expect_equal(crit(100, "lr_chisq"), qchisq(.95, 7))
  expect_equal(crit(100, "lr_chisq", level = .9), qchisq(.9, 7))
})

test_that("the box matches binom.test", {
  for (counts in list(c(0, 3, 10, 0, 50, 7, 1, 29), c(0, 0, 0, 12, 0, 0, 0, 0))) for (level in c(.90, .95)) {
    r <- uc_confidence_region(counts, level, "box")
    ci <- vapply(counts, function(x) as.numeric(binom.test(x, sum(counts), conf.level = 1 - (1 - level) / 8)$conf.int), numeric(2))
    expect_equal(r$g, c(ci[2, ], -ci[1, ]), tolerance = 1e-10)
    expect_true(is.na(r$critical_value))
  }
})

test_that("starting rows of the likelihood regions are the exact range of each cell", {
  set.seed(1)
  for (counts in list(c(0, 3, 10, 0, 50, 7, 1, 29), c(200, 1, 0, 0, 0, 0, 0, 0))) {
    r <- uc_confidence_region(counts)
    expect_lte(max(r$G %*% boundary_laws(r, rlaws(500, c(.1, .5, 2))) - r$g), 1e-9)
    # Moving one cell and rescaling the rest attains the end point.
    for (i in which(counts > 0)) for (end in c(r$g[i], -r$g[i + 8])) {
      m <- r$phat * (1 - end) / (1 - r$phat[i]); m[i] <- end
      expect_equal(.uc_lr_stat(r$counts, m), r$critical_value, tolerance = 1e-6)
    }
  }
})

test_that("1,000 random tangents cut off their law and no law in the region", {
  set.seed(20261225)
  worst <- -Inf; uncut <- 0L; done <- 0L
  while (done < 1000L) {
    n <- sample(c(10, 30, 100, 1000, 20000), 1)
    r <- uc_confidence_region(rmultinom(1, n, rlaw(sample(c(.1, .5, 2), 1)))[, 1],
                              method = sample(c("lr", "lr_chisq", "lr_finite", "box"), 1))
    m <- rlaw(sample(c(.1, .5, 2), 1), zeros = sample(0:5, 1))
    if (done %% 3L == 0L) m <- r$phat + runif(1, 1e-3, .2) * (m - r$phat)
    if (.uc_region_contains(r, m)) next
    done <- done + 1L
    ct <- .uc_region_tangent(r, m)
    inside <- cbind(r$phat, boundary_laws(r, cbind(m, rlaws(20, c(.1, 1)))))
    worst <- max(worst, ct$G %*% inside - ct$g)
    uncut <- uncut + !(sum(ct$G * m) > ct$g)
  }
  expect_lte(worst, 1e-9)
  expect_identical(uncut, 0L)
})

test_that("tangents work with zero counts, zero cells, a single non-zero cell, and laws just outside", {
  counts <- list(c(0, 0, 45, 5, 5, 45, 0, 0), c(0, 0, 0, 40, 0, 0, 0, 0))
  set.seed(3)
  for (x in counts) for (method in c("lr", "lr_chisq", "lr_finite", "box")) {
    r <- uc_confidence_region(x, method = method)
    expect_true(.uc_region_contains(r, r$phat))
    expect_error(.uc_region_tangent(r, r$phat), "inside")
    b <- boundary_laws(r, rep(1 / 8, 8))[, 1]
    out <- list(as.numeric(x == 0) / sum(x == 0), replace(numeric(8), 1, 1), rep(1 / 8, 8),
                r$phat + (1 + 1e-9) * (b - r$phat))
    for (m in out) {
      expect_false(.uc_region_contains(r, m))
      ct <- .uc_region_tangent(r, m)
      expect_true(all(is.finite(c(ct$G, ct$g))) && sum(ct$G * m) > ct$g)
      expect_lte(max(ct$G %*% boundary_laws(r, rlaws(100, c(.1, .5, 2)))) - ct$g, 1e-9)
    }
  }
})

test_that("coverage: chi-square region at pStar, and lr against chi-square at an unfavourable law", {
  skip_on_cran()
  set.seed(1)
  cover <- function(p, n, method, reps) {
    x <- rmultinom(reps, n, p)
    crit <- uc_confidence_region(x[, 1], method = method)$critical_value
    covered <- 2 * colSums(ifelse(x > 0, x * log(x / (n * p)), 0)) <= crit
    direct <- apply(x[, 1:200], 2, function(k) .uc_region_contains(uc_confidence_region(k, method = method), p))
    expect_identical(covered[1:200], direct)
    mean(covered)
  }
  expect_lte(abs(cover(p_star, 1000, "lr_chisq", 20000) - 0.95), 0.01)
  p <- c(rep(0.0286, 7), 1 - 7 * 0.0286)   # seven cells with 2.86 expected counts, n = 100
  expect_lte(cover(p, 100, "lr_chisq", 20000), 0.93)
  expect_gte(cover(p, 100, "lr", 20000), 0.95)
})
