# The stored examples behind the confidence-bounds vignette and the slides.

examples <- function() readRDS(system.file("extdata", "uc_confint_examples.rds", package = "ucbinary"))

test_that("stored examples agree with fresh calls", {
  ex <- examples()
  for (m in names(ex$pstar)) {
    old <- ex$pstar[[m]]
    new <- uc_ate_confint(1000 * ex$laws$pstar, model = m, grid_n = 0)
    expect_identical(new$region$critical_value, old$region$critical_value)
    expect_equal(new$interval, old$interval, tolerance = 1e-6)
    expect_equal(new$estimate, old$estimate, tolerance = 1e-6)
  }
  for (g in c("two", "not_uc")) for (n in names(ex[[g]])) {
    expect_equal(unname(ex[[g]][[n]]$region$counts), round(as.numeric(n) * ex$laws[[g]]))
  }
  expect_equal(unname(ex$vita$uc$region$counts), c(74, 0, 11514, 0, 34, 12, 2385, 9663))
})

test_that("stored gaps are excluded by a fresh search", {
  ex <- examples()
  for (n in c("2000", "5000")) {
    b <- ex$two[[n]]
    expect_equal(nrow(b$gaps), 1L)
    mid <- mean(b$gaps)
    expect_identical(.uc_region_bracket(b$region, "upper", ate_range = c(mid, mid))$status, "excluded")
  }
})

test_that("stored proofs can be checked again", {
  p <- examples()$exact$exact
  expect_true(p$complete)
  expect_length(p$proofs, 3L)
  expect_true(all(vapply(p$proofs, function(q) uc_check_proof(q)$valid, NA)))
})

test_that("unfinished searches and rejections are recorded as such", {
  ex <- examples()
  for (b in c(ex$two, ex$not_uc, ex$vita)) expect_identical(b$complete, all(b$finished))
  expect_identical(vapply(ex$not_uc, function(b) nrow(b$set) == 0L, NA),
                   vapply(ex$not_uc, function(b) b$status == "model_rejected", NA))
  expect_setequal(unique(ex$power$status), c("ok", "model_rejected"))
})
