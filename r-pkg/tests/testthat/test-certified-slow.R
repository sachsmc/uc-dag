# Slow regression tests: the certified solver against the independent reference results
# (review/independent/reference/ in the source repository, review/independent-review-2.md,
# tasks T2-T6). The reference files used here are copied into inst/extdata/reference/.
# Run from the package root (r-pkg/):
#   UC_SLOW_TESTS=1 Rscript -e 'devtools::test(filter = "certified-slow")'
# UC_SLOW_FROM_CACHE=1 checks inst/extdata/uc_benchmarks.rds instead of recomputing (about
# an hour; see inst/scripts/certify_benchmarks.R).

test_that("certified benchmarks match the independent reference (slow)", {
  skip_if_not(Sys.getenv("UC_SLOW_TESTS") == "1", "set UC_SLOW_TESTS=1 to run the slow tests")
  source(system.file("scripts", "certify_benchmarks.R", package = "ucbinary"), local = environment())
  ref <- system.file("extdata", "reference", package = "ucbinary")
  cache <- system.file("extdata", "uc_benchmarks.rds", package = "ucbinary")
  from_cache <- Sys.getenv("UC_SLOW_FROM_CACHE") == "1"
  B <- if (from_cache) readRDS(cache) else list()
  if (!from_cache) {
    B$gaps <- uc_bench_gaps(verbose = FALSE)
    B$slices <- uc_bench_slices()
    B$specificity <- uc_bench_specificity(B$slices)
    B$relaxations <- uc_bench_relaxations(B$gaps)
    B$ate <- uc_bench_ate()
  }

  # T2. Benchmark classification of all Evans-passing draws and the hand-built cases
  cls <- read.csv(file.path(ref, "classification.csv"), stringsAsFactors = FALSE)
  cls <- cls[grepl("^g[0-9]+$", cls$name) | cls$name %in% c("anti_40_50", "p_diag"), ]
  m <- merge(cls, B$gaps, by = "name", suffixes = c("_ref", "_r"))
  expect_uc(nrow(m) == nrow(cls) && nrow(cls) == 645L, "all 643 Evans-passing draws + 2 hand-built cases compared")
  bad <- m$name[m$status_ref != m$status_r]
  expect_uc(!length(bad), paste("benchmark classification differs from the reference:", paste(bad, collapse = ", ")))
  expect_uc(sum(B$gaps$status == "non_member") == 32L, "32 certified gaps (g74 settled by exact escalation)")
  expect_uc(B$gaps$certificate[B$gaps$name == "g74"] == "bnb_exact", "g74 is certified in exact arithmetic")

  # T3. Slice classifications
  slice_expect <- function(pts_file, wit_file, prefix) {
    S <- read.csv(file.path(ref, pts_file), stringsAsFactors = FALSE)
    W <- read.csv(file.path(ref, wit_file), stringsAsFactors = FALSE)
    ij <- do.call(rbind, strsplit(sub(paste0("^", prefix), "", sub("_c[0-2]$", "", S$name)), "_"))
    cl <- as.integer(sub(".*_c", "", S$name))
    data.frame(i = as.integer(ij[, 1]), j = as.integer(ij[, 2]),
               expect = ifelse(cl == 2L | S$name %in% W$name, "member", "non_member"), stringsAsFactors = FALSE)
  }
  for (sl in list(list(B$slices$fig41b, "slice.csv", "slice_w.csv", "s", "Fig 4.1B"),
                  list(B$slices$fig43, "slice43.csv", "slice43_w.csv", "k", "Fig 4.3"))) {
    e <- slice_expect(sl[[2]], sl[[3]], sl[[4]])
    mm <- merge(e, sl[[1]][, c("i", "j", "status")], by = c("i", "j"))
    expect_uc(nrow(mm) == nrow(e), paste(sl[[5]], ": every reference point compared"))
    dd <- mm[mm$expect != mm$status, ]
    diff_ij <- sprintf("(%d,%d)", dd$i, dd$j)
    expect_uc(!length(diff_ij), paste(sl[[5]], "classification differs at", paste(diff_ij, collapse = " ")))
  }
  expect_uc(sum(B$slices$fig41b$status == "non_member" & B$slices$fig41b$certificate != "evans") == 2L,
              "Fig 4.1B: exactly 2 Evans-passing points are not UC")
  expect_uc(sum(B$slices$fig43$status == "non_member" & B$slices$fig43$certificate != "k159") == 24L,
              "Fig 4.3: exactly 24 points between uc_k159_poly and UC")

  # T4. Specificity: the certified procedure never rejects a true UC distribution
  sp <- B$specificity
  expect_uc(all(sp$certified_non_member == 0L), "no certified non_member in any specificity set")
  expect_uc(all(c("S1", "S2", "S3", "S4", "S5") %in% sp$set), "all five specificity sets present")

  # T5. ATE brackets (reference: ../review/independent/reference/ate_brackets.txt)
  refb <- list(`UC draw 3` = c(-0.0802, -0.0800, 0.8315, 0.8316), `UC draw 6` = c(-0.7814, -0.7812, 0.1832, 0.1833),
               `UC draw 11` = c(-0.1432, -0.1430, 0.8095, 0.8097), `UC draw 12` = c(-0.2852, -0.2850, 0.6349, 0.6351),
               p_ok = c(-0.8566, -0.8565, 0.0156, 0.0156))
  for (nm in names(refb)) {
    b <- B$ate$bounds[[nm]]; r <- refb[[nm]]
    ok <- b$inner[1] >= r[1] - 2e-4 && b$inner[1] <= r[2] + 2e-4 && b$inner[2] >= r[3] - 2e-4 && b$inner[2] <= r[4] + 2e-4 &&
      b$outer[1] <= b$inner[1] && b$outer[2] >= b$inner[2] && b$outer[1] >= r[1] - 4e-4 && b$outer[2] <= r[4] + 4e-4
    expect_uc(ok, paste(nm, ": ATE bracket matches the reference"))
  }
  b45 <- B$ate$bounds$anti_45_45
  expect_uc(b45$disconnected && max(abs(b45$inner - c(-0.8, 0))) < 1e-6, "p4545: {-0.8, 0} with a certified gap")

  # T6. Monotone relaxation verdicts on the gaps
  R <- B$relaxations
  fails <- R == "fails"
  chains <- list(c("Orbit 1 (Evans 4.2)", "Orbits 1 + 7", "9 decoupled orbits (104)", "104 + Orbit 24 (106)",
                   "126-cut relaxation", "All 204 cuts"),
                 c("Orbit 1 (Evans 4.2)", "Orbits 1 + 24", "104 + Orbit 24 (106)"))
  for (ch in chains) for (k in seq_len(length(ch) - 1L)) {
    expect_uc(all(!fails[, ch[k]] | fails[, ch[k + 1L]]), paste("monotone:", ch[k], "->", ch[k + 1L]))
  }
  expect_uc(all(fails[, "All 204 cuts"]), "the full 204-cut model rejects every gap")
  passes <- R == "passes"
  for (ch in chains) for (k in seq_len(length(ch) - 1L)) {
    expect_uc(all(!passes[, ch[k + 1L]] | !fails[, ch[k]]), paste("no superset passes where a subset fails:", ch[k + 1L]))
  }
  unk <- which(R == "unknown", arr.ind = TRUE)
  if (nrow(unk)) message("Unknown relaxation verdicts (budget exhausted):",
                     paste0(rownames(R)[unk[, 1]], " / ", colnames(R)[unk[, 2]], collapse = "; "), "\n")

  # Exact-arithmetic certificates for the headline non-members (B5.1)
  if (!from_cache) B$exact <- uc_bench_exact(B$gaps, B$slices)
  if (!is.null(B$exact)) {
    expect_uc(nrow(B$exact) == 32L + 2L + 27L, "32 gaps + 2 + 27 non-Evans slice non-members certified in exact mode")
    expect_uc(all(B$exact$status == "non_member" & B$exact$certificate == "bnb_exact" & B$exact$distance_lb > 0),
                "every headline non-member is certified in exact rational arithmetic")
  }
})

# The ATE identified sets along the path p_w of the "ate-bounds" vignette
# (inst/scripts/ate_family.R; a few minutes with UC_BENCH_JOBS workers, about fifteen on one core).
test_that("the ATE identified sets along the path p_w are certified (slow)", {
  skip_if_not(Sys.getenv("UC_SLOW_TESTS") == "1", "set UC_SLOW_TESTS=1 to run the slow tests")
  source(system.file("scripts", "ate_family.R", package = "ucbinary"), local = environment())
  Fam <- if (Sys.getenv("UC_SLOW_FROM_CACHE") == "1") {
    readRDS(system.file("extdata", "uc_ate_family.rds", package = "ucbinary"))
  } else {
    uc_family_all(cache = tempfile(fileext = ".rds"))
  }
  G <- Fam$grid
  expect_uc(nrow(G) == 18L && all(G$inner_ok) && all(G$excluded),
            "for every w on the grid the stated pieces are attained and everything else is excluded")
  expect_uc(identical(G$n_pieces, ifelse(G$w < 1 / 60 - 1e-12, 2L, 1L)), "two pieces below w = 1/60, one from 1/60 on")
  formula <- vapply(G$w_exact, function(w) {
    paste(vapply(uc_family_pieces(gmp::as.bigq(w)), function(x) paste(as.character(x), collapse = " .. "), ""),
          collapse = " ; ")
  }, "")
  expect_uc(identical(unname(formula), G$pieces_exact), "the certified pieces are the formulas of ate_family.R")
  expect_uc(all(Fam$exclusions$status == "gap" & Fam$exclusions$evidence == "rational_refutation"),
            "every exclusion is a rational refutation")
  expect_uc(isTRUE(Fam$threshold$curve$ok) && isTRUE(Fam$threshold$curve$example$pouring_reproduces_p),
            "at w = 1/60 the third explanation fills [-11/15, 0]")
  expect_uc(Fam$threshold$below$status == "gap", "at w = 199/12000 the gap is still excluded")
  W <- Fam$example$witnesses
  expect_uc(all(W$matches & W$min_slack == "0" & W$pouring_found & W$pouring_reproduces_p),
            "w = 1/100: the four ends are attained by witnesses with pourings")
  expect_uc(all(Fam$example$exclusions$status == "gap"), "w = 1/100: exclusions with margins down to 1e-8")
  expect_uc(isTRUE(Fam$example$bounds$disconnected), "w = 1/100: uc_ate_bounds() reports a disconnected set")
})
