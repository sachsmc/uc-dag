# Slow regression tests: the certified solver against the independent reference results in
# review/independent/reference/ (review/independent-review-2.md, tasks T2-T6).
# Run from the repository root:   UC_SLOW_TESTS=1 Rscript tests/test_uc_certified_slow.R
# UC_SLOW_FROM_CACHE=1 checks vignettes/cache/uc_benchmarks.rds instead of recomputing.
if (Sys.getenv("UC_SLOW_TESTS") != "1") {
  cat("Skipping slow tests (set UC_SLOW_TESTS=1 to run them).\n")
  quit(save = "no", status = 0)
}
source("R/uc_binary_exact.R")
source("R/certify_benchmarks.R")
ref <- "review/independent/reference"
assert_true <- function(cond, msg) {
  if (!isTRUE(cond)) stop("Assertion failed: ", msg)
}
t_start <- proc.time()[["elapsed"]]
cache <- "vignettes/cache/uc_benchmarks.rds"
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
assert_true(nrow(m) == nrow(cls) && nrow(cls) == 645L, "all 643 Evans-passing draws + 2 hand-built cases compared")
bad <- m$name[m$status_ref != m$status_r]
assert_true(!length(bad), paste("benchmark classification differs from the reference:", paste(bad, collapse = ", ")))
assert_true(sum(B$gaps$status == "non_member") == 32L, "32 certified gaps (g74 settled by exact escalation)")
assert_true(B$gaps$certificate[B$gaps$name == "g74"] == "bnb_exact", "g74 is certified in exact arithmetic")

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
  assert_true(nrow(mm) == nrow(e), paste(sl[[5]], ": every reference point compared"))
  dd <- mm[mm$expect != mm$status, ]
  diff_ij <- sprintf("(%d,%d)", dd$i, dd$j)
  assert_true(!length(diff_ij), paste(sl[[5]], "classification differs at", paste(diff_ij, collapse = " ")))
}
assert_true(sum(B$slices$fig41b$status == "non_member" & B$slices$fig41b$certificate != "evans") == 2L,
            "Fig 4.1B: exactly 2 Evans-passing points are not UC")
assert_true(sum(B$slices$fig43$status == "non_member" & B$slices$fig43$certificate != "k159") == 24L,
            "Fig 4.3: exactly 24 points between uc_k159_poly and UC")

# T4. Specificity: the certified procedure never rejects a true UC distribution
sp <- B$specificity
assert_true(all(sp$certified_non_member == 0L), "no certified non_member in any specificity set")
assert_true(all(c("S1", "S2", "S3", "S4", "S5") %in% sp$set), "all five specificity sets present")

# T5. ATE brackets (reference: review/independent/reference/ate_brackets.txt)
refb <- list(`UC draw 3` = c(-0.0802, -0.0800, 0.8315, 0.8316), `UC draw 6` = c(-0.7814, -0.7812, 0.1832, 0.1833),
             `UC draw 11` = c(-0.1432, -0.1430, 0.8095, 0.8097), `UC draw 12` = c(-0.2852, -0.2850, 0.6349, 0.6351),
             p_ok = c(-0.8566, -0.8565, 0.0156, 0.0156))
for (nm in names(refb)) {
  b <- B$ate$bounds[[nm]]; r <- refb[[nm]]
  ok <- b$inner[1] >= r[1] - 2e-4 && b$inner[1] <= r[2] + 2e-4 && b$inner[2] >= r[3] - 2e-4 && b$inner[2] <= r[4] + 2e-4 &&
    b$outer[1] <= b$inner[1] && b$outer[2] >= b$inner[2] && b$outer[1] >= r[1] - 4e-4 && b$outer[2] <= r[4] + 4e-4
  assert_true(ok, paste(nm, ": ATE bracket matches the reference"))
}
b45 <- B$ate$bounds$anti_45_45
assert_true(b45$disconnected && max(abs(b45$inner - c(-0.8, 0))) < 1e-6, "p4545: {-0.8, 0} with a certified gap")

# T6. Monotone relaxation verdicts on the gaps
R <- B$relaxations
fails <- R == "fails"
chains <- list(c("Orbit 1 (Evans 4.2)", "Orbits 1 + 7", "9 decoupled orbits (104)", "104 + Orbit 24 (106)",
                 "126-cut relaxation", "All 204 cuts"),
               c("Orbit 1 (Evans 4.2)", "Orbits 1 + 24", "104 + Orbit 24 (106)"))
for (ch in chains) for (k in seq_len(length(ch) - 1L)) {
  assert_true(all(!fails[, ch[k]] | fails[, ch[k + 1L]]), paste("monotone:", ch[k], "->", ch[k + 1L]))
}
assert_true(all(fails[, "All 204 cuts"]), "the full 204-cut model rejects every gap")
passes <- R == "passes"
for (ch in chains) for (k in seq_len(length(ch) - 1L)) {
  assert_true(all(!passes[, ch[k + 1L]] | !fails[, ch[k]]), paste("no superset passes where a subset fails:", ch[k + 1L]))
}
unk <- which(R == "unknown", arr.ind = TRUE)
if (nrow(unk)) cat("Unknown relaxation verdicts (budget exhausted):",
                   paste0(rownames(R)[unk[, 1]], " / ", colnames(R)[unk[, 2]], collapse = "; "), "\n")

# Exact-arithmetic certificates for the headline non-members (B5.1)
if (!from_cache) B$exact <- uc_bench_exact(B$gaps, B$slices)
if (!is.null(B$exact)) {
  assert_true(nrow(B$exact) == 32L + 2L + 27L, "32 gaps + 2 + 27 non-Evans slice non-members certified in exact mode")
  assert_true(all(B$exact$status == "non_member" & B$exact$certificate == "bnb_exact" & B$exact$distance_lb > 0),
              "every headline non-member is certified in exact rational arithmetic")
}

cat(sprintf("ALL SLOW TESTS PASSED in %.0f s (%s)\n", proc.time()[["elapsed"]] - t_start,
            if (from_cache) "from cache" else "recomputed"))
