if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
cuts <- uc_build_cuts()
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
g300 <- draws[[300]]; g741 <- draws[[741]]
run_rows <- function(p, rows, nr = 25L) {
  .uc_env$cuts_cache$rows_relaxation_126 <- rows   # in-memory only
  on.exit(.uc_env$cuts_cache$rows_relaxation_126 <- which(cuts$orbit %in% cuts$relaxation_126_orbits))
  r <- uc_membership_check(p, mode = "relaxation_126", n_restarts = nr)
  c(in_uc = r$in_uc, margin = r$margin)
}
rows106 <- which(cuts$orbit %in% c(cuts$decoupled_orbits, 24L))
rows126 <- which(cuts$orbit %in% cuts$relaxation_126_orbits)
cat("rows106 subset of rows126:", all(rows106 %in% rows126), "\n")
for (nm in c("g300", "g741")) {
  p <- get(nm)
  cat(nm, " 104:", uc_membership_check(p, mode = "decoupled_104")$in_uc,
      " 106:", run_rows(p, rows106)[1],
      " 126:", run_rows(p, rows126)[1],
      " 204:", uc_membership_check(p, mode = "full")$in_uc, "\n")
}
# Hard-coded Fig 4.5B counts: recompute with the module's own tools
gap_ids <- c(159,189,218,247,266,275,300,359,441,467,511,515,516,528,635,664,705,714,741,795,855,916,961,976)
G <- c(list(anti_40_50 = c(0,0,0.40,0.05,0.05,0.50,0,0),
            p_diag = c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)),
       setNames(draws[gap_ids], paste0("g", gap_ids)))
cnt <- function(f) sum(sapply(G, f))
cat("Fig 4.5B hard-coded: 0, 4, 13, 21, 23, 25, 26\n")
cat("Evans-only caught :", cnt(function(p) !uc_evans_bounds(p)$ok), "\n")
cat("uc_k159_poly caught:", cnt(function(p) !uc_k159_poly_check(p)$ok), "\n")
cat("cross-ratio caught :", cnt(function(p) !uc_antidiag_cross_ratio_check(p)$ok), "\n")
rows_o1_24 <- which(cuts$orbit %in% c(1L, 24L)); rows_o1_7 <- which(cuts$orbit %in% c(1L, 7L))
# note: module modes always apply the k159 (and for relaxations the cross-ratio) certificate first
cat("O1+O24 caught     :", cnt(function(p) !run_rows(p, rows_o1_24)[1]), "\n")
cat("O1+O7 caught      :", cnt(function(p) !run_rows(p, rows_o1_7)[1]), "\n")
cat("104 caught        :", cnt(function(p) !uc_membership_check(p, mode = "decoupled_104")$in_uc), "\n")
cat("106 caught        :", cnt(function(p) !run_rows(p, rows106)[1]), "\n")
cat("126 caught        :", cnt(function(p) !uc_membership_check(p, mode = "relaxation_126")$in_uc), "\n")
cat("204 caught        :", cnt(function(p) !uc_membership_check(p, mode = "full")$in_uc), "\n")
