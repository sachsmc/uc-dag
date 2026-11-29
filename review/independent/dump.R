if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
gap_ids <- c(159,189,218,247,266,275,300,359,441,467,511,515,516,528,635,664,705,714,741,795,855,916,961,976)
L <- list(anti_40_50 = c(0,0,0.40,0.05,0.05,0.50,0,0),
          p_diag = c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314),
          p4545 = c(0,0,0.45,0.05,0.05,0.45,0,0),
          pK159 = c(1/50,0,0,1/40,0,3/5,71/200,0),
          p_ok = c(0.02, 0, 0.04, 0.025, 0.04, 0.60, 0.275, 0))
for (k in gap_ids) L[[paste0("g", k)]] <- draws[[k]]
L$g335 <- draws[[335]]; L$g483 <- draws[[483]]
# Also: every Evans-passing draw among the 1000 (to recheck the screening)
ev_pass <- which(sapply(draws, function(p) uc_evans_bounds(p)$ok))
for (k in setdiff(ev_pass, c(gap_ids, 335, 483))) L[[paste0("g", k)]] <- draws[[k]]
td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
for (i in c(3, 6, 11, 12)) L[[paste0("ate_draw", i)]] <- td[[i]]$p
m <- do.call(rbind, L)
# R order: p000,p100,p010,p110,p001,p101,p011,p111 (index 1 + x + 2y + 4z)
write.csv(data.frame(name = rownames(m), m, row.names = NULL), "reference/dists.csv", row.names = FALSE)
cat("Evans-passing draws among 1000:", length(ev_pass), "\n")
cat("true ATEs of draws 3,6,11,12:", sapply(td[c(3,6,11,12)], `[[`, "ate"), "\n")
