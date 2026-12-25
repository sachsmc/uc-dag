suppressMessages(pkgload::load_all("/home/micsac/Methods/uc-dag-hermes/r-pkg", quiet = TRUE))
# Vitamin A (Balke & Pearl 1997, Table 1): X = took vitamin A, Y = survived, Z = assigned
n <- c(74, 0, 11514, 0, 34, 12, 2385, 9663)   # 000 100 010 110 001 101 011 111 (x,y,z)
p <- n / sum(n)
cat("N", sum(n), "\n")
print(unlist(uc_balke_pearl_bounds(p)[c("ate_lo", "ate_hi")])); print(unlist(uc_manski_ate_bounds(p)))
print(unlist(uc_evans_ate_bounds(p)[c("ate_lo", "ate_hi")]))
print(system.time(b <- uc_ate_bounds(p, grid_n = 21, max_nodes = 20000, time_limit = 200)))
print(b[c("status", "inner", "outer", "complete", "certified_gaps", "numerical_gaps")])
# equal-allocation version of the same conditional table
pz <- c(rep(sum(n[1:4]), 4), rep(sum(n[5:8]), 4)); p2 <- n / pz / 2
for (nm in c("p", "p2")) { q <- get(nm)
  cat(nm, unlist(uc_balke_pearl_bounds(q)[c("ate_lo","ate_hi")]), "|", uc_ate_bracket(q,"lower",1e-3)$outer, uc_ate_bracket(q,"upper",1e-3)$outer, "\n") }
