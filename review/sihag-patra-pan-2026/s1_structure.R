source("common.R")
cat("=== 1. SPP (C15) inequalities vs ucbinary cut table ===\n")
cuts <- uc_build_cuts()
facet_keys <- sapply(seq_len(nrow(cuts$P)), function(r) key(cuts$P[r, ], cuts$M[r, ]))

# Build all 256 SPP inequalities from Table II alone (independent of ucbinary's enumeration)
subsets <- as.matrix(expand.grid(0:1, 0:1, 0:1, 0:1))
spp <- list()
for (a in 1:16) for (b in 1:16) {
  Ep <- (1:4)[subsets[a, ] == 1]; Em <- (5:8)[subsets[b, ] == 1]
  P <- numeric(8); P[spp_k$idx[c(Ep, Em)]] <- 1
  M <- numeric(16)
  for (k in Ep) for (kk in Em) {
    i <- intersect(I_k[[k]], I_k[[kk]]); j <- intersect(J_k[[k]], J_k[[kk]])
    stopifnot(length(i) == 1, length(j) == 1)
    M[spp_type[i] + 4 * (spp_type[j] - 1)] <- 1
  }
  spp[[length(spp) + 1]] <- list(Ep = Ep, Em = Em, P = P, M = M, key = key(P, M))
}
spp_keys <- sapply(spp, `[[`, "key")
trivial <- sapply(spp, function(s) length(s$Ep) == 0 || length(s$Em) == 0 ||
                    (length(s$Ep) == 4 && length(s$Em) == 4))
cat("SPP inequalities:", length(spp), " trivial:", sum(trivial), " nontrivial:", sum(!trivial), "\n")
cat("all 204 ucbinary facets appear among SPP nontrivial inequalities:",
    all(facet_keys %in% spp_keys[!trivial]), "\n")
is_facet <- spp_keys %in% facet_keys
cat("nontrivial SPP inequalities that are NOT facets (redundant):", sum(!trivial & !is_facet), "\n")

# Check every SPP cut has each pair (pk, pk') sharing exactly one cell and all 16 cells distinct
cellmat <- matrix(0, 4, 4)
for (k in 1:4) for (kk in 5:8) {
  i <- intersect(I_k[[k]], I_k[[kk]]); j <- intersect(J_k[[k]], J_k[[kk]])
  cellmat[k, kk - 4] <- spp_type[i] + 4 * (spp_type[j] - 1)
}
cat("K_{4,4} edge -> cell map is a bijection onto 16 cells:", length(unique(as.vector(cellmat))) == 16, "\n")

cat("\n=== 2. Symmetry group ===\n")
pairs <- sapply(G64, function(g) paste(c(g$pp, g$pm), collapse = ","))
cat("distinct elements:", length(unique(pairs)), "\n")
compose <- function(g, h) list(pp = g$pp[h$pp], pm = g$pm[h$pm])   # g after h
closed <- all(sapply(G64, function(g) all(sapply(G64, function(h) {
  c <- compose(g, h); paste(c(c$pp, c$pm), collapse = ",") %in% pairs }))))
cat("closed under composition:", closed, "\n")
inv_all <- all(sapply(G64, function(g) all(sapply(spp, function(s) {
  im <- apply_cut(s$P, s$M, g); key(im$P, im$M) %in% spp_keys }))))
inv_fac <- all(sapply(G64, function(g) all(sapply(seq_len(nrow(cuts$P)), function(r) {
  im <- apply_cut(cuts$P[r, ], cuts$M[r, ], g); key(im$P, im$M) %in% facet_keys }))))
cat("256-set invariant:", inv_all, "  204-facet set invariant:", inv_fac, "\n")
# membership-level sanity: group maps UC distributions to UC distributions (witness transported)
set.seed(3); ok <- TRUE
for (t in 1:20) {
  al <- prop.table(rgamma(4, .5)); be <- prop.table(rgamma(4, .5)); q0 <- runif(16)
  p <- uc_forward(al, be, q0)
  for (g in G64[c(2, 5, 9, 17, 33, 64)]) {
    Mv <- as.numeric(outer(al, be)); M2 <- numeric(16); M2[g$pm] <- Mv
    M2 <- matrix(M2, 4); a2 <- rowSums(M2); b2 <- colSums(M2)
    v <- uc_verify_witness(apply_p(p, g), a2, b2)
    ok <- ok && v$cut_violation < 1e-9 && v$lp_l_inf_error < 1e-9
  }
}
cat("group images of 20 random UC distributions verified with transported witnesses:", ok, "\n")

cat("\n=== 3. Orbits ===\n")
orbits_of <- function(idx) {
  lab <- integer(length(idx)); keys <- spp_keys[idx]
  for (u in seq_along(idx)) {
    if (lab[u]) next
    s <- spp[[idx[u]]]
    ims <- unique(sapply(G64, function(g) { im <- apply_cut(s$P, s$M, g); key(im$P, im$M) }))
    lab[match(ims, keys)] <- max(lab) + 1
  }
  lab
}
nt <- which(!trivial)
o224 <- orbits_of(nt)
cat("orbits of the 224 nontrivial inequalities under the order-64 group:", max(o224), "\n")
sizes <- table(o224)
fac_by_orbit <- tapply(is_facet[nt], o224, function(v) c(sum(v), length(v)))
orb_tab <- data.frame(orbit = as.integer(names(sizes)), size = as.integer(sizes),
                      facets = sapply(fac_by_orbit, `[`, 1))
orb_tab$rep <- sapply(orb_tab$orbit, function(o) {
  s <- spp[[nt[which(o224 == o)[1]]]]
  sprintf("E+={%s} E-={%s}", paste0("p", s$Ep, collapse = ","), paste0("p", s$Em, collapse = ","))
})
print(orb_tab, row.names = FALSE)
cat("orbits that are entirely facets:", sum(orb_tab$facets == orb_tab$size),
    "; entirely redundant:", sum(orb_tab$facets == 0),
    "; mixed:", sum(orb_tab$facets > 0 & orb_tab$facets < orb_tab$size), "\n")

# SPP's 15 printed representatives (C30a-o): E+, E- as printed
reps <- list(a = list(1, 5), b = list(c(1,2), 5), c = list(c(2,3), 5), d = list(c(1,2,3), 5),
             e = list(c(2,3), c(5,6)), f = list(c(1,2), c(5,6)), g = list(c(1,3), c(5,6)),
             h = list(c(2,3), c(6,7)), i = list(c(1,2,3), c(5,6)), j = list(c(1,2,3), c(6,7)),
             k = list(c(1,2,3,4), 5), l = list(c(1,2,3), c(5,6,7)), m = list(c(1,2,3,4), c(5,6)),
             n = list(c(1,2,3,4), c(6,7)), o = list(c(1,2,3,4), c(5,6,7)))
# printed LHS cell lists (alpha_i beta_j), transcribed from the paper
lhs <- list(a = "11", b = "11 13", c = "13 31", d = "11 13 31", e = "13 14 31 32",
            f = "11 12 13 14", g = "11 12 31 32", h = "14 23 32 41", i = "11 12 13 14 31 32",
            j = "12 21 14 23 32 41", k = "11 13 31 33", l = "11 12 21 13 14 23 31 32 41",
            m = "11 12 13 14 31 32 33 34", n = "12 21 14 23 32 41 43 34",
            o = "11 12 21 13 14 23 31 32 41 33 34 43")
rep_orbit <- c()
for (nm in names(reps)) {
  Ep <- reps[[nm]][[1]]; Em <- reps[[nm]][[2]]
  u <- which(sapply(spp, function(s) identical(as.numeric(s$Ep), as.numeric(Ep)) &&
                      identical(as.numeric(s$Em), as.numeric(Em))))
  printed <- sort(strsplit(lhs[[nm]], " ")[[1]])
  derived <- c()
  for (k in Ep) for (kk in Em) derived <- c(derived, paste0(intersect(I_k[[k]], I_k[[kk]]),
                                                            intersect(J_k[[k]], J_k[[kk]])))
  rep_orbit[nm] <- o224[match(u, nt)]
  cat(sprintf("C30%s: LHS matches Table II: %s | orbit %d | facet: %s\n", nm,
              identical(printed, sort(derived)), rep_orbit[nm], is_facet[u]))
}
cat("distinct orbits hit by the 15 printed representatives:", length(unique(rep_orbit)),
    " (of", max(o224), ")\n")

cat("\n=== 4. Relation to ucbinary's 24 orbits (order-16 group) ===\n")
fo <- o224[match(match(facet_keys, spp_keys), nt)]
tab <- table(ucbinary_orbit = cuts$orbit, order64_orbit = fo)
merge_map <- apply(tab, 1, function(r) which(r > 0))
for (o in sort(unique(fo))) cat(sprintf("order-64 orbit %2d (%3d facets) <- ucbinary orbits {%s}\n",
  o, sum(fo == o), paste(sort(unique(cuts$orbit[fo == o])), collapse = ",")))
cat("D0 (st coefficient) constant within each order-64 orbit:",
    all(tapply(cuts$D0, fo, function(v) length(unique(v)) == 1)), "\n")
dec <- tapply(cuts$D0 == 0, fo, function(v) c(all = all(v), any = any(v)))
cat("order-64 orbits mixing decoupled (D0=0) and coupled cuts:",
    sum(sapply(dec, function(v) v["any"] && !v["all"])), "\n")
saveRDS(list(spp = spp, trivial = trivial, is_facet = is_facet, o224 = o224, nt = nt),
        "outputs/structure.rds")
