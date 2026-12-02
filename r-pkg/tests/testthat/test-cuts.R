test_that("cut enumeration and orbit structure", {
  cuts <- uc_build_cuts()
  expect_uc(nrow(cuts$P) == 204L, "Expected 204 canonical mixed cut facets")
  expect_uc(length(unique(cuts$orbit)) == 24L, "Expected 24 Z2^3 x Z2 symmetry orbits")
  expect_uc(length(cuts$rows_decoupled_104) == 104L, "Expected 104 decoupled cuts")
  expect_uc(length(cuts$rows_relaxation_126) == 126L, "Expected 126 relaxation cuts")
  expect_uc(sum(cuts$orbit == 1L) == 8L, "Orbit 1 (Evans 4.2) has 8 cuts")
  expect_uc(all(cuts$D0[cuts$orbit == 24L] == 4), "Orbit 24 cuts have D0 = +4")
})

test_that("T7: Lean's orbit24_incomplete_for_UC pairs are R's Orbit-1 and Orbit-24 rows", {
  cuts <- uc_build_cuts()
  yz <- expand.grid(y = 0:1, z = 0:1)
  pair_key <- function(U0, U1) {
    f <- function(U) paste(sort(apply(U, 1, paste, collapse = "")), collapse = ",")
    paste(f(U0), f(U1), sep = "|")
  }
  row_key <- function(k) {
    P <- cuts$P[k, ]
    U0 <- yz[P[uc_idx(0L, yz$y, yz$z)] == 1, , drop = FALSE]
    U1 <- yz[P[uc_idx(1L, yz$y, yz$z)] == 1, , drop = FALSE]
    pair_key(U0, U1)
  }
  lean_pairs <- c(
    lapply(seq_len(4), function(k) list(yz[-k, ], yz)),             # xi = 0: (univ.erase (y, z), univ)
    lapply(seq_len(4), function(k) list(yz, yz[-k, ])),             # xi = 1: (univ, univ.erase (y, z))
    list(list(yz[yz$y == yz$z, ], yz[yz$y == yz$z, ]),              # diagonal Orbit-24 cut
         list(yz[yz$y != yz$z, ], yz[yz$y != yz$z, ])))             # anti-diagonal Orbit-24 cut
  lean_keys <- vapply(lean_pairs, function(u) pair_key(u[[1]], u[[2]]), character(1))
  r_keys <- vapply(which(cuts$orbit %in% c(1L, 24L)), row_key, character(1))
  expect_uc(setequal(lean_keys, r_keys) && length(r_keys) == 10L,
            "Lean Orbit-1/24 pairs must equal R's Orbit-1 and Orbit-24 rows")
})

test_that("order-64 relabeling group: order, closure, containment, facet invariance, and 12 classes", {
  G16 <- uc_symmetries()
  G64 <- uc_symmetries_full()

  expect_equal(length(G16), 16L)
  expect_equal(length(G64), 64L)

  elem_key <- function(g) paste(c(g$pp, g$pm), collapse = ",")
  keys16 <- vapply(G16, elem_key, character(1))
  keys64 <- vapply(G64, elem_key, character(1))
  labels64 <- vapply(G64, `[[`, character(1), "label")

  expect_equal(length(unique(keys64)), 64L)
  expect_equal(length(unique(labels64)), 64L)
  expect_true(all(grepl("^fx=[01],fy0=[01],fy1=[01],fz0=[01],fz1=[01],sw=[01]$", labels64)))
  expect_true(all(vapply(G64, function(g) identical(sort(g$pp), 1:8) && identical(sort(g$pm), 1:16), logical(1))))

  # Contains the 16-element global subgroup
  expect_true(all(keys16 %in% keys64))

  # Closed under composition
  closed <- all(vapply(G64, function(g) {
    all(vapply(G64, function(h) {
      paste(c(g$pp[h$pp], g$pm[h$pm]), collapse = ",") %in% keys64
    }, logical(1)))
  }, logical(1)))
  expect_true(closed)

  # 204-facet set invariance and 12 classes
  cuts <- uc_build_cuts()
  cut_key <- function(Prow, Mrow) paste(c(Prow, Mrow), collapse = ",")
  facet_keys <- vapply(seq_len(nrow(cuts$P)), function(r) cut_key(cuts$P[r, ], cuts$M[r, ]), character(1))
  inv_204 <- all(vapply(G64, function(g) {
    inv_p <- order(g$pp); inv_m <- order(g$pm)
    all(vapply(seq_len(nrow(cuts$P)), function(r) {
      cut_key(cuts$P[r, inv_p], cuts$M[r, inv_m]) %in% facet_keys
    }, logical(1)))
  }, logical(1)))
  expect_true(inv_204)

  # 12 classes with expected multiset of sizes, coarsening the 24 orbits
  expect_equal(sort(unique(cuts$class12)), 1:12)
  expected_sizes <- sort(c(16L, 32L, 16L, 32L, 8L, 8L, 16L, 32L, 4L, 16L, 16L, 8L))
  expect_equal(sort(as.integer(table(cuts$class12))), expected_sizes)
  expect_true(all(tapply(cuts$class12, cuts$orbit, function(v) length(unique(v)) == 1L)))

  # Orbit 1 and Orbit 7 are each individually closed under G64
  expect_equal(length(unique(cuts$class12[cuts$rows_evans])), 1L)
  expect_equal(sum(cuts$class12 == cuts$class12[cuts$rows_evans[1L]]), length(cuts$rows_evans))
  expect_equal(length(unique(cuts$class12[cuts$rows_orbit7])), 1L)
  expect_equal(sum(cuts$class12 == cuts$class12[cuts$rows_orbit7[1L]]), length(cuts$rows_orbit7))

  # Witness transport under arm-specific flips
  d <- uc_sample_true(1L, alpha_shape = 0.5, seed = 17L)
  Mv <- as.numeric(outer(d$alpha, d$beta))
  for (g in G64[c(3L, 9L, 19L, 45L, 64L)]) {
    p_im <- d$p[order(g$pp)]
    M_im <- matrix(Mv[order(g$pm)], 4L, 4L)
    v <- uc_verify_witness(p_im, rowSums(M_im), colSums(M_im))
    expect_lt(v$cut_violation, 1e-9)
    expect_lt(v$lp_l_inf_error, 1e-9)
  }
})
