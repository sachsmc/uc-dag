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
