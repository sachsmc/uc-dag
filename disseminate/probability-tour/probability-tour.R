# Build an interactive comparison of three binary observable-law models.
# Run with Rscript probability-tour.R [output.html] [--mesh=N] [--fragment] [--check].
# Source this file for the geometry and reproducible projection bases.

probability_cell <- function(x, y, z) 1L + x + 2L * y + 4L * z

probability_model_vertices <- function() {
  corners <- expand.grid(z0 = 0:3, z1 = 0:3)
  unrestricted <- (diag(8)[1L + corners$z0, ] + diag(8)[5L + corners$z1, ]) / 2

  # At fixed P(Z), the IV joint law is a mixture over the 16 deterministic
  # response functions (X(0), X(1), Y(0), Y(1)), with weights independent of Z.
  responses <- expand.grid(x0 = 0:1, x1 = 0:1, y0 = 0:1, y1 = 0:1)
  left <- with(responses, probability_cell(x0, ifelse(x0 == 0, y0, y1), 0))
  right <- with(responses, probability_cell(x1, ifelse(x1 == 0, y0, y1), 1))
  iv <- unique((diag(8)[left, ] + diag(8)[right, ]) / 2)

  list(iv = iv, unrestricted = unrestricted)
}

probability_diagonal_basis <- function(cells) {
  basis <- matrix(0, 8, 2)
  for (j in 1:2) {
    block <- if (cells[j] <= 4L) 1:4 else 5:8
    basis[block, j] <- -1 / 4
    basis[cells[j], j] <- 3 / 4
  }
  basis / sqrt(3 / 4)
}

probability_tour_bases <- function(start, seed = 1204L, targets = 24L,
                                   step = 0.045) {
  # Contrast space of the two normalization constraints. The grand tour
  # samples target planes here and interpolates along principal-angle
  # geodesics on the Grassmannian, carrying orientation across segments.
  contrast <- kronecker(diag(2), qr.Q(qr(contr.helmert(4))))
  old_kind <- RNGkind()
  old_seed <- get0(".Random.seed", envir = .GlobalEnv, inherits = FALSE)
  on.exit({
    do.call(RNGkind, as.list(old_kind))
    if (is.null(old_seed)) {
      rm(".Random.seed", envir = .GlobalEnv)
    } else {
      assign(".Random.seed", old_seed, envir = .GlobalEnv)
    }
  })
  set.seed(seed, kind = "Mersenne-Twister", normal.kind = "Inversion")

  current <- start
  frames <- list(current)
  for (i in seq_len(targets)) {
    qr_target <- qr(matrix(rnorm(12), 6, 2))
    target <- contrast %*% sweep(qr.Q(qr_target), 2, sign(diag(qr.R(qr_target))), "*")
    principal <- svd(crossprod(current, target))
    angle <- acos(pmax(0, pmin(1, principal$d)))
    left <- current %*% principal$u
    right <- target %*% principal$v
    tangent <- right - sweep(left, 2, cos(angle), "*")
    steps <- max(1L, ceiling(max(angle) / step))
    for (t in seq_len(steps) / steps) {
      coefficient <- rep(t, length(angle))
      moving <- angle > 1e-8
      coefficient[moving] <- sin(t * angle[moving]) / sin(angle[moving])
      plane <- sweep(left, 2, cos(t * angle), "*") +
        sweep(tangent, 2, coefficient, "*")
      frames[[length(frames) + 1L]] <- plane %*% t(principal$u)
    }
    current <- frames[[length(frames)]]
  }
  frames
}

probability_uc_mesh <- function(resolution) {
  if (length(resolution) != 1L || !is.finite(resolution) ||
      resolution < 2L || resolution %% 2L != 0L) {
    stop("Mesh resolution must be an even integer of at least two.")
  }
  # Fix alpha (the four Z response-type masses, in order 00, 01, 10, 11).
  # The remaining observable set is a polytope. Its generators have a
  # deterministic Y type and an X assignment for each of the four Z types.
  types <- rbind(c(0, 0), c(0, 1), c(1, 0), c(1, 1))
  switches <- as.matrix(expand.grid(x01 = 0:1, x10 = 0:1))
  assignments <- as.matrix(expand.grid(x00 = 0:1, x11 = 0:1, ytype = 1:4))
  maps <- levels <- vector("list", nrow(switches))
  for (g in seq_len(nrow(switches))) {
    x <- cbind(assignments[, 1L], switches[g, 1L], switches[g, 2L], assignments[, 2L])
    z <- matrix(0L, nrow(x), 4L)
    for (a in 1:4) z[, a] <- types[cbind(a, 1L + x[, a])]
    y <- matrix(types[cbind(rep(assignments[, 3L], 4L), 1L + c(x))], nrow(x))
    maps[[g]] <- probability_cell(x, y, z)
    levels[[g]] <- z[1L, ]
  }
  levels <- do.call(rbind, levels)

  # Weak integer compositions with four parts, including all boundary strata.
  cuts <- combn(resolution + 3L, 3L)
  counts <- t(rbind(cuts, resolution + 4L) - rbind(0L, cuts) - 1L)
  mesh <- lapply(seq_len(nrow(counts)), function(i) {
    a <- counts[i, ]
    z1 <- drop(levels %*% a)
    half <- resolution / 2
    below <- which(z1 < half)
    above <- which(z1 > half)
    on <- which(z1 == half)
    if (!length(on) && (!length(below) || !length(above))) return(NULL)

    # All on-plane vertices and pair intersections generate the section.
    # Grouping by Z level permits a weighted Minkowski sum of planar hulls
    # after projection. Equality and crossing tests use integers.
    pairs <- lapply(below, function(lo) {
      lapply(above, function(hi) c(lo - 1L, hi - 1L, (half - z1[lo]) / (z1[hi] - z1[lo])))
    })
    list(alpha = a / resolution, on = on - 1L, pairs = do.call(c, pairs))
  })
  list(maps = maps, fibers = Filter(Negate(is.null), mesh), total = nrow(counts))
}

probability_diagonal_region <- function(segments = 512L) {
  # For a = p000 and b = p011 (or any equivalent opposite-outcome pair
  # in one X arm), UC projects to sqrt(a) + sqrt(b) <= 1, a,b <= 1/2.
  # Join intersections of adjacent tangents to the convex upper boundary
  # b = (1 - sqrt(a))^2. The resulting filled polygon is an inner approximation.
  t <- seq(1 - sqrt(1 / 2), sqrt(1 / 2), length.out = segments + 1L)
  lo <- head(t, -1L)
  hi <- tail(t, -1L)
  rbind(c(0, 0), c(0, 1 / 2), c(t[1L]^2, 1 / 2),
        cbind(lo * hi, (1 - lo) * (1 - hi)),
        c(1 / 2, (1 - tail(t, 1L))^2), c(1 / 2, 0))
}

probability_tour_data <- function(resolution = 14L, seed = 1204L) {
  corners <- probability_model_vertices()
  diagonals <- rbind(c(1L, 7L), c(3L, 5L), c(2L, 8L), c(4L, 6L))
  cells <- apply(expand.grid(x = 0:1, y = 0:1, z = 0:1), 1, paste0, collapse = "")
  mesh <- probability_uc_mesh(resolution)
  list(
    iv = corners$iv, unrestricted = corners$unrestricted, diagonals = diagonals,
    bases = probability_tour_bases(probability_diagonal_basis(diagonals[1L, ]), seed),
    uc = mesh, diagonal_region = probability_diagonal_region(), cells = cells,
    resolution = resolution
  )
}

probability_check <- function(data) {
  probabilities <- rbind(data$iv, data$unrestricted)
  stopifnot(nrow(data$iv) == 12L, nrow(data$unrestricted) == 16L,
            all(probabilities >= 0), all(rowSums(probabilities[, 1:4]) == 1 / 2),
            all(rowSums(probabilities[, 5:8]) == 1 / 2))
  for (basis in data$bases) {
    stopifnot(max(abs(crossprod(basis) - diag(2))) < 1e-11,
              max(abs(colSums(basis[1:4, ]))) < 1e-11,
              max(abs(colSums(basis[5:8, ]))) < 1e-11)
  }

  for (i in seq_len(length(data$bases) - 1L)) {
    stopifnot(norm(data$bases[[i + 1L]] - data$bases[[i]], type = "2") <= 0.045 + 1e-10)
  }

  # Independently recover the 2-D diagonal projections from the exact vertices
  # and verify that the analytic polygon is below the curve at its corners.
  for (j in seq_len(nrow(data$diagonals))) {
    cells <- data$diagonals[j, ]
    p <- data$iv[, cells]
    q <- data$unrestricted[, cells]
    stopifnot(nrow(unique(p)) == 3L, all(rowSums(p) <= 1 / 2),
              nrow(unique(q)) == 4L, any(rowSums(q) == 1))
  }
  edge <- data$diagonal_region
  gap <- (1 - sqrt(edge[, 1L]))^2 - edge[, 2L]
  stopifnot(min(gap) > -1e-14, max(gap[4:(nrow(edge) - 2L)]) < 6e-7)

  # Use actual 8-cell vertices to check every mesh section recipe. A vertex at
  # fixed alpha must arise either directly or by a mixture of two laws.
  contains_iv <- FALSE
  for (fiber in data$uc$fibers) {
    alpha <- fiber$alpha
    laws <- lapply(data$uc$maps, function(map) {
      t(apply(map, 1, function(cells) {
        as.numeric(crossprod(alpha, diag(8)[cells, , drop = FALSE]))
      }))
    })
    matching <- laws[1L + fiber$on]
    crossing <- lapply(fiber$pairs, function(pair) {
      left <- laws[[1L + pair[1L]]]
      right <- laws[[1L + pair[2L]]]
      w <- pair[3L]
      (1 - w) * left[rep(seq_len(nrow(left)), each = nrow(right)), ] +
        w * right[rep(seq_len(nrow(right)), nrow(left)), ]
    })
    p <- do.call(rbind, c(matching, crossing))
    stopifnot(all(p >= 0), max(abs(rowSums(p) - 1)) < 1e-12,
              max(abs(rowSums(p[, 5:8]) - 1 / 2)) < 1e-12)
    if (all(alpha == c(1 / 2, 0, 0, 1 / 2))) {
      contains_iv <- all(apply(data$iv, 1, function(vertex) {
        any(rowSums(abs(sweep(p, 2, vertex, "-"))) < 1e-12)
      }))
    }
  }
  stopifnot(contains_iv)
  invisible(TRUE)
}

probability_build <- function(data, template, output, fragment = FALSE) {
  if (!requireNamespace("jsonlite", quietly = TRUE)) stop("Install the jsonlite package.")
  # Browser array indices start at zero. Matrices and probability cells remain
  # in their documented repository order.
  data$diagonals <- data$diagonals - 1L
  data$uc$maps <- lapply(data$uc$maps, function(x) x - 1L)
  lines <- readLines(template, warn = FALSE)
  position <- which(lines == "@PROBABILITY_TOUR_DATA@")
  stopifnot(length(position) == 1L)
  lines[position] <- jsonlite::toJSON(data, digits = 15, null = "null")
  if (!fragment) {
    lines <- c('<!doctype html>', '<html lang="en">', '<meta charset="utf-8">',
               '<meta name="viewport" content="width=device-width, initial-scale=1">',
               '<title>Probability spaces | IV, UC, and full confounding</title>',
               '<style>
                 :root{color-scheme:light dark;--font-size-base:15px}
                 body{margin:0 auto;padding:clamp(16px,4vw,48px);max-width:1080px;
                   font:400 var(--font-size-base)/1.45 system-ui,sans-serif;
                   background:Canvas;color:CanvasText}
                 h1,h2,p{margin:0;font-weight:500} h1{font-size:1.55rem}
                 h2{font-size:1.02rem} .text-small{font-size:.87rem;font-weight:400}
                 .btn,.form-select{font:inherit;padding:.45em .7em;border:1px solid
                   color-mix(in srgb, CanvasText 25%, Canvas);border-radius:.42em}
                 .btn[aria-pressed=true]{background:CanvasText;color:Canvas}
                 .form-label{display:grid;gap:.2em} .form-range{accent-color:light-dark(#255c76,#8dc8e5)}
                 .sr-only{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}
                </style>', '<body>', lines, '</body>', '</html>')
  }
  writeLines(lines, output, useBytes = TRUE)
  invisible(output)
}

if (sys.nframe() == 0L) {
  this_file <- sub("^--file=", "", grep("^--file=", commandArgs(), value = TRUE))
  script_dir <- dirname(normalizePath(this_file))
  args <- commandArgs(trailingOnly = TRUE)
  mesh_arg <- grep("^--mesh=[0-9]+$", args, value = TRUE)
  flags <- setdiff(args[startsWith(args, "--")], mesh_arg)
  paths <- args[!startsWith(args, "--")]
  if (length(paths) > 1L || length(mesh_arg) > 1L ||
      any(!flags %in% c("--fragment", "--check"))) {
    stop("Usage: Rscript probability-tour.R [output.html] [--mesh=N] [--fragment] [--check]")
  }
  output <- if (length(paths)) paths[1L] else file.path(script_dir, "probability-tour.html")
  resolution <- if (length(mesh_arg)) as.integer(sub("^--mesh=", "", mesh_arg)) else 14L
  data <- probability_tour_data(resolution)
  if ("--check" %in% flags) {
    probability_check(data)
    message("Verified exact vertices, projection bases, diagonal boundary and mesh sections.")
  }
  probability_build(data, file.path(script_dir, "probability-tour.template.html"),
                    output, fragment = "--fragment" %in% flags)
  message(sprintf("Wrote %s (%d planes; %d nonempty UC fibers on a %d-step mesh).",
                  output, length(data$bases), length(data$uc$fibers), data$resolution))
}
