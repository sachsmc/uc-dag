suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
# Every LP answer is compared with a cold solve of the same LP (second solver object state is lost, so runs are slower).
ns <- asNamespace("ucbinary"); src <- deparse(.uc_region_lp, width.cutoff = 500)
i <- grep("^ *highs::hi_solver_status\\(h\\)$", src); stopifnot(length(i) == 1)
src[i] <- "{ st <- highs::hi_solver_status(h); ob <- highs::hi_solver_info(h)$objective_function_value; bs <- highs::hi_solver_get_basis(h); highs::hi_solver_clear_solver(h); highs::hi_solver_run(h); s2 <- highs::hi_solver_status(h); o2 <- highs::hi_solver_info(h)$objective_function_value; LOG[[length(LOG) + 1L]] <<- c(st, s2, ob - o2); st }"
e <- new.env(parent = ns); f <- eval(parse(text = src), e); environment(f) <- e; assign(".uc_region_lp", f, e)
B <- .uc_region_bracket; environment(B) <- e
set.seed(5); A <- as.matrix(read.csv("../assessment/rand1000.csv", header = FALSE))
job <- function(k) { LOG <<- list(); assign("LOG", list(), e); r <- suppressMessages(uc_confidence_region)(A[k, ]* if (k %% 3 == 0) 1 else if (k %% 3 == 1) 1000 else 1); for (s in c("lower", "upper")) B(r, s, max_nodes = 300); for (d in c(-.5, 0, .3)) B(r, "upper", ate_range = d + c(0, .05), max_nodes = 200); do.call(rbind, e$LOG) }
L <- do.call(rbind, parallel::mclapply(1:56, job, mc.cores = 12, mc.preschedule = FALSE))
cat("LPs", nrow(L), "\n"); print(table(kept_basis = L[, 1], cold = L[, 2])); k <- L[, 1] == 7 & L[, 2] == 7; print(summary(abs(L[k, 3]))); 
