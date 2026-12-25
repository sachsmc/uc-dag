library(highs)
# Does a solver object keep its basis after changes in place? Random LP of about our size: 56 columns, 90 rows.
set.seed(1); nc <- 56L; nr <- 90L
A <- matrix(rnorm(nc*nr) * (runif(nc*nr) < .15), nr); b <- as.vector(A %*% runif(nc)) + runif(nr, 0, .3)
m <- hi_new_model(); hi_model_set_ncol(m, nc); hi_model_set_nrow(m, 0L)
hi_model_set_objective(m, rnorm(nc)); hi_model_set_lower(m, rep(0, nc)); hi_model_set_upper(m, rep(1, nc))
s <- hi_new_solver(m)
for (o in list(list("output_flag", FALSE), list("threads", 1L), list("presolve", "off"), list("solver", "simplex"), list("primal_feasibility_tolerance", 1e-9), list("dual_feasibility_tolerance", 1e-9)))
  print(hi_solver_set_option(s, o[[1]], o[[2]]))
add <- function(i) { k <- which(A[i, ] != 0); hi_solver_add_rows(s, -hi_solver_infinity(), b[i], 0L, k - 1L, A[i, k]) }
for (i in 1:nr) add(i)
it <- function() hi_solver_info(s)$simplex_iteration_count
run <- function(l) { hi_solver_run(s); cat(sprintf("%-34s status %d iterations %d obj %.10f basis valid %s\n", l, hi_solver_status(s), it(), hi_solver_info(s)$objective_function_value, hi_solver_get_basis(s)$valid)) }
run("cold"); run("again")
hi_solver_change_variable_bounds(s, 3L, 0.2, 0.6); run("bounds changed")
hi_solver_set_coeff(s, 5L, which(A[6,] != 0)[1] - 1L, 2.5); run("coefficient changed")
hi_solver_add_rows(s, -Inf, 0.4 * sum(hi_solver_get_solution(s)$col_value[1:9]), 0L, 0:8, rep(1, 9)); run("row added")
hi_solver_change_constraint_bounds(s, 2L, -Inf, b[3] - .05); run("row bound changed")
hi_solver_clear_solver(s); run("cleared (cold)")
print(names(hi_solver_info(s)))
sol <- NULL
t <- function(l, e, n = 2000) { e <- substitute(e); f <- eval(call("function", NULL, e), parent.frame()); z <- system.time(for (i in 1:n) f())[[3]]; cat(sprintf("%-28s %6.1f us\n", l, 1e6 * z / n)) }
t("run (nothing to do)", hi_solver_run(s)); t("status", hi_solver_status(s)); t("info", hi_solver_info(s)); t("get_solution", hi_solver_get_solution(s))
t("set_coeff (one entry)", hi_solver_set_coeff(s, 5L, 3L, 2.5)); t("change_variable_bounds", hi_solver_change_variable_bounds(s, 0:3, rep(0,4), rep(1,4)))
t("change bound + run", {hi_solver_change_variable_bounds(s, 3L, runif(1)*.5, .5 + runif(1)*.5); hi_solver_run(s)})
t("same, cold", {hi_solver_change_variable_bounds(s, 3L, runif(1)*.5, .5 + runif(1)*.5); hi_solver_clear_solver(s); hi_solver_run(s)})
