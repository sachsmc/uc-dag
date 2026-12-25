suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
P <- list(pStar=c(.36,.01,.09,.04,.04,.09,.01,.36), two=c(.01,.01,.44,.04,.04,.44,.01,.01), uni=c(.25,.25,.25,0,0,0,0,.25))
R <- list(list("pStar",200,-0.3185,0.8910),list("pStar",1000,-0.2501,0.8445),list("pStar",10000,-0.2153,0.8147),list("two",200,-0.9477,0.0925),list("two",1000,-0.8980,0.0473),list("uni",200,-0.4159,0.4159),list("uni",1000,-0.2797,0.2797),list("vitA",NA,-0.5967,0.4246))
for (z in R) { x <- if (z[[1]]=="vitA") c(74,0,11514,0,34,12,2385,9663) else round(P[[z[[1]]]]*z[[2]])
 r <- uc_confidence_region(x, .95, "lr_chisq")
 for (s in c("lower","upper")) { ref <- z[[if (s=="lower") 3 else 4]]; t <- system.time(b <- .uc_region_bracket(r, s, gap_tol=1e-3))[[3]]
  cat(sprintf("%-6s n=%6d %-5s outer %8.5f inner %8.5f ref %7.4f diff %8.5f %s nodes %4d lps %5d tan %4d fail %d %.2fs %s\n", z[[1]], sum(x), s, b$outer, b$inner, ref, b$outer-ref, if (abs(b$outer-ref)<=.002) "ok " else "BAD", b$nodes, b$lps, b$tangents, b$lp_failures, t, b$complete)) } }
q <- P$two
for (n in c(2300, 2500)) for (s in c("lower","upper")) { r <- uc_confidence_region(round(n*q), .95, "lr_chisq"); t <- system.time(b <- .uc_region_bracket(r, s, ate_range=c(-.6,-.4)))[[3]]; cat(n, s, b$status, b$complete, b$nodes, b$lps, round(t,2), b$inner, "\n") }
for (x in list(c(50,0,0,0,0,0,50,0), 100*P$pStar, c(0,0,45,5,5,45,0,0))) { t <- system.time(b <- .uc_region_bracket(uc_confidence_region(x), "upper"))[[3]]; cat(x, ":", b$status, b$outer, b$inner, b$complete, b$nodes, round(t,2), "\n") }
r <- uc_confidence_region(1e8*P$pStar, .95, "lr_chisq"); bp <- uc_balke_pearl_bounds(P$pStar)
for (s in c("lower","upper")) { a <- uc_ate_bracket(P$pStar, s); for (m in c("uc","iv")) { t <- system.time(b <- .uc_region_bracket(r, s, m, gap_tol=1e-3))[[3]]; cat("1e8", s, m, b$outer, b$inner, "ref", if (m=="uc") c(a$outer,a$inner) else if (s=="lower") bp$ate_lo else bp$ate_hi, b$complete, b$nodes, b$lp_failures, round(t,2), "\n") } }
