# Summary of width-study.rds: every number quoted in the talk's width slides.
#   Rscript width-summary.R
if (!exists("here")) here <- dirname(normalizePath(sub("^--file=", "", grep("^--file=", commandArgs(), value = TRUE))))
s <- readRDS(file.path(here, "width-study.rds"))
d <- subset(s$laws, member == "member")
d$uc <- d$uc_hi_out - d$uc_lo_out
d$evans <- d$evans_hi - d$evans_lo
d$iv <- d$iv_hi - d$iv_lo
signed <- function(lo, hi) lo > 0 | hi < 0
width_table <- do.call(rbind, lapply(split(d, factor(d$scenario, c("any", "weak", "strong", "iv"))), function(x) data.frame(
  drawn = sum(s$laws$scenario == x$scenario[1]), members = nrow(x), unfinished = sum(!x$complete),
  min = min(x$uc), q10 = quantile(x$uc, .1), median = median(x$uc), q90 = quantile(x$uc, .9),
  below_0.9 = mean(x$uc < .9), below_0.75 = mean(x$uc < .75), below_0.5 = mean(x$uc < .5),
  sign = mean(signed(x$uc_lo_out, x$uc_hi_out)),
  evans_median = median(x$evans), evans_sign = mean(signed(x$evans_lo, x$evans_hi)),
  iv_fits = mean(!is.na(x$iv)), iv_median = median(x$iv, na.rm = TRUE),
  iv_sign = mean(signed(x$iv_lo, x$iv_hi), na.rm = TRUE), row.names = NULL)))
if (sys.nframe() == 0L || exists("started")) {
  options(width = 200)
  print(table(s$laws$scenario, s$laws$member))
  print(round(width_table, 3))
  x <- d[!is.na(d$ate), ]
  cat("true effect outside the UC outer bounds:", sum(x$ate < x$uc_lo_out - 1e-9 | x$ate > x$uc_hi_out + 1e-9), "of", nrow(x), "\n")
  cat("Manski width:", range(d$manski_hi - d$manski_lo), "\n")
  y <- subset(d, scenario != "iv" & !is.na(iv) & !is.na(ate))
  cat("weak/strong laws that fit an IV model:", nrow(y), "; IV interval misses the true effect in", sum(y$ate < y$iv_lo - 1e-9 | y$ate > y$iv_hi + 1e-9), "\n")
  print(with(s$gaps, table(scenario, status, disconnected)))
  print(subset(s$gaps, disconnected | numerical > 0))
  str(s$vitamin)
  str(s$provenance[1:3])
}
