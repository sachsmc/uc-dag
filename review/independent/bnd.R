if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
B <- read.csv("reference/boundary_members.csv")
B <- B[B$status == "member", ]
r25 <- r200 <- logical(nrow(B))
for (k in seq_len(nrow(B))) {
  p <- as.numeric(B[k, 4:11]); p <- p / sum(p)
  r25[k] <- uc_membership_check(p, mode = "full")$in_uc
  r200[k] <- if (r25[k]) TRUE else uc_membership_check(p, mode = "full", n_restarts = 200L, seed = 7L)$in_uc
}
cat("certified-UC points within ~6e-5 (in lambda) of the UC boundary:", nrow(B), "\n")
cat("R full mode (default 25 restarts) accepts:", sum(r25), " | with 200 restarts:", sum(r200), "\n")
cat("rejected even at 200 restarts:", paste(B$name[!r200], collapse = ", "), "\n")
