#!/usr/bin/env Rscript
# Check a built pkgdown site for broken internal links.
#
#   Rscript tools/check_site_links.R            # checks docs/ in the current directory
#   Rscript tools/check_site_links.R docs       # or an explicit site root
#
# An "internal" link is a relative or root-relative reference to the site
# itself. Absolute URLs (http/https/mailto/tel/data/javascript), bare
# fragments (#...) and protocol-relative URLs (//host) are ignored. Exits with
# status 1 and prints each broken link when any target is missing.
#
# No package dependencies: base R only, so it runs before the package is built.

root <- if (length(commandArgs(trailingOnly = TRUE))) {
  commandArgs(trailingOnly = TRUE)[1]
} else {
  "docs"
}
if (!dir.exists(root)) {
  stop(sprintf("site root '%s' does not exist", root), call. = FALSE)
}
root <- normalizePath(root, mustWork = TRUE)

attr_pattern <- "(?:href|src)\\s*=\\s*[\"']([^\"']+)[\"']"
skip_prefixes <- c("http://", "https://", "mailto:", "tel:", "data:",
                   "javascript:", "//")

target_exists <- function(path) {
  if (file.exists(path)) {
    if (dir.exists(path)) {
      return(file.exists(file.path(path, "index.html")))
    }
    return(TRUE)
  }
  # extensionless site links resolve to <name>.html
  if (!nzchar(tools::file_ext(path)) && file.exists(paste0(path, ".html"))) {
    return(TRUE)
  }
  FALSE
}

html_files <- list.files(root, pattern = "\\.html$", recursive = TRUE,
                         full.names = TRUE)
n_links <- 0L
broken <- character(0)

for (file in html_files) {
  text <- paste(readLines(file, warn = FALSE), collapse = "\n")
  hits <- regmatches(text, gregexpr(attr_pattern, text, perl = TRUE))[[1L]]
  if (!length(hits)) next
  urls <- sub(attr_pattern, "\\1", hits, perl = TRUE)
  for (url in urls) {
    url <- trimws(url)
    if (!nzchar(url) || startsWith(url, "#")) next
    if (any(startsWith(url, skip_prefixes))) next
    clean <- sub("[#?].*$", "", url)
    if (!nzchar(clean)) next
    n_links <- n_links + 1L
    candidate <- if (startsWith(clean, "/")) {
      file.path(root, sub("^/+", "", clean))
    } else {
      file.path(dirname(file), clean)
    }
    candidate <- normalizePath(candidate, mustWork = FALSE)
    if (!target_exists(candidate)) {
      rel <- sub(paste0("^", root, "/?"), "", file)
      broken <- c(broken, sprintf("  %s: %s", rel, url))
    }
  }
}

cat(sprintf("scanned %d html files, %d internal links\n",
            length(html_files), n_links))
if (length(broken)) {
  cat(sprintf("BROKEN (%d):\n", length(broken)), paste(broken, collapse = "\n"),
      "\n", sep = "")
  quit(status = 1L)
}
cat("no broken internal links\n")
