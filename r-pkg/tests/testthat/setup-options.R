# Several tests pass double laws to exact mode on purpose. Silence the one-time warning
# about such input while the suite runs; test-rational-contracts.R tests the warning.
# Setup files run before the tests, but pkgload::load_all() does not source them.
uc_old_options <- options(ucbinary.warn_exact_double = FALSE)
