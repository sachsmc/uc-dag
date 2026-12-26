#!/bin/sh
# The full search: about an hour on 15 cores.
for n in 50 200 1000; do Rscript search.R $n own 100000 90 1500 > search-$n-own.out 2>&1; done
for n in 50 200 1000; do Rscript search.R $n set 30000 45 800 > search-$n-set.out 2>&1; done
