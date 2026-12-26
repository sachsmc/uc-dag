#!/bin/sh
# The search against the candidate cut-off 8: about an hour on 15 cores.
for w in own set; do for n in 50 200 1000 5000; do
  if [ $w = own ]; then laws=60000; else laws=15000; fi
  Rscript search-candidate.R $n $w $laws 90 400 8 > candidate-$n-$w.out 2>&1
done; done
