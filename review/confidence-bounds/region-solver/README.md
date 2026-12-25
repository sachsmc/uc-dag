# Checks of `.uc_region_bracket()`

Scripts and output for card C2. Run them from this directory with `Rscript`. All results are floating point.

| Script | What it does |
|---|---|
| `highs-basis.R` | Checks that a `highs` solver object keeps its basis after changes in place, and times the calls |
| `reference.R` | The reference values and the other acceptance cases of the card (known `p`, gap, no compatible law) |
| `speed.R` | The 56 data sets of `../assessment/rand1000.csv`, one core, target 0.005, compared with `rand1000-R.csv`. Each data set is in `speed.csv` |
| `warm-cold.R` | Solves every LP again from scratch and compares the answers |
| `fuzz.R` | 600 random cases: does the outer bound contain the effects that the known-`p` solvers find for the true law? |
| `unchanged.R` | Results of exported functions on the examples of `test-ate.R`, to compare two commits |
