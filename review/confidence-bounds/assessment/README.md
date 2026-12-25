# Scripts behind ASSESSMENT.md

Python 3 with NumPy, SciPy and `highspy`. Run from this directory, for example `OMP_NUM_THREADS=1 python3 check.py`. Most scripts use 14 processes.

| Script | What it does |
|---|---|
| `fastci.py`, `fastci2.py` | The new solver (one search; two searches). Shares no code with `ucbinary`. |
| `check.py` | Replicates Song et al., Table 3; compares UC intervals with the R prototype |
| `tail.py`, `worst.py`, `worstfine.py` | Guo-Richardson bound in exact arithmetic; exact tail probabilities; worst case over p |
| `exp1.py` | Rate at which the interval approaches the identified set |
| `exp2.py` | Coverage; cut-offs by number of cells; design effects |
| `exp3.py`, `exp3-summary.py` | Speed on 1,800 random runs |
| `exp4.py` | Power to see a gap; model check |
| `levels.py` | Three and four levels |
| `mkrand.py`, `r_speed.R`, `xcheck.py` | R prototype on the same data; cross-check of the two solvers |
