# Presentation: The Binary Unrelated Confounding Model

A 20 to 25 minute talk for a general biostatistics audience: 17 main slides and 8 backup slides.

| File | Contents |
|---|---|
| `main.tex`, `main.pdf` | The slides. Build with LuaLaTeX (or XeLaTeX): `latexmk -lualatex main.tex`. pdfLaTeX does not work, because `smartstyle.sty` needs fontspec. |
| `grand-tour.mp4` | The grand tour of the three models, 28 s. The slide links to it, so keep it next to `main.pdf`. |
| `figures.R` | All data figures, and `numbers.tex`, the numbers quoted from the simulation and the confidence sets. |
| `tour-figures.R` | The tour stills, and with `--movie` the movie (needs ffmpeg). It uses the geometry and path of `../probability-tour/probability-tour.R`. |
| `numerics/width-pilot.R`, `.rds` | The pilot simulation behind the slides "How often does this matter?" and "The price of safety". |
| `numerics/width-study.R`, `width-summary.R` | A larger, reproducible version. **Written but not run or tested.** `figures.R` does not read its output yet. |
| `numerics/vitamin-a.R`, `.csv` | The vitamin A example (Balke and Pearl 1997, Table 1). The IV interval reproduces the published one. |

The "Interactive version" link opens `../probability-tour/probability-tour.html`, so present from a copy of the repository.

## Evidence behind the numbers

- **Proved in Lean:** the 256-inequality characterization, the effect set {-0.8, 0}, and the intervals [0.44, 0.64] and [-0.2, 0.8].
- **Exact arithmetic in R:** the two-interval sets, at the circled values.
- **Floating point in R:** the vitamin A bounds, the pilot, and the confidence sets on the backup slide. The sets come from `r-pkg/inst/extdata/uc_confint_examples.rds`.
- **Simulated:** the coverage of the confidence sets (`r-pkg/inst/extdata/uc_confint_simulation.rds`). The default cut-off comes from a numerical search, not from a proof.
