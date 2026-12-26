# Changelog

## ucbinary 0.2.0

### Confidence sets for the average treatment effect

- [`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md)
  turns the eight counts of a simple random sample into a confidence set
  for the average treatment effect. The set can have gaps. It is empty
  if the data reject the model. The model can be the unrelated
  confounding graph, the instrumental variable model, or no assumptions.
- [`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md)
  turns the counts into a confidence region for the distribution of (X,
  Y, Z). There are four types. The default, `"lr"`, uses a cut-off from
  a numerical search, which is not a proof. The coverage of
  `"lr_finite"` and `"box"` is proved. `"lr_chisq"` is the usual
  chi-square cut-off, which can be too small when most cells are rare.
- `uc_ate_confint(exact = TRUE)` also tries to prove, in rational
  arithmetic, that no distribution in the region has an effect outside
  the reported set.
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md)
  checks these proofs.
- New article,
  [`vignette("confidence-bounds")`](https://sachsmc.github.io/uc-dag/r/articles/confidence-bounds.md):
  the method, examples, coverage in simulated samples, and limits.

### Other changes

- The package needs `highs` (\>= 1.15.1).
- [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md)
  is stricter. It rejects a proof if a number in it has the wrong type,
  extra attributes or missing values. Proofs written by the package are
  not affected.
- The README and the other articles point to the confidence sets where
  they said that sampling error was not covered.

Apart from this stricter check, the results of the functions from
version 0.1.0 have not changed.

## ucbinary 0.1.0

- First version: membership checks for the unrelated confounding model,
  bounds and certified gaps for the average treatment effect, and proofs
  in rational arithmetic.
