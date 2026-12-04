# Replay a rational branch-and-bound refutation

Checks the recorded partition from the root and recomputes each leaf
bound in exact arithmetic. Leaves may be outside the simplices, bounded
by rational evaluation of proposed duals, or require an exact LP
re-solve.

## Usage

``` r
uc_check_proof(proof)
```

## Arguments

- proof:

  The `proof` from
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
  with `exact = TRUE` and `return_proof = TRUE`.

## Value

A list with `valid` and `distance_lb`. A finite lower bound is a `bigq`,
in the residual units of
[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md).
