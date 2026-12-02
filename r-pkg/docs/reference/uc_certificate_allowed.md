# Whether a fast certificate is valid for a constraint set

The closed-form checks are consequences of particular cuts or of the
full model. When deciding a relaxation (a subset of the 204 cuts), a
closed-form check may only be used to refute \\(p\\) if the cuts it
relies on are present.

## Usage

``` r
uc_certificate_allowed(cert, mode = c("full", "relaxation"), cut_rows = NULL)
```

## Arguments

- cert:

  One of `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"`.

- mode:

  `"full"` (the UC model) or `"relaxation"`.

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
  in the relaxation; ignored in full mode.

## Value

`TRUE` or `FALSE`. An error is raised for an unknown `cert`.

## Details

Evans 4.2 is exactly the 8 orbit-1 cuts; `uc_k159_poly` uses cuts from
orbits 1 and 7 and their symmetric images (both orbits are closed under
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md));
the cross-ratio law and the Sihag–Patra–Pan witness (`"spp_w"`,
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md))
are proved from the full model, not from a cut subset, so they are valid
in full mode only. In full mode every certificate is allowed.

## See also

[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md),
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)

## Examples

``` r
cuts <- uc_build_cuts()
uc_certificate_allowed("k159", "relaxation", cuts$rows_decoupled_104)
#> [1] TRUE
uc_certificate_allowed("cross_ratio", "relaxation", cuts$rows_relaxation_126)
#> [1] FALSE
uc_certificate_allowed("spp_w", "relaxation", cuts$rows_relaxation_126)
#> [1] FALSE
```
