# The 204 cut inequalities of the binary UC model

Enumerates, in exact rational arithmetic, the facets of the transport
polytope that involve both \\(p\\) and the response-type table \\(M\\),
and groups them into symmetry orbits.

## Usage

``` r
uc_build_cuts()
```

## Value

A list with

- `P`: `204 x 8` 0/1 matrix of right-hand-side coefficients on \\(p\\);

- `M`: `204 x 16` 0/1 matrix of left-hand-side coefficients on
  \\(\mathrm{vec}(\alpha \beta^\top)\\);

- `id`: stable cut identifier `1 + 16 * mask(E0) + mask(E1)`. In each
  mask the bit index is `y + 2 * z`. Row numbers keep their original
  order.

- `orbit_id`, `class_id`: smallest stable cut identifier in the orbit or
  class.

- `orbit`: orbit label (1 to 24) of each cut under
  [`uc_symmetries()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries.md);

- `class12`: class label (1 to 12) of each cut under
  [`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries_full.md);

- `D0`: coefficient of \\(s t\\) in each cut;

- `decoupled_orbits`, `relaxation_126_orbits`: orbit labels of the two
  standard relaxations;

- `rows_decoupled_104`, `rows_relaxation_126`, `rows_evans`,
  `rows_orbit7`, `rows_orbit14`, `rows_orbit24`: row indices of those
  cut families, for use as `cut_rows`.

## Details

A distribution \\(p\\) is in the UC model if and only if there are
response-type distributions \\(\alpha\\) (for \\(Z\\)) and \\(\beta\\)
(for \\(Y\\)) such that, for every cut \\(k\\), \$\$\sum\_{i,j}
M\_{k,\\,i + 4(j-1)}\\, \alpha_i \beta_j \le \sum_c P\_{k,c}\\, p_c
.\$\$ The cuts are the Hall (max-flow/min-cut) conditions for
transporting \\(\alpha \beta^\top\\) onto \\(p\\): of the 256
conditions, one per pair of subsets \\((E_0, E_1)\\) of
\\(\\{0,1\\}^2\\) (the sets of observed \\((y, z)\\) cells tested at
\\(x = 0\\) and \\(x = 1\\); unrelated to the latent \\(U_1, U_2\\)), 32
are trivial, 204 are facets and 20 are redundant. In each redundant cut
one side is an entire arm (\\(x = 0\\) or \\(x = 1\\)); in complement
form the cut is a sum of Evans single-cell bounds. The 204 facets fall
into 24 orbits (`orbit`) under the global relabeling group
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries.md)
and 12 classes (`class12`) under the order-64 variable-relabeling group
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries_full.md),
each class a union of orbits.

Orbit 1 (8 cuts) is exactly Evans's Theorem 4.2
([`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)).
The 104 cuts of the nine "decoupled" orbits {1, 5, 7, 9, 10, 11, 15, 16,
23} have no \\(s t\\) term in the parameterization of
[`uc_exact_st_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_exact_st_check.md);
they form six of the twelve classes, so being decoupled is a property of
the class. The 126-cut relaxation adds orbits {24, 17, 14, 21}; it is
not a union of classes, so it is not closed under the
variable-relabeling group.

The facet enumeration uses
[`rcdd::scdd()`](https://rdrr.io/pkg/rcdd/man/scdd.html) and takes under
a second; the result is cached for the session.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

## See also

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
(relaxation modes),
[`uc_verify_witness()`](https://sachsmc.github.io/uc-dag/r/reference/uc_verify_witness.md),
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries.md),
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries_full.md)

## Examples

``` r
cuts <- uc_build_cuts()
dim(cuts$P)
#> [1] 204   8
table(cuts$orbit)
#> 
#>  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 
#>  8  8  8  4 16  2 16  8 16  8  4  8  8  8 16 16  8 16  4  8  4  4  4  2 
table(cuts$class12)
#> 
#>  1  2  3  4  5  6  7  8  9 10 11 12 
#>  8 16 16 32  4 16  8  8 16 32 16 32 
length(cuts$rows_relaxation_126)
#> [1] 126
```
