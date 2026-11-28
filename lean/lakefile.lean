import Lake
open Lake DSL

package «UCConstraints» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩
  ]

-- doc-gen4 API documentation, loaded only for documentation builds:
--   lake -R -Kenv=dev build UCConstraints @doc-gen4/doc-gen4
meta if get_config? env = some "dev" then
require «doc-gen4» from git "https://github.com/leanprover/doc-gen4" @ "v4.31.0"

-- Verso renders the Lean sources as a literate website (`lake query :literateHtml`).
require verso from git "https://github.com/leanprover/verso" @ "v4.31.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.31.0"

@[default_target]
lean_lib «UCConstraints» where
