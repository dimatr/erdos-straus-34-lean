import Lake
open Lake DSL

package ErdosStraus34 where

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

-- Every module under `ErdosStraus/` (top level, `Annealed/`, `Uniform/` and `BoxA/`), discovered automatically.
-- Build and check everything with `./compile.sh` (see README.md).
@[default_target]
lean_lib ErdosStraus where
  globs := #[.submodules `ErdosStraus]

-- The statements a reader audits (Mathlib only, deliberate `sorry`) and their proofs; checked against each
-- other by Comparator (see `comparator.json`).
@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

-- Statement audit: definitional bridges to the library and `#print axioms`.
@[default_target]
lean_lib ImprovedStatementAudit where
  roots := #[`ImprovedStatementAudit]
