import Lake
open Lake DSL

package ErdosStraus34 where

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.22.0"

-- Every module under `ErdosStraus/` (top level, `Annealed/` and `Uniform/`), discovered automatically;
-- Build and check everything with `./compile.sh` (see README.md).
@[default_target]
lean_lib ErdosStraus where
  globs := #[.submodules `ErdosStraus]
