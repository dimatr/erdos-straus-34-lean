module

public import ErdosStraus.Mass73
public import ErdosStraus.Sieve5
public import ErdosStraus.Sieve73

@[expose] public section
/-!
# The scale parameters

`Hf L = H₀ = 3ℓ + 4` and `Gf L = G₀ = 16ℓ` (Proposition `prop:massF0`).
-/
namespace ErdosStraus.Region5

set_option linter.unusedSectionVars false

open Finset ErdosStraus ErdosStraus.Mass73 ErdosStraus.Sieve73 ErdosStraus.Sieve5

/-- `H = 3ℓ + 4`: room for `K ≤ 2^{3ℓ}` and the dyadic rounding in `u ≤ 2^L`. -/
def Hf (L : ℕ) : ℕ := 3 * ell L + 4
/-- `G = 16ℓ`: `d` well above `ac`. -/
def Gf (L : ℕ) : ℕ := 16 * ell L

section
variable [Numer]

/-! ## Counting the scales -/

end

end ErdosStraus.Region5
