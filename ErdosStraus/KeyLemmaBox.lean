module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ErdosStraus.KeyLemmaB

@[expose] public section
/-!
# Key Lemma 73.2(b), part 2: dyadic boxes

`X = D/(4λ₁)`. Boxes `[2^i, 2^{i+1}) × [2^j, 2^{j+1})`, `i, j ≤ L`.
* `a_le_u`, `c_le_u`: the arithmetic of the assembly.
-/
namespace ErdosStraus.KeyLemmaB

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemma

/-- Indicator. -/
noncomputable def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

end ErdosStraus.KeyLemmaB
