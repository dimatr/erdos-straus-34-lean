module

public import ErdosStraus.Annealed.FrFubD
public import ErdosStraus.Annealed.EvSite2
public import ErdosStraus.Annealed.FrDefs
public import ErdosStraus.Annealed.FrNum2
public import ErdosStraus.Annealed.FrSums

@[expose] public section
/-!
# Prop 6.4 analogue for the conditional family at the free-order parameters, `ℓ ≥ 24`

`Q = QF L = 2^{128ℓ}`, `E0 = E0F L = 2^{5ℓ}`, `Y = Yf L = 2^{ℓ³}`, `K0 = 3ℓ`, `ℓ = ell L ≥ 24`, any
`k ≥ 1` with `2k ≤ 2^{3ℓ+6}`, and `μ = muE (famE P0 r F) ≤ 2^{3ℓ}`. The multi-site sums come from
`site_sum_multi_freeD`, with `α = 4·AF = 2⁻¹⁴` for both activities (`r = 1`, `θ = e^{τ}`) and
(`r = 2`, `θ = 1`).

* `bracket_le`, `muE_nonneg`, `QF_pos`, `alpha_F`, `L_pos24`: helpers.
* the gas bounds themselves (`≤ −0.995 μ`, `≤ 8.001 μ`) are `BoxA.KPF`.
-/

/-! ## Numerical helpers -/

namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.EvStep ErdosStraus.EvSite
  ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction

theorem bracket_le {s f : ℝ} (hs2 : s ≤ 1001 / 1000) (hf0 : 0 ≤ f)
    (hf1 : f ≤ (1 / 2 ^ 14) / (1 - 1 / 2 ^ 14)) : -1 + 3 * (s - 1) + 4 * s * f ≤ -(995 / 1000) := by
  have : s * f ≤ 1001 / 1000 * ((1 / 2 ^ 14) / (1 - 1 / 2 ^ 14)) := mul_le_mul hs2 hf1 hf0 (by norm_num)
  norm_num at this ⊢; linarith

theorem muE_nonneg (fam : List Ev) : 0 ≤ muE fam := by
  unfold muE; exact sum_nonneg (fun t _ => by positivity)

end ErdosStraus.Annealed

/-! ## The free-order family hypotheses -/

namespace ErdosStraus.Free

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.EvStep ErdosStraus.EvSite
  ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction ErdosStraus.Annealed

variable {L P0 r k : ℕ} {F : Finset Triple}

theorem QF_pos (L : ℕ) : 1 ≤ QF L := by unfold QF; exact Nat.one_le_two_pow

theorem alpha_F : 4 * AF = 1 / 2 ^ 14 := by unfold AF; norm_num

end ErdosStraus.Free

namespace ErdosStraus.Free

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.EvStep ErdosStraus.EvSite
  ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction ErdosStraus.Annealed

variable {L P0 r k : ℕ} {F : Finset Triple}

theorem L_pos24 (hℓ : 24 ≤ ell L) : 1 ≤ L := by
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; unfold ell at hℓ; rw [Nat.log2_zero] at hℓ; omega
  · exact h0

end ErdosStraus.Free
