module

public import ErdosStraus.Annealed.FrKP2
public import ErdosStraus.BoxA.NumX

@[expose] public section
/-!
# Box regions, part 10: Prop 6.4 for the union family at the free-order parameters

Twins of `FrKP2` for `CondOKX` (`F0 ∪ B_a`), with the union constants of `NumX`:

-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.EvStep ErdosStraus.EvSite
  ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction ErdosStraus.Annealed
  ErdosStraus.Free

variable {L P0 r k A0 C0 : ℕ} {F : Finset Triple}

theorem five_le_tauX {L : ℕ} (hℓ : 24 ≤ ell L) : 5 * (1 / (2:ℝ) ^ (ell L + 6)) ≤ τf L := by
  have hτ : τf L = 1 / (3072 * (ell L : ℝ)) := by unfold τf K0f; push_cast; ring
  rw [hτ]
  generalize ell L = ℓ at hℓ ⊢
  have h2l : 240 * ℓ ≤ 2 ^ ℓ := by
    have h := Nat.lt_two_pow_self (n := ℓ - 12)
    have h12 : 2 ^ 12 ≤ 2 ^ (ℓ - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ ℓ = 4096 * 2 ^ (ℓ - 12) := by
      rw [show (4096:ℕ) = 2 ^ 12 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hℓr : (240 * ℓ : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast h2l
  have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  rw [pow_add, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num; linarith

end ErdosStraus.BoxA
