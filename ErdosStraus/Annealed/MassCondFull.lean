module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.NumberTheory.Harmonic.Bounds
public import ErdosStraus.Params73
public import ErdosStraus.Region5

@[expose] public section
/-!
# Helpers for the scale conditions

* `le_two_pow_succ`: `x + 3 ≤ 2^{ℓ+1}` for `x ≤ L`;
* `exp_unique`: the dyadic block of an integer is unique.
-/
namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Sieve5 ErdosStraus.Region5

/-- `x + 3 ≤ 2^{ℓ+1}` for `x ≤ L`. -/
theorem le_two_pow_succ {L x : ℕ} (hx : x ≤ L) : x + 3 ≤ 2 ^ (ell L + 1) := by
  have := succ_le_two_pow_ell L
  have hℓ : 2 ≤ 2 ^ ell L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell L := Nat.pow_le_pow_right (by norm_num) (by unfold ell; omega)
  rw [pow_succ]; omega

theorem exp_unique {i k a : ℕ} (h1 : 2 ^ i ≤ a) (h2 : a < 2 * 2 ^ i) (h3 : 2 ^ k ≤ a)
    (h4 : a < 2 * 2 ^ k) : i = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega
  · have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega

end ErdosStraus.Annealed
