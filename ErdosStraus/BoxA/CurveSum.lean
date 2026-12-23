module

public import ErdosStraus.KeyLemma
public import Mathlib

@[expose] public section
/-!
# Box region `B_a`, part 2: the curve sum (Lemma Q)

For a squarefree `D` and `m ∈ ℤ`, the pairs `(c, d)` with `Y ≤ c, d < C₀ ≤ 2^L` on the curve
`D ∣ m c² d + 1` have `Σ 1/(c d) ≤ (L+2)/Y + (τ(D)+2)(L+2)²/D`.

* `class_sum`: a residue class mod `D` inside `[Y, 2^L]` has `Σ 1/k ≤ 1/max(δ,Y) + (L+1)/D`.
-/
namespace ErdosStraus.BoxA

open Finset ErdosStraus.KeyLemma

/-- **A residue class.** -/
theorem class_sum (S : Finset ℕ) (D Y L δ : ℕ) (hD : 1 ≤ D) (hY : 1 ≤ Y)
    (hS : ∀ k ∈ S, Y ≤ k ∧ k ≤ 2 ^ L ∧ k % D = δ) :
    ∑ k ∈ S, (1:ℝ) / k ≤ 1 / (max δ Y : ℕ) + (L + 1) / D := by
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]; positivity
  set k0 := S.min' hne
  have hk0 : k0 ∈ S := S.min'_mem hne
  obtain ⟨hk0Y, -, hk0δ⟩ := hS k0 hk0
  have hap := ap_sum S k0 D L hk0 (hY.trans hk0Y) hD (fun k hk => S.min'_le k hk)
    (fun k hk => by
      apply Nat.dvd_of_mod_eq_zero
      exact Nat.sub_mod_eq_zero_of_mod_eq ((hS k hk).2.2.trans hk0δ.symm))
    (fun k hk => by
      have h1 := (hS k hk).2.1
      have h2 : 2 ^ L ≤ D * 2 ^ L := Nat.le_mul_of_pos_left _ hD
      omega)
  have hmax : max δ Y ≤ k0 := by
    apply max_le _ hk0Y
    rw [← hk0δ]; exact Nat.mod_le _ _
  have hm1 : 1 ≤ max δ Y := le_trans hY (le_max_right _ _)
  have h1 : (1:ℝ) / k0 ≤ 1 / (max δ Y : ℕ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hm1) (by exact_mod_cast hmax)
  linarith

end ErdosStraus.BoxA
