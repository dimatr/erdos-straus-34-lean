module

public import ErdosStraus.Annealed.EvSite2
public import ErdosStraus.Annealed.FrDefs
public import ErdosStraus.Annealed.FrNum

@[expose] public section
/-!
# Helpers for the averaged step cost (Lemma `lem:avgcost`)

* `GF ℓ = Γ = ℓ³ − 2ℓ − 7` (`GF_add`), the cap of the step cost.
* `min_ge_quad`: `min(x, G) ≥ x − x²/(4G)`; `sum_range_sq6`, `sum_range_j2nj`, `sum_range_j2nj2`:
  `Σ j(d−j) = (d³−d)/6`, `Σ j²(d−j)² = (d⁵−d)/30`.
The lemma itself is `BoxA.NumX.arith_main24X`.
-/
namespace ErdosStraus.Free

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Annealed

/-- The floor gain `G = ℓ³ − 2ℓ − 7`. -/
def GF (ℓ : ℕ) : ℕ := ℓ ^ 3 - 2 * ℓ - 7

theorem GF_add {ℓ : ℕ} (hℓ : 24 ≤ ℓ) : GF ℓ + 2 * ℓ + 7 = ℓ ^ 3 := by
  unfold GF
  have : 2 * ℓ + 7 ≤ ℓ ^ 3 := by
    have h1 : 24 * 24 * ℓ ≤ ℓ * ℓ * ℓ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hℓ hℓ)
    have e : ℓ ^ 3 = ℓ * ℓ * ℓ := by ring
    omega
  omega

/-! ## Power sums -/

theorem sum_range_sq6 (n : ℕ) : 6 * ∑ j ∈ range (n + 1), (j:ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_range_j2nj (n : ℕ) : 12 * ∑ j ∈ range (n + 1), (j:ℝ) ^ 2 * (n - j) = (n:ℝ) ^ 4 - n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have e : ∀ j : ℕ, (j:ℝ) ^ 2 * (((n + 1 : ℕ) : ℝ) - j) = j ^ 2 * (n - j) + j ^ 2 := fun j => by
      push_cast; ring
    simp_rw [e, sum_add_distrib]
    have h2 := sum_range_sq6 n
    push_cast
    linear_combination ih + 2 * h2

theorem sum_range_j2nj2 (n : ℕ) :
    30 * ∑ j ∈ range (n + 1), ((j:ℝ) * (n - j)) ^ 2 = (n:ℝ) ^ 5 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have e : ∀ j : ℕ, ((j:ℝ) * (((n + 1 : ℕ) : ℝ) - j)) ^ 2
        = (j * (n - j)) ^ 2 + 2 * (j ^ 2 * (n - j)) + j ^ 2 := fun j => by push_cast; ring
    simp_rw [e, sum_add_distrib, ← mul_sum]
    have h2 := sum_range_sq6 n
    have h3 := sum_range_j2nj n
    push_cast
    linear_combination ih + 5 * h3 + 5 * h2

/-- `min(x, G) ≥ x − x²/(4G)`. -/
theorem min_ge_quad {x G : ℝ} (_hx : 0 ≤ x) (hG : 0 < G) : x - x ^ 2 / (4 * G) ≤ min x G := by
  rcases le_total x G with h | h
  · rw [min_eq_left h]
    have : 0 ≤ x ^ 2 / (4 * G) := by positivity
    linarith
  · rw [min_eq_right h]
    have : x - x ^ 2 / (4 * G) - G = -((x - 2 * G) ^ 2 / (4 * G)) := by field_simp <;> ring
    have : 0 ≤ (x - 2 * G) ^ 2 / (4 * G) := by positivity
    linarith

/-! ## The polynomial inequality -/

/-! ## The summed exponent inequality -/

/-! ## One step cost -/

/-! ## The constants for `ℓ ≥ 24` -/

/-! ## The average bound -/

end ErdosStraus.Free
