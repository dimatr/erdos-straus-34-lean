module

public import ErdosStraus.Annealed.AffineBrun2
public import ErdosStraus.Annealed.FrParams
public import ErdosStraus.MassB
public import ErdosStraus.Params73
public import ErdosStraus.Sieve5

@[expose] public section
/-!
# Brun's pure sieve along progressions at the free-order roughness `Q = QF L = 2^{128ℓ}`

* `main_geF`: the Brun tail against `V ≥ 1/(293ℓ)`, with `Π(1+2g) ≤ 412 (128ℓ)²` (`MassB.prod_two_le2`);
* the Brun order is `r = rB ℓ = 2⌊ℓ/2⌋ + 43 ≥ ℓ + 42`; the remainder needs `X ≥ 2^{J0F}`,
  `J0F = 30 + ℓ + (128ℓ + 1) rB ℓ` (`remF`, `QF_ge101`, `pow3_le`).
The sieve itself, with the factor `λ_K`, is `Uniform.BrunK` (Lemma `lem:brun`, Corollary `cor:good`).
-/
namespace ErdosStraus.Free

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Sieve73 ErdosStraus.Rough73
  ErdosStraus.Brun ErdosStraus.Sieve5 ErdosStraus.Omega73 ErdosStraus.Annealed.AffineBrun

/-- The lower end of the `d`-scales for Brun's remainder at `Q = 2^{128ℓ}`. -/
def J0F (L : ℕ) : ℕ := 30 + ell L + (128 * ell L + 1) * rB (ell L)

theorem pow3_le : ∀ ℓ : ℕ, 10 ≤ ℓ → ℓ ^ 3 ≤ 2 ^ ℓ := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ ℓ hℓ ih =>
    have h1 : 4 * (ℓ + 1) ≤ 5 * ℓ := by omega
    have h2 : (4 * (ℓ + 1)) ^ 3 ≤ (5 * ℓ) ^ 3 := Nat.pow_le_pow_left h1 3
    rw [mul_pow, mul_pow] at h2
    norm_num at h2
    have h3 : (ℓ + 1) ^ 3 ≤ 2 * ℓ ^ 3 := by omega
    calc (ℓ + 1) ^ 3 ≤ 2 * ℓ ^ 3 := h3
      _ ≤ 2 * 2 ^ ℓ := by omega
      _ = 2 ^ (ℓ + 1) := by ring

/-- `V − T/2^r ≥ V₀(1 − 2⁻¹⁰)` at `r = rB ℓ`, `V₀ = 1/(293ℓ)`, `T ≤ 412 (128ℓ)²`. -/
theorem main_geF {V T l : ℝ} {ℓ : ℕ} (hl : l = ℓ) (hℓ : 10 ≤ ℓ)
    (hV : 1 / (293 * l) ≤ V) (hT : T ≤ 412 * (128 * l) ^ 2) :
    1 / (293 * l) * (1 - 1 / 1024) ≤ V - T / 2 ^ (rB ℓ) := by
  have hl1 : (10:ℝ) ≤ l := by rw [hl]; exact_mod_cast hℓ
  have h3 : l ^ 3 ≤ (2:ℝ) ^ ℓ := by rw [hl]; exact_mod_cast pow3_le ℓ hℓ
  have h2 : (2:ℝ) ^ 41 * l ^ 3 ≤ 2 ^ (rB ℓ) := by
    calc (2:ℝ) ^ 41 * l ^ 3 ≤ 2 ^ 41 * 2 ^ ℓ := by gcongr
      _ = 2 ^ (ℓ + 41) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (rB ℓ) := pow_le_pow_right₀ (by norm_num) (by have := rB_ge ℓ; omega)
  have hl0 : 0 < l := by linarith
  have hT' : T / 2 ^ (rB ℓ) ≤ 1 / (293 * l) * (1 / 1024) := by
    rw [div_le_iff₀ (by positivity)]
    calc T ≤ 412 * (128 * l) ^ 2 := hT
      _ ≤ 1 / (293 * l) * (1 / 1024) * (2 ^ 41 * l ^ 3) := by
          rw [show 1 / (293 * l) * (1 / 1024) * (2 ^ 41 * l ^ 3) = (2 ^ 41 / (293 * 1024)) * l ^ 2 by
            field_simp <;> ring]
          have hp : 0 ≤ l ^ 2 := by positivity
          nlinarith
      _ ≤ 1 / (293 * l) * (1 / 1024) * 2 ^ (rB ℓ) := by gcongr
  have e : 1 / (293 * l) * (1 - 1 / 1024) = 1 / (293 * l) - 1 / (293 * l) * (1 / 1024) := by ring
  rw [e]; linarith

theorem QF_ge101 (L : ℕ) (hL : 2 ^ 23 ≤ L) : 101 ≤ QF L := by
  have hℓ := ell_ge_of_pow hL
  unfold QF
  exact le_trans (by norm_num : 101 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem remF {ℓ j : ℕ} (hexp : 30 + ℓ + (128 * ℓ + 1) * rB ℓ ≤ j) :
    2 ^ 30 * ℓ * (2 * 2 ^ (128 * ℓ)) ^ (rB ℓ) ≤ 2 ^ j := by
  have hl : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self).le
  calc 2 ^ 30 * ℓ * (2 * 2 ^ (128 * ℓ)) ^ (rB ℓ)
      ≤ 2 ^ 30 * 2 ^ ℓ * (2 ^ (128 * ℓ + 1)) ^ (rB ℓ) := by
        rw [show 2 * 2 ^ (128 * ℓ) = 2 ^ (128 * ℓ + 1) by rw [pow_succ]; ring]; gcongr
    _ = 2 ^ (30 + ℓ + (128 * ℓ + 1) * rB ℓ) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hexp

end ErdosStraus.Free
