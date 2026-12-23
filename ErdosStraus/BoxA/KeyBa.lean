module

public import ErdosStraus.KeyLemmaB
public import ErdosStraus.BoxA.CurveSum

@[expose] public section
/-!
# Arithmetic of the region `a ≥ A₀`, `Y ≤ c, d < C₀`

`AdmBa A0 C0 Y L t`: `a ≥ A0`, `Y ≤ c, d < C0`, `gcd(a, c) = 1`, `u ≤ 2^L`, `Y ≤ A0` (`AdmBa.a1`, `AdmBa.c1`,
`AdmBa.d1`); `u_int`, `two_acd_le_u`, `a_le_u'`, `coprime_ratio_eq`, `sum_inv_le_harm`, `cube_lt`: the
arithmetic used by the injectivity of the core (`InjArith`, `InjW`).
-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemma ErdosStraus.KeyLemmaB

structure AdmBa (A0 C0 Y L : ℕ) (t : Triple) : Prop where
  hY : 1 ≤ Y
  hYA : Y ≤ A0
  ha : A0 ≤ t.a
  hc : Y ≤ t.c
  hd : Y ≤ t.d
  hc0 : t.c < C0
  hd0 : t.d < C0
  hg : Nat.gcd t.a t.c = 1
  hu : t.u ≤ 2 ^ L

variable {A0 C0 Y L D : ℕ} {ρ : ℤ}

theorem AdmBa.a1 {t : Triple} (h : AdmBa A0 C0 Y L t) : 1 ≤ t.a := h.hY.trans (h.hYA.trans h.ha)
theorem AdmBa.c1 {t : Triple} (h : AdmBa A0 C0 Y L t) : 1 ≤ t.c := h.hY.trans h.hc
theorem AdmBa.d1 {t : Triple} (h : AdmBa A0 C0 Y L t) : 1 ≤ t.d := h.hY.trans h.hd

theorem u_int (t : Triple) (ha : 1 ≤ t.a) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) :
    (t.u : ℤ) = (Numer.K:ℤ) * t.a * t.c * t.d - 1 := by
  have := u_succ t ha hc hd
  have h' : ((t.u + 1 : ℕ) : ℤ) = ((Numer.K * t.a * t.c * t.d : ℕ) : ℤ) := by rw [this]
  push_cast at h'; linarith

theorem two_acd_le_u (t : Triple) (ha : 1 ≤ t.a) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) :
    2 * (t.a * t.c * t.d) ≤ t.u := by
  have h := u_succ t ha hc hd
  have h1 : 1 ≤ t.a * t.c * t.d := Nat.mul_le_mul (Nat.mul_le_mul ha hc) hd
  have h2 : 4 * (t.a * t.c * t.d) ≤ Numer.K * t.a * t.c * t.d := by
    have := Nat.mul_le_mul_right (t.a * t.c * t.d) Numer.hK
    calc 4 * (t.a * t.c * t.d) ≤ Numer.K * (t.a * t.c * t.d) := this
      _ = _ := by ring
  omega

theorem a_le_u' (t : Triple) (ha : 1 ≤ t.a) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) : t.a ≤ t.u := by
  have := two_acd_le_u t ha hc hd
  have h1 : t.a ≤ t.a * t.c * t.d := by
    calc t.a = t.a * 1 * 1 := by ring
      _ ≤ t.a * t.c * t.d := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hc) hd
  omega

/-- Coprime pairs on the same ray are equal. -/
theorem coprime_ratio_eq {a c a' c' : ℕ} (ha : 1 ≤ a) (hg : Nat.gcd a c = 1) (hg' : Nat.gcd a' c' = 1)
    (h : a * c' = a' * c) : a = a' ∧ c = c' := by
  have h1 : a ∣ a' := Nat.Coprime.dvd_of_dvd_mul_right hg (show a ∣ a' * c from ⟨c', h.symm⟩)
  have h2 : a' ∣ a := Nat.Coprime.dvd_of_dvd_mul_right hg' (show a' ∣ a * c' from ⟨c, h⟩)
  have haa := Nat.dvd_antisymm h1 h2
  subst haa
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha h.symm⟩

/-! ## Case 1: `D ≤ A0` -/

/-! ## Case 2: `D > A0` -/

/-- `Σ_{k ∈ S} 1/k ≤ L + 1` for `S ⊆ [1, 2^L]`. -/
theorem sum_inv_le_harm (S : Finset ℕ) (L : ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ 2 ^ L) :
    ∑ k ∈ S, (1:ℝ) / k ≤ L + 1 := by
  set g : ℕ → ℕ := fun k => k - 1
  have hinj : Set.InjOn g S := by
    intro x hx y hy h; have := (hS x hx).1; have := (hS y hy).1; simp only [g] at h; omega
  have e : ∑ k ∈ S, (1:ℝ) / (k:ℝ) = ∑ i ∈ S.image g, (1:ℝ) / ((i:ℝ) + 1) := by
    rw [sum_image hinj]; apply sum_congr rfl; intro k hk
    have := (hS k hk).1
    simp only [g]; rw [Nat.cast_sub this]; push_cast; ring_nf
  rw [e]
  calc ∑ i ∈ S.image g, (1:ℝ) / ((i:ℝ) + 1)
      ≤ ∑ i ∈ range (2 ^ L), (1:ℝ) / ((i:ℝ) + 1) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
          have := hS k hk; exact mem_range.mpr (by simp only [g]; omega)
        · intro _ _ _; positivity
    _ ≤ L + 1 := harmonic_le L _ le_rfl

theorem cube_lt {c d C0 : ℕ} (hc : c < C0) (hd : d < C0) : c ^ 2 * d < C0 ^ 3 := by
  have h1 : c ^ 2 ≤ C0 ^ 2 := Nat.pow_le_pow_left hc.le 2
  have h0 : 0 < C0 := by omega
  calc c ^ 2 * d < C0 ^ 2 * C0 := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; have : 0 < C0 ^ 2 * C0 := by positivity
          simpa using this
        · exact Nat.mul_lt_mul_of_le_of_lt h1 hd (by positivity)
    _ = C0 ^ 3 := by ring

/-! ## The combined bound -/

end ErdosStraus.BoxA
