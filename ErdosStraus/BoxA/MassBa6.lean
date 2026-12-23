module

public import ErdosStraus.BoxA.MassBa5

@[expose] public section
/-!
# Box mass, part 6: `B_a` and `B_c` inside the union, and the union's mass

* `rhoInv r e`: an inverse of `r` mod `e`; `class_swap`: `e ∣ a + r⁻¹ c ⇒ e ∣ c + r a`.
-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.Annealed ErdosStraus.Free
  ErdosStraus.Uniform ErdosStraus.Region5

theorem triple_eta (τ : Triple) : (⟨τ.a, τ.c, τ.d⟩ : Triple) = τ := by cases τ; rfl

/-- An inverse of `r` mod `e` (any value when `e ≤ 1` or `(r, e) ≠ 1`). -/
noncomputable def rhoInv (r e : ℕ) : ℕ :=
  if h : 1 < e ∧ Nat.Coprime r e then Classical.choose (Nat.exists_mul_mod_eq_one_of_coprime h.2 h.1)
  else 1

theorem rhoInv_spec {r e : ℕ} (he : 1 < e) (hr : Nat.Coprime r e) : r * rhoInv r e % e = 1 := by
  unfold rhoInv; rw [dif_pos ⟨he, hr⟩]; exact (Classical.choose_spec (Nat.exists_mul_mod_eq_one_of_coprime hr he)).2

theorem rhoInv_coprime {r e : ℕ} (hr : Nat.Coprime r e) : Nat.Coprime (rhoInv r e) e := by
  rcases Nat.lt_or_ge 1 e with he | he
  · have h := rhoInv_spec he hr
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpe hpρ
    have h1 : p ∣ r * rhoInv r e := dvd_mul_of_dvd_right hpρ r
    have h2 : r * rhoInv r e = e * (r * rhoInv r e / e) + 1 := by
      have := Nat.div_add_mod (r * rhoInv r e) e; omega
    have h3 : p ∣ e * (r * rhoInv r e / e) := dvd_mul_of_dvd_left hpe _
    rw [h2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h3).mp h1))
  · have : rhoInv r e = 1 := by unfold rhoInv; rw [dif_neg (by omega)]
    rw [this]; exact Nat.coprime_one_left e

/-- **The class under the swap.** -/
theorem class_swap {r e a c : ℕ} (he : 1 ≤ e) (hr : Nat.Coprime r e)
    (h : (e:ℤ) ∣ (a:ℤ) + ((rhoInv r e : ℕ) : ℤ) * c) : (e:ℤ) ∣ (c:ℤ) + (r:ℤ) * a := by
  rcases Nat.lt_or_ge 1 e with he1 | he1
  · have hs := rhoInv_spec he1 hr
    set ρ := rhoInv r e
    set q := r * ρ / e
    have h2 : r * ρ = e * q + 1 := by rw [← hs]; exact (Nat.div_add_mod (r * ρ) e).symm
    have h2z : (r:ℤ) * ρ = e * q + 1 := by exact_mod_cast h2
    have e1 : (c:ℤ) + r * a = r * ((a:ℤ) + ρ * c) - e * (q * c) := by
      linear_combination (-(c:ℤ)) * h2z
    rw [e1]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
  · have : e = 1 := by omega
    subst this; simp

end ErdosStraus.BoxA
