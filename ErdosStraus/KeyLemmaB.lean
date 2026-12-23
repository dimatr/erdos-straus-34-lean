module

public import ErdosStraus.Defs
public import ErdosStraus.KeyLemma

@[expose] public section
/-!
# Key Lemma 73.2(b), part 1: fibres over `(a,c)` and the off-ray term

`Adm0 Y Q L t`: the §73.0 conditions used by 73.2(b) (`Y ≤ a,c ≤ d`, `gcd(a,c) = 1`, `u ≤ 2^L`,
`u` has no divisor in `[2,Q]`). For `D ≥ 2`, `ρ`, `AdmD D ρ` is the admissible set
`{t : D ∣ u_t, u_t ≠ D, D ∣ a_t + ρ c_t}` (i.e. `-a c̄ ≡ ρ (mod D)`).

* `triple_ext`, `u_eq`, `K_pos'`, `Kac_pos`, `coprime_D`: bookkeeping.
-/
namespace ErdosStraus.KeyLemmaB

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemma

structure Adm0 (Y Q L : ℕ) (t : Triple) : Prop where
  hY : 1 ≤ Y
  ha : Y ≤ t.a
  hc : Y ≤ t.c
  had : t.a ≤ t.d
  hcd : t.c ≤ t.d
  hg : Nat.gcd t.a t.c = 1
  hu : t.u ≤ 2 ^ L
  hr : ∀ k, 2 ≤ k → k ≤ Q → ¬ k ∣ t.u

/-- Admissible for `(D, ρ)`. -/
def AdmD (D : ℕ) (ρ : ℤ) (t : Triple) : Prop := D ∣ t.u ∧ t.u ≠ D ∧ (D:ℤ) ∣ (t.a:ℤ) + ρ * t.c

instance (D : ℕ) (ρ : ℤ) : DecidablePred (AdmD D ρ) := fun t => by unfold AdmD; infer_instance

theorem triple_ext {t t' : Triple} (h1 : t.a = t'.a) (h2 : t.c = t'.c) (h3 : t.d = t'.d) : t = t' := by
  cases t; cases t'; simp_all

variable {Y Q L D : ℕ} {ρ : ℤ}

theorem u_eq (t : Triple) (h : Adm0 Y Q L t) : t.u + 1 = Numer.K * t.a * t.c * t.d :=
  u_succ t (h.hY.trans h.ha) (h.hY.trans h.hc) ((h.hY.trans h.ha).trans h.had)

theorem K_pos' : 0 < Numer.K := lt_of_lt_of_le (by norm_num) Numer.hK

theorem Kac_pos {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) : 0 < Numer.K * a * c :=
  Nat.mul_pos (Nat.mul_pos K_pos' (by omega)) (by omega)

theorem coprime_D (t : Triple) (h : Adm0 Y Q L t) (hD : D ∣ t.u) : Nat.Coprime D (Numer.K * t.a * t.c) := by
  have hu := u_eq t h
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one]
  have g1 : Nat.gcd (Numer.K * t.a * t.c) D ∣ t.u := (Nat.gcd_dvd_right _ _).trans hD
  have g2 : Nat.gcd (Numer.K * t.a * t.c) D ∣ t.u + 1 := by
    rw [hu]; exact (Nat.gcd_dvd_left _ _).trans (Dvd.intro _ rfl)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g1).mp g2)

end ErdosStraus.KeyLemmaB
