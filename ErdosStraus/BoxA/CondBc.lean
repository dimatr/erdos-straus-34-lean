module

public import ErdosStraus.BoxA.CondBa

@[expose] public section
/-!
# Box region `B_c`, the mirror of `B_a`

`B_c`: `c ≥ A0`, `Y ≤ a, d < C0`, i.e. the swap `(a, c, d) ↦ (c, a, d)` of `B_a`. The swap keeps `u`, and the
class `D ∣ a + ρc` becomes `D ∣ c + ρ'a` with `ρρ' ≡ 1 (mod D)` (`ρ` is a unit mod `D` on a nonempty cell).

* `swapT`, `swapT_u`, `AdmBc`.
-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemmaB ErdosStraus.Annealed

/-- The swap `(a, c, d) ↦ (c, a, d)`. -/
def swapT (t : Triple) : Triple := ⟨t.c, t.a, t.d⟩

@[simp] theorem swapT_a (t : Triple) : (swapT t).a = t.c := rfl
@[simp] theorem swapT_c (t : Triple) : (swapT t).c = t.a := rfl
@[simp] theorem swapT_d (t : Triple) : (swapT t).d = t.d := rfl

theorem swapT_u (t : Triple) : (swapT t).u = t.u := by
  unfold Triple.u swapT; simp only; ring_nf

theorem swapT_inj : Function.Injective swapT := by
  intro t t' h
  simp only [swapT, Triple.mk.injEq] at h
  exact triple_ext h.2.1 h.1 h.2.2

theorem sPart_swapT (P0 : ℕ) (t : Triple) : sPart P0 (swapT t) = sPart P0 t := by
  unfold sPart; rw [swapT_u]

theorem vPart_swapT (P0 : ℕ) (t : Triple) : vPart P0 (swapT t) = vPart P0 t := by
  unfold vPart; rw [swapT_u, sPart_swapT]

/-- The `B_c` region. -/
def AdmBc (A0 C0 Y L : ℕ) (t : Triple) : Prop := AdmBa A0 C0 Y L (swapT t)

theorem AdmBc.a1 {A0 C0 Y L : ℕ} {t : Triple} (h : AdmBc A0 C0 Y L t) : 1 ≤ t.a := AdmBa.c1 (t := swapT t) h
theorem AdmBc.c1 {A0 C0 Y L : ℕ} {t : Triple} (h : AdmBc A0 C0 Y L t) : 1 ≤ t.c := AdmBa.a1 (t := swapT t) h
theorem AdmBc.d1 {A0 C0 Y L : ℕ} {t : Triple} (h : AdmBc A0 C0 Y L t) : 1 ≤ t.d := AdmBa.d1 (t := swapT t) h
theorem AdmBc.hg {A0 C0 Y L : ℕ} {t : Triple} (h : AdmBc A0 C0 Y L t) : Nat.gcd t.a t.c = 1 := by
  have := AdmBa.hg h; simp only [swapT_a, swapT_c] at this; rw [Nat.gcd_comm]; exact this
theorem AdmBc.hu {A0 C0 Y L : ℕ} {t : Triple} (h : AdmBc A0 C0 Y L t) : t.u ≤ 2 ^ L := by
  have := AdmBa.hu h; rwa [swapT_u] at this

/-- The conditional `B_c` family. -/
def CondFamBc (A0 C0 Y L Q P0 E0 K0 : ℕ) (r : ℤ) (t : Triple) : Prop :=
  AdmBc A0 C0 Y L t ∧ sPart P0 t ≤ E0 ∧ (sPart P0 t : ℤ) ∣ (t.a : ℤ) + r * t.c ∧
    (∀ k, 2 ≤ k → k ≤ Q → ¬ k ∣ vPart P0 t) ∧ Squarefree (vPart P0 t) ∧
    (vPart P0 t).primeFactors.card ≤ K0

end ErdosStraus.BoxA
