module

public import ErdosStraus.Annealed.EvSite2
public import ErdosStraus.Annealed.FrDefs
public import ErdosStraus.BoxA.KeyBa

@[expose] public section
/-!
# Box region `B_a`, part 4: the conditional key lemma

The conditional `B_a` family (`CondFamBa`): `AdmBa`, `s_t ≤ E0`, `s_t ∣ a + r c`, `v_t` free of
divisors in `[2, Q]`, `v_t` squarefree with `ω(v_t) ≤ K0`.

-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemmaB ErdosStraus.Annealed

/-- The conditional `B_a` family. -/
def CondFamBa (A0 C0 Y L Q P0 E0 K0 : ℕ) (r : ℤ) (t : Triple) : Prop :=
  AdmBa A0 C0 Y L t ∧ sPart P0 t ≤ E0 ∧ (sPart P0 t : ℤ) ∣ (t.a : ℤ) + r * t.c ∧
    (∀ k, 2 ≤ k → k ≤ Q → ¬ k ∣ vPart P0 t) ∧ Squarefree (vPart P0 t) ∧
    (vPart P0 t).primeFactors.card ≤ K0

theorem vPart_pos_of_adm {A0 C0 Y L P0 : ℕ} (t : Triple) (h : AdmBa A0 C0 Y L t) : 0 < vPart P0 t := by
  have hu := u_pos t h.a1 h.c1 h.d1
  have := vPart_mul_sPart P0 t
  rcases Nat.eq_zero_or_pos (vPart P0 t) with h0 | h0
  · rw [h0, zero_mul] at this; omega
  · exact h0

end ErdosStraus.BoxA
