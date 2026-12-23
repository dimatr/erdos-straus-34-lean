module

public import ErdosStraus.Annealed.ClassBound
public import ErdosStraus.Annealed.EvSite2
public import ErdosStraus.Annealed.FrDefs
public import ErdosStraus.BoxA.CondX

@[expose] public section
/-!
# Box regions, part 8: nested pruning of the union family (Lemma 6.4)

-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.KeyLemmaB ErdosStraus.Annealed

theorem coprime_DW {L Q P0 E0 : ℕ} {r : ℤ} {D : ℕ} (t : Triple) (h : CondW L Q P0 E0 r t) (hD : D ∣ t.u) :
    Nat.Coprime D (Numer.K * t.a * t.c) := by
  have hu := u_succ t h.ha h.hc h.hd
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one]
  have g1 : Nat.gcd (Numer.K * t.a * t.c) D ∣ t.u := (Nat.gcd_dvd_right _ _).trans hD
  have g2 : Nat.gcd (Numer.K * t.a * t.c) D ∣ t.u + 1 := by
    rw [hu]; exact (Nat.gcd_dvd_left _ _).trans (Dvd.intro _ rfl)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g1).mp g2)

theorem v_gt_QW {L Q P0 E0 : ℕ} {r : ℤ} (t : Triple) (ht : CondW L Q P0 E0 r t)
    (hv2 : 2 ≤ vPart P0 t) : Q < vPart P0 t := by
  by_contra h; push_neg at h
  exact ht.hr _ hv2 h dvd_rfl

end ErdosStraus.BoxA
