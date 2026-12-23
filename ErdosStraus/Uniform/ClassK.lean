module

public import ErdosStraus.Uniform.MassK

@[expose] public section
/-!
# Uniform `K`, stage 2: the class bound with no constant `C`

-/
namespace ErdosStraus.Uniform

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.Mertens ErdosStraus.EvStep
  ErdosStraus.EvSite ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction
  ErdosStraus.Annealed ErdosStraus.Annealed.ClassBound ErdosStraus.Free

/-- The gain, with `λ_K ≥ Π_{p ∣ K}(1 + 1/p)` in front. -/
theorem gain_aux (Pi lam S l : ℝ) (hPi : 1 ≤ Pi) (hPl : Pi ≤ lam) (hS0 : 0 ≤ S)
    (hg : 0.6 / Pi * l ≤ S) (hl : 0 ≤ l) :
    0.6 * l ≤ lam * S := by
  have e1 : 0.6 * l = Pi * (0.6 / Pi * l) := by
    have : Pi ≠ 0 := by linarith
    field_simp
  rw [e1]
  calc Pi * (0.6 / Pi * l) ≤ Pi * S := mul_le_mul_of_nonneg_left hg (by linarith)
    _ ≤ lam * S := mul_le_mul_of_nonneg_right hPl hS0

end ErdosStraus.Uniform
