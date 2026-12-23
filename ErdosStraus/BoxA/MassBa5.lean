module

public import ErdosStraus.BoxA.MassBa4

@[expose] public section
/-!
# Wide regions: one scale box

* `memTBa_range`, `boxBa`, `mem_boxBa`: one scale box of the wide region `W_a`, all `e ∈ EsetF`, class
  parameter `ρ e` (a function of `e`, so that the mirror region can use `ρ e = r⁻¹ mod e`).
-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Annealed ErdosStraus.Free ErdosStraus.Uniform
  ErdosStraus.Region5

/-- Ranges of a `TBa` member. -/
theorem memTBa_range {L B D X e ρ : ℕ} {τ : Triple} (hτ : τ ∈ TBa L B D X e ρ) :
    (X ≤ τ.a ∧ τ.a < 2 * X) ∧ (B ≤ τ.c ∧ τ.c < 2 * B) ∧ (D ≤ τ.d ∧ τ.d < 2 * D) := by
  obtain ⟨p, hp, hτ'⟩ := mem_biUnion.mp hτ
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hτ'
  obtain ⟨-, -, hc1, hc2, hd1, hd2, -⟩ := mem_triXCD hp
  obtain ⟨haI, -⟩ := mem_filter.mp ha
  exact ⟨mem_Ico.mp haI, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩

/-- One `B_a` scale box, all `e`. -/
def boxBa (L P0 : ℕ) (ρ : ℕ → ℕ) (i' j i : ℕ) : Finset Triple :=
  (EsetF L P0).biUnion (fun e => TBa L (2 ^ i') (2 ^ j) (2 ^ i) e (ρ e))

theorem mem_boxBa {L P0 : ℕ} {ρ : ℕ → ℕ} {i' j i : ℕ} {τ : Triple} (h : τ ∈ boxBa L P0 ρ i' j i) :
    (2 ^ i ≤ τ.a ∧ τ.a < 2 * 2 ^ i) ∧ (2 ^ i' ≤ τ.c ∧ τ.c < 2 * 2 ^ i') ∧
      (2 ^ j ≤ τ.d ∧ τ.d < 2 * 2 ^ j) := by
  obtain ⟨e, -, hτ⟩ := mem_biUnion.mp h
  exact memTBa_range hτ

end ErdosStraus.BoxA
