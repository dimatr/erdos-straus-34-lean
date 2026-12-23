module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Primorial
public import ErdosStraus.Annealed.CondPrune

@[expose] public section
/-!
# M2: nested pruning of the conditional family (paper Lemma 5.5)

`NestC P0 j t`: `v_j ∣ v_t`, `v_t ≠ v_j`, and `t` is compatible with `j` mod `v_j`
(`v_j ∣ a_t c_j − a_j c_t`, i.e. the same class `−a c⁻¹`). `pruneC P0 F` drops every `t` nested
under some `j ∈ F`.

-/
namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.KeyLemmaB

/-- Conditional nesting: `t` is a nested partner of `j`. -/
def NestC (P0 : ℕ) (j t : Triple) : Prop :=
  vPart P0 j ∣ vPart P0 t ∧ vPart P0 t ≠ vPart P0 j ∧
    ((vPart P0 j : ℕ) : ℤ) ∣ (t.a : ℤ) * j.c - (j.a : ℤ) * t.c

open Classical in
/-- The pruned family. -/
noncomputable def pruneC (P0 : ℕ) (F : Finset Triple) : Finset Triple :=
  F.filter (fun t => ¬ ∃ j ∈ F, NestC P0 j t)

end ErdosStraus.Annealed
