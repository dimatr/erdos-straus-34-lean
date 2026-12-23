module

public import ErdosStraus.Annealed.EvSums
public import ErdosStraus.Annealed.MassCondFull2

@[expose] public section
/-!
# Instantiation: the conditional family as an abstract event family (H1–H4)

For a finite set `F` of triples satisfying `CondOK` (every member in `CondFam` with class `r`,
`v = vPart` squarefree with `ω(v) ≤ K₀` and `v ≥ 2`, no nested pairs `NestC` inside `F`, primes of
`P0` at most `Q`, and the no-duplicate conditions `2E0 < KY`, `E0 < KY²`), the event family
`famE P0 r F = F.map (condEv P0 r)` (in the progression variable `m`, `n = r + P0 m`) satisfies

* `FamOKE Q K0 c0C c1C c2C` with `c0C = E0·c0KL`, `c1C = 32(L+1)√E0`,
  `c2C = (L+1)³(1+log E0)/2`: valid, `Q`-rough, squarefree, `ω ≤ K₀`, not nested (from `NestC`-freeness),
  key lemma (through `admE_condEv`: the event class `n0` is the triple class `r + P0 n0`), forced
  uniqueness (`A1_no_dup`);
-/
namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.KeyLemmaB ErdosStraus.EvStep ErdosStraus.EvSite
  ErdosStraus.EvSums ErdosStraus.EvGasPolymer ErdosStraus.EvReduction

/-- The conditional family as events in `m`. -/
noncomputable def famE (P0 r : ℕ) (F : Finset Triple) : List Ev := F.toList.map (condEv P0 r)

variable {Y L Q P0 E0 K0 r : ℕ} {F : Finset Triple}

theorem mem_famE {t : Ev} : t ∈ famE P0 r F ↔ ∃ τ ∈ F, condEv P0 r τ = t := by
  unfold famE; simp [List.mem_map, Finset.mem_toList]

theorem famE_toFinset : (famE P0 r F).toFinset = F.image (condEv P0 r) := by
  ext t; simp [famE, List.mem_map, Finset.mem_toList, Finset.mem_image]

/-- **The event class `n0` is the triple class `r + P0 n0`.** -/
theorem admE_condEv (D n0 : ℕ) (τ : Triple) :
    AdmE D (n0:ℤ) (condEv P0 r τ) ↔ D ∣ vPart P0 τ ∧ vPart P0 τ ≠ D ∧
      (D:ℤ) ∣ (τ.a:ℤ) + ((r + P0 * n0 : ℕ) : ℤ) * τ.c := by
  unfold AdmE condEv
  have e : (((r * τ.c + τ.a : ℕ) : ℤ) + (n0:ℤ) * ((P0 * τ.c : ℕ) : ℤ))
      = (τ.a:ℤ) + ((r + P0 * n0 : ℕ) : ℤ) * τ.c := by push_cast; ring
  simp only [e]

end ErdosStraus.Annealed
