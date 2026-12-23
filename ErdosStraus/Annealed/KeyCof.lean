module

public import ErdosStraus.KeyLemmaBox
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import ErdosStraus.Core

@[expose] public section
/-!
# Key Lemma 73.2(b) with the roughness of `u` replaced by a cofactor bound (step 1 of A″)

The admissibility `Adm0 Y Q L t` contains "`u_t` has no divisor in `[2,Q]`". Every lemma of
`KeyLemmaB`/`KeyLemmaBox`/`Lattice` used here is generic in `Q`, so at `Q = 1`, where the roughness
field is vacuous, `Adm0 Y 1 L t` is exactly "`Adm0` without roughness" (`adm0w_of`).

* `epsKL Y Q L D`: the bound `ε_D = 1/Q + (L+1)/(4Y²) + 16(L+1)/√D + (L+1)³/(2D) + (224+8(L+1)²)/Y`.
-/
namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus.KeyLemma ErdosStraus.KeyLemmaB

/-- `Adm0` at `Q = 1` has a vacuous roughness field: it is `Adm0` without roughness. -/
theorem adm0w_of {Y L : ℕ} (t : Triple) (hY : 1 ≤ Y) (ha : Y ≤ t.a) (hc : Y ≤ t.c) (had : t.a ≤ t.d)
    (hcd : t.c ≤ t.d) (hg : Nat.gcd t.a t.c = 1) (hu : t.u ≤ 2 ^ L) : Adm0 Y 1 L t :=
  ⟨hY, ha, hc, had, hcd, hg, hu, fun k h2 h1 => absurd (h2.trans h1) (by omega)⟩

end ErdosStraus.Annealed
