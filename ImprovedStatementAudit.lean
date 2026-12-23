module

public import Solution

@[expose] public section

/-!
# Statement audit for the headline statements

The headline statements are stated in `Challenge.lean` from Mathlib definitions only, and proved
verbatim in `Solution.lean`. Theorem numbers refer to the paper *The exponent 3/4 for the exceptional
sets of the equations K/n = 1/x+1/y+1/z* (arXiv:2611.14167v3): Theorem 1.1 (`thm:main`), Theorem 8.3
(`thm:A`), Remark D.5 (`rem:N0`), Corollary D.4 (`cor:ES`) and Proposition 9.1 (`prop:barrier`).

This file checks that the Mathlib-only definitions agree with the library's own by `rfl`:
* `ErdosStraus34.EK K N = #{2 ≤ n ≤ N : ¬ Representable K n}` is the library's `ErdosStraus.Uniform.EKu`;
* `ErdosStraus34.cU M = 1/(9.7 M^{1/4})` is `ErdosStraus.Uniform.cU`;
* `ErdosStraus34.MES h = max(2²⁰, ⌈2⁹⁷/h⌉)` is `ErdosStraus.BoxA.MES`;
* `ErdosStraus34.u`, `sieveWeight` are the events and the sieve polynomial `ErdosStraus.Barrier.uII`,
  `ErdosStraus.Barrier.Qf` of Proposition 9.1;
and lists the axioms of every headline result with `#print axioms`.
-/

example : ErdosStraus.Uniform.EKu = ErdosStraus34.EK := rfl
example : ErdosStraus.Uniform.cU = ErdosStraus34.cU := rfl
example : ErdosStraus.BoxA.MES = ErdosStraus34.MES := rfl
example : ErdosStraus.Barrier.uII = ErdosStraus34.u := rfl
example (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ) :
    ErdosStraus34.sieveWeight K s ξ lam
      = ErdosStraus.Barrier.Qf (ErdosStraus34.sieveFamily K s ξ) lam := rfl

#print axioms ErdosStraus34.thm_A
#print axioms ErdosStraus34.thm_main
#print axioms ErdosStraus34.thm_main_gen
#print axioms ErdosStraus34.thm_main_59
#print axioms ErdosStraus34.thm_main_39
#print axioms ErdosStraus34.cor_ES
#print axioms ErdosStraus34.cor_ES_59
#print axioms ErdosStraus34.cor_ES_68
#print axioms ErdosStraus34.cor_ES_77
#print axioms ErdosStraus34.barrier
