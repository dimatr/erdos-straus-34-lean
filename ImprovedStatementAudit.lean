import ErdosStraus.BoxA.Headline
import ErdosStraus.Barrier
/-!
# Statement audit for the headline statements

Theorem numbers refer to the paper *The exponent 3/4 for the exceptional sets of the equations
K/n = 1/x+1/y+1/z* (arXiv:2611.14167v2): Theorem 1.1 (`thm:main`), Remark E.8 (`rem:N0`), Theorem E.1 (`thm:A`), Corollary E.2 (`cor:ES`) and
Proposition 9.1 (`prop:barrier`).

Everything a statement below mentions is restated from Mathlib definitions only:
* `MyRep K n`: `K/n = 1/x + 1/y + 1/z` with positive integers `x, y, z`;
* `MyEK K N = #{2 ≤ n ≤ N : ¬ MyRep K n}`, equal to the project's `ErdosStraus.Uniform.EKu` by `rfl`;
* `MycU M = 1/(9.7 M^{1/4})`, equal to `ErdosStraus.Uniform.cU` by `rfl`;
* `MyMES h = max(2²⁰, ⌈2⁹⁷/h⌉)`, equal to `ErdosStraus.BoxA.MES` by `rfl`;
* `MyU`, `MyFam`, `MyQ`: the events, sets and sieve polynomial of Proposition 9.1.
A threshold `N ≥ 2^{2^m}` is written `2^m ≤ ⌊log₂ N⌋` (`Nat.log 2 N`), which is equivalent.
`#print axioms` lists the axioms of every result.
-/

open Classical in
/-- `#{2 ≤ n ≤ N : K/n ≠ 1/x + 1/y + 1/z for all positive integers x, y, z}`, Mathlib only. -/
noncomputable def MyEK (K N : ℕ) : ℕ := ((Finset.Icc 2 N).filter fun (n : ℕ) =>
  ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)).card

example : ErdosStraus.Uniform.EKu = MyEK := rfl

/-- `K/n = 1/x + 1/y + 1/z` with positive integers `x, y, z`, Mathlib only. -/
def MyRep (K n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

open Classical in
example (K N : ℕ) : MyEK K N = ((Finset.Icc 2 N).filter fun n => ¬ MyRep K n).card := rfl

/-- `cU M = 1/(9.7 M^{1/4})`, Mathlib only. -/
noncomputable def MycU (M : ℕ) : ℝ := 1 / (9.7 * (M : ℝ) ^ ((1 : ℝ) / 4))

example : ErdosStraus.Uniform.cU = MycU := rfl

/-- `M = max(2²⁰, ⌈2⁹⁷/h⌉)`, Mathlib only. -/
def MyMES (h : ℕ) : ℕ := max (2 ^ 20) ((2 ^ 97 + h - 1) / h)

example : ErdosStraus.BoxA.MES = MyMES := rfl

/-! ### Theorem E.1, Theorem 1.1, Corollary E.2 -/

open Classical in
/-- **Theorem E.1** (`thm:A`). For `K ≥ 4`, `h = ⌊log₂ N⌋ ≥ 4096` and an integer `M ≥ 2¹⁸ K` with `M h ≥ 2⁹⁷` and
`2⁵³ M ≤ h³`: `E_K(N) ≤ N exp(−(log N)^{3/4} / (9.7 M^{1/4}))`. -/
theorem main_bound_M (K : ℕ) (hK : 4 ≤ K) (M : ℕ) (hM : 2 ^ 18 * K ≤ M) (N : ℕ)
    (hn4 : 4096 ≤ Nat.log 2 N) (h97 : 2 ^ 97 ≤ M * Nat.log 2 N) (h53 : 2 ^ 53 * M ≤ (Nat.log 2 N) ^ 3) :
    ((MyEK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-MycU M * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  ErdosStraus.BoxA.erdos_straus_EK_M K hK M hM N hn4 h97 h53

open Classical in
/-- **Theorem 1.1** (`thm:main`), with `c = 1/220`, `B = 2⁷²`, `N₀ = 2^{2^77}`: for `N ≥ 2^{2^77}` and
`4 ≤ K ≤ (log N)³/2⁷²`, `E_K(N) ≤ N exp(−((log N)³/K)^{1/4}/220)`. -/
theorem main_bound (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 77 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 72 ≤ Real.log (N : ℝ) ^ 3) :
    ((MyEK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 220 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main K N hK hN hKB

open Classical in
/-- **Remark `rem:N0`**, the family behind Theorem 1.1: for `18 ≤ s ≤ 56`, `N ≥ 2^{2^{95−s}}` and
`4 ≤ K ≤ (log N)³/2^{54+s}`, `E_K(N) ≤ N exp(−((log N)³/K)^{1/4}/C)` whenever `9.7⁴ · 2^s ≤ C⁴`. -/
theorem main_bound_gen (K N s : ℕ) (C : ℝ) (hK : 4 ≤ K) (hs18 : 18 ≤ s) (hs : s ≤ 56)
    (hN : 2 ^ (95 - s) ≤ Nat.log 2 N) (hKB : (K : ℝ) * 2 ^ (54 + s) ≤ Real.log (N : ℝ) ^ 3)
    (hC : 0 < C) (hC4 : 9.7 ^ 4 * (2 : ℝ) ^ s ≤ C ^ 4) :
    ((MyEK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / C * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_gen K N s C hK hs18 hs hN hKB hC hC4

open Classical in
/-- Remark `rem:N0` at `N₀ = 2^{2^59}`: `c = 1/4970`, `B = 2⁹⁰`. -/
theorem main_bound_59 (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 90 ≤ Real.log (N : ℝ) ^ 3) :
    ((MyEK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 4970 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_59 K N hK hN hKB

open Classical in
/-- Remark `rem:N0` at `N₀ = 2^{2^39}`: `c = 1/159000`, `B = 2¹¹⁰`. -/
theorem main_bound_39 (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 39 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 110 ≤ Real.log (N : ℝ) ^ 3) :
    ((MyEK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 159000 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_39 K N hK hN hKB

open Classical in
/-- **Corollary E.2** (`cor:ES`): for `N ≥ 2^{2^59}`, `E_4(N) ≤ N exp(−(log N)^{3/4}/(9.7 M^{1/4}))` with
`M = max(2²⁰, ⌈2⁹⁷/⌊log₂ N⌋⌉)`. -/
theorem main_bound_ES (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    ((MyEK 4 N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-MycU (MyMES (Nat.log 2 N)) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  ErdosStraus.BoxA.cor_ES N hN

open Classical in
/-- **Corollary E.2**, the constant `9.7 M^{1/4} ≤ 7024` for `N ≥ 2^{2^59}`. -/
theorem main_bound_ES_59 (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    ((MyEK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 7024)) :=
  ErdosStraus.BoxA.cor_ES_59 N hN

open Classical in
/-- **Corollary E.2**, the constant `9.7 M^{1/4} ≤ 1477` for `N ≥ 2^{2^68}`. -/
theorem main_bound_ES_68 (N : ℕ) (hN : 2 ^ 68 ≤ Nat.log 2 N) :
    ((MyEK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 1477)) :=
  ErdosStraus.BoxA.cor_ES_68 N hN

open Classical in
/-- **Corollary E.2**, the constant `9.7 M^{1/4} ≤ 311` for `N ≥ 2^{2^77}`. -/
theorem main_bound_ES_77 (N : ℕ) (hN : 2 ^ 77 ≤ Nat.log 2 N) :
    ((MyEK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 311)) :=
  ErdosStraus.BoxA.cor_ES_77 N hN

/-! ### Proposition 9.1 of the paper (the barrier), Mathlib only

Independent events, one for each Type II triple `t = (a, c, d) ∈ s`, occurring with probability
`1/u_t`, `u_t = Kacd - 1`. A configuration is the set `S ⊆ s` of events that occur, with probability
`∏_{t∈S} p_t ∏_{t∈s∖S} (1 - p_t)`. `Q(S) = ∑_{T∈𝒯} λ_T ∏_{t∈T} 1[t ∈ S]`, where `𝒯` is the family of all
`T ⊆ s` with `∏_{t∈T} u_t ≤ ξ` and `λ` is arbitrary; `Q(∅) = 1`. -/

/-- `u_t = Kacd - 1` for the triple `t = (a, c, d)`. -/
noncomputable def MyU (K : ℕ) (t : ℕ × ℕ × ℕ) : ℝ := (K : ℝ) * ((t.1 : ℝ) * t.2.1 * t.2.2) - 1

example : ErdosStraus.Barrier.uII = MyU := rfl

/-- The sets `T ⊆ s` with `∏_{t∈T} u_t ≤ ξ`. -/
noncomputable def MyFam (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
  s.powerset.filter fun T => ∏ t ∈ T, MyU K t ≤ ξ

/-- `Q(S) = ∑_{T∈𝒯} λ_T ∏_{t∈T} 1[t ∈ S]`. -/
noncomputable def MyQ (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ)
    (S : Finset (ℕ × ℕ × ℕ)) : ℝ :=
  ∑ T ∈ MyFam K s ξ, lam T * ∏ t ∈ T, (if t ∈ S then (1 : ℝ) else 0)

example (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ) :
    MyQ K s ξ lam = ErdosStraus.Barrier.Qf (MyFam K s ξ) lam := rfl

/-- **Proposition 9.1**: `E[Q²] ≥ exp(-(4/3)(48/K)^{1/4}(log ξ)^{3/4})` when `K ≥ 4`, `K log ξ ≥ 48`. -/
theorem barrier_bound (K : ℕ) (hK : 4 ≤ K) (s : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ t ∈ s, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (ξ : ℝ) (hξ : 0 < ξ)
    (hKξ : 48 ≤ (K : ℝ) * Real.log ξ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ) (hQ : MyQ K s ξ lam ∅ = 1) :
    Real.exp (-(4 / 3 * (48 / (K : ℝ)) ^ ((1 : ℝ) / 4) * Real.log ξ ^ ((3 : ℝ) / 4))) ≤
      ∑ S ∈ s.powerset, ((∏ t ∈ S, 1 / MyU K t) * ∏ t ∈ s \ S, (1 - 1 / MyU K t)) *
        MyQ K s ξ lam S ^ 2 :=
  ErdosStraus.Barrier.barrier K hK s hs ξ hξ hKξ lam hQ


#print axioms main_bound_M
#print axioms main_bound
#print axioms main_bound_gen
#print axioms main_bound_59
#print axioms main_bound_39
#print axioms main_bound_ES
#print axioms main_bound_ES_59
#print axioms main_bound_ES_68
#print axioms main_bound_ES_77
#print axioms ErdosStraus.Barrier.barrier
#print axioms barrier_bound
