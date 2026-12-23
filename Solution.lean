module

public import ErdosStraus.BoxA.Headline
public import ErdosStraus.Barrier

@[expose] public section

/-!
# The exponent 3/4 for the exceptional sets of `K/n = 1/x + 1/y + 1/z`: proofs

The statements and definitions of `Challenge.lean`, verbatim, proved from the library `ErdosStraus`.

D. Trybushnyi, *The exponent 3/4 for the exceptional sets of the equations K/n = 1/x+1/y+1/z*,
arXiv:2611.14167v2. Theorem numbers refer to that version.

For an integer `K ≥ 4`, `E_K(N)` is the number of integers `2 ≤ n ≤ N` for which `K/n` is not a sum
`1/x + 1/y + 1/z` of three unit fractions with positive integers `x, y, z` (for `K = 4` this is the
Erdős–Straus problem). The statements below give

* Theorem 1.1: `E_K(N) ≤ N exp(-c ((log N)^3 / K)^{1/4})` with `c = 1/220` for `N ≥ 2^{2^77}`
  and `4 ≤ K ≤ (log N)^3 / 2^72`;
* Theorem E.1 (Theorem A), the explicit form behind it, and Remark E.8, the trade-off between the
  threshold `N₀`, the constant `c` and the range of `K`;
* Corollary E.2, the case `K = 4`;
* Proposition 9.1, the barrier: in the model where the Type II classes are independent events, no
  square-weight sieve of this kind beats the exponent 3/4.

Only Mathlib definitions are used. A threshold `N ≥ 2^{2^m}` is written `2^m ≤ Nat.log 2 N`
(`⌊log₂ N⌋ ≥ 2^m`), which is equivalent. `Real.log` is the natural logarithm.
-/

namespace ErdosStraus34

/-- `K/n = 1/x + 1/y + 1/z` for some positive integers `x, y, z`, the equation computed in `ℚ`. -/
def Representable (K n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (K : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

open Classical in
/-- The exceptional set count `E_K(N) = #{2 ≤ n ≤ N : K/n is not a sum of three unit fractions}`. -/
noncomputable def EK (K N : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter fun (n : ℕ) => ¬ Representable K n).card

/-- The constant `1/(9.7 M^{1/4})` of Theorem A. -/
noncomputable def cU (M : ℕ) : ℝ := 1 / (9.7 * (M : ℝ) ^ ((1 : ℝ) / 4))

/-- `max(2^20, ⌈2^97 / h⌉)`, the parameter `M` of Corollary E.2 (`h = ⌊log₂ N⌋`). -/
def MES (h : ℕ) : ℕ := max (2 ^ 20) ((2 ^ 97 + h - 1) / h)

/-! ### Theorem A, Theorem 1.1, Remark E.8, Corollary E.2 -/

/-- **Theorem E.1 (Theorem A).** Let `K ≥ 4`, `h = ⌊log₂ N⌋ ≥ 4096`, and let `M ≥ 2^18 K` be an
integer with `M h ≥ 2^97` and `2^53 M ≤ h^3`. Then
`E_K(N) ≤ N exp(-(log N)^{3/4} / (9.7 M^{1/4}))`. -/
theorem thm_A (K : ℕ) (hK : 4 ≤ K) (M : ℕ) (hM : 2 ^ 18 * K ≤ M) (N : ℕ)
    (hn4 : 4096 ≤ Nat.log 2 N) (h97 : 2 ^ 97 ≤ M * Nat.log 2 N)
    (h53 : 2 ^ 53 * M ≤ (Nat.log 2 N) ^ 3) :
    ((EK K N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-cU M * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  ErdosStraus.BoxA.erdos_straus_EK_M K hK M hM N hn4 h97 h53

/-- **Theorem 1.1**, with `c = 1/220`, `B = 2^72` and `N₀ = 2^{2^77}`: for `N ≥ 2^{2^77}` and
`4 ≤ K ≤ (log N)^3 / 2^72`, `E_K(N) ≤ N exp(-((log N)^3 / K)^{1/4} / 220)`. -/
theorem thm_main (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 77 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 72 ≤ Real.log (N : ℝ) ^ 3) :
    ((EK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 220 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main K N hK hN hKB

/-- **Remark E.8**, the family behind Theorem 1.1: for `18 ≤ s ≤ 56`, `N ≥ 2^{2^{95-s}}` and
`4 ≤ K ≤ (log N)^3 / 2^{54+s}`, `E_K(N) ≤ N exp(-((log N)^3 / K)^{1/4} / C)` for every `C > 0`
with `9.7^4 · 2^s ≤ C^4`. -/
theorem thm_main_gen (K N s : ℕ) (C : ℝ) (hK : 4 ≤ K) (hs18 : 18 ≤ s) (hs : s ≤ 56)
    (hN : 2 ^ (95 - s) ≤ Nat.log 2 N) (hKB : (K : ℝ) * 2 ^ (54 + s) ≤ Real.log (N : ℝ) ^ 3)
    (hC : 0 < C) (hC4 : 9.7 ^ 4 * (2 : ℝ) ^ s ≤ C ^ 4) :
    ((EK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / C * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_gen K N s C hK hs18 hs hN hKB hC hC4

/-- **Remark E.8** at `N₀ = 2^{2^59}`: `c = 1/4970` and `B = 2^90`. -/
theorem thm_main_59 (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 90 ≤ Real.log (N : ℝ) ^ 3) :
    ((EK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 4970 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_59 K N hK hN hKB

/-- **Remark E.8** at `N₀ = 2^{2^39}`: `c = 1/159000` and `B = 2^110`. -/
theorem thm_main_39 (K : ℕ) (hK : 4 ≤ K) (N : ℕ) (hN : 2 ^ 39 ≤ Nat.log 2 N)
    (hKB : (K : ℝ) * 2 ^ 110 ≤ Real.log (N : ℝ) ^ 3) :
    ((EK K N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-(1 / 159000 * (Real.log (N : ℝ) ^ 3 / K) ^ ((1 : ℝ) / 4))) :=
  ErdosStraus.BoxA.thm_main_39 K N hK hN hKB

/-- **Corollary E.2** (`K = 4`): for `N ≥ 2^{2^59}`,
`E_4(N) ≤ N exp(-(log N)^{3/4} / (9.7 M^{1/4}))` with `M = max(2^20, ⌈2^97 / ⌊log₂ N⌋⌉)`. -/
theorem cor_ES (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    ((EK 4 N : ℕ) : ℝ)
      ≤ (N : ℝ) * Real.exp (-cU (MES (Nat.log 2 N)) * Real.log (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  ErdosStraus.BoxA.cor_ES N hN

/-- **Corollary E.2**, numerically: `E_4(N) ≤ N exp(-(log N)^{3/4} / 7024)` for `N ≥ 2^{2^59}`. -/
theorem cor_ES_59 (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    ((EK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 7024)) :=
  ErdosStraus.BoxA.cor_ES_59 N hN

/-- **Corollary E.2**, numerically: `E_4(N) ≤ N exp(-(log N)^{3/4} / 1477)` for `N ≥ 2^{2^68}`. -/
theorem cor_ES_68 (N : ℕ) (hN : 2 ^ 68 ≤ Nat.log 2 N) :
    ((EK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 1477)) :=
  ErdosStraus.BoxA.cor_ES_68 N hN

/-- **Corollary E.2**, numerically: `E_4(N) ≤ N exp(-(log N)^{3/4} / 311)` for `N ≥ 2^{2^77}`. -/
theorem cor_ES_77 (N : ℕ) (hN : 2 ^ 77 ≤ Nat.log 2 N) :
    ((EK 4 N : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 4) / 311)) :=
  ErdosStraus.BoxA.cor_ES_77 N hN

/-! ### Proposition 9.1, the barrier

A finite set `s` of triples `t = (a, c, d)` of positive integers, with `u_t = Kacd - 1`. Independent
events `E_t`, `t ∈ s`, occur with probabilities `p_t = 1/u_t`. A configuration is the set `S ⊆ s` of
events that occur, which has probability `∏_{t ∈ S} p_t ∏_{t ∈ s \ S} (1 - p_t)`. A sieve weight is
`Ψ(S) = ∑_{T ∈ 𝒯} λ_T ∏_{t ∈ T} 1[t ∈ S]`, where `𝒯` is the family of the `T ⊆ s` with
`∏_{t ∈ T} u_t ≤ ξ` and the coefficients `λ_T` are arbitrary real numbers; the condition `Ψ(∅) = 1`
says that `Ψ = 1` on the event that no `E_t` occurs. -/

/-- `u_t = Kacd - 1` for the triple `t = (a, c, d)`, as a real number. -/
noncomputable def u (K : ℕ) (t : ℕ × ℕ × ℕ) : ℝ := (K : ℝ) * ((t.1 : ℝ) * t.2.1 * t.2.2) - 1

/-- The family `𝒯` of the sets `T ⊆ s` with `∏_{t ∈ T} u_t ≤ ξ`. -/
noncomputable def sieveFamily (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ) :
    Finset (Finset (ℕ × ℕ × ℕ)) :=
  s.powerset.filter fun T => ∏ t ∈ T, u K t ≤ ξ

/-- The sieve weight `Ψ(S) = ∑_{T ∈ 𝒯} λ_T ∏_{t ∈ T} 1[t ∈ S]` at the configuration `S`. -/
noncomputable def sieveWeight (K : ℕ) (s : Finset (ℕ × ℕ × ℕ)) (ξ : ℝ)
    (lam : Finset (ℕ × ℕ × ℕ) → ℝ) (S : Finset (ℕ × ℕ × ℕ)) : ℝ :=
  ∑ T ∈ sieveFamily K s ξ, lam T * ∏ t ∈ T, (if t ∈ S then (1 : ℝ) else 0)

/-- **Proposition 9.1** (the barrier). If `K ≥ 4`, `ξ > 0`, `K log ξ ≥ 48` and `Ψ(∅) = 1`, then
`E[Ψ²] ≥ exp(-(4/3)(48/K)^{1/4} (log ξ)^{3/4})`, the expectation being the sum over all
configurations `S ⊆ s` of their probability times `Ψ(S)²`. -/
theorem barrier (K : ℕ) (hK : 4 ≤ K) (s : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ t ∈ s, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (ξ : ℝ) (hξ : 0 < ξ)
    (hKξ : 48 ≤ (K : ℝ) * Real.log ξ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ)
    (hΨ : sieveWeight K s ξ lam ∅ = 1) :
    Real.exp (-(4 / 3 * (48 / (K : ℝ)) ^ ((1 : ℝ) / 4) * Real.log ξ ^ ((3 : ℝ) / 4))) ≤
      ∑ S ∈ s.powerset, ((∏ t ∈ S, 1 / u K t) * ∏ t ∈ s \ S, (1 - 1 / u K t)) *
        sieveWeight K s ξ lam S ^ 2 :=
  ErdosStraus.Barrier.barrier K hK s hs ξ hξ hKξ lam hΨ

end ErdosStraus34
