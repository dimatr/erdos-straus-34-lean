module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# A barrier for square sieve weights (Proposition 9.1 of the paper)

Independent events indexed by a finite set `s`, with probabilities `p t`.  A configuration is the
set `S ⊆ s` of events that occur; it has probability `cfg s p S`.  A square sieve weight is `Q²`,
where `Q` is a linear combination of the products `∏_{t ∈ T} 1[t ∈ S]` over a downward-closed
family `𝒯` of sets `T`.

* `christoffel`: if `Q = 1` where no event occurs, then `1 ≤ E[Q²] · ∑_{T ∈ 𝒯} ∏_{t ∈ T} p/(1-p)`.
* `rankin`: if `∏_{t∈T} u t ≤ ξ` on `𝒯`, then `∑_{T∈𝒯} ∏ g ≤ ξ^σ exp(∑_t g t (u t)^(-σ))`.
* `typeII_sum_le`: for Type II events (`u = Kacd - 1`, `g = 1/(u-1)`),
  `∑_t g t (u t)^(-σ) ≤ 16/(K σ³)` for `0 < σ ≤ 1`.
* `barrier`: for independent Type II events with `P(E_t) = 1/u_t`, and `Q` spanned by the
  products over sets of total modulus at most `ξ` with `Q = 1` where no event occurs,
  `E[Q²] ≥ exp(-(4/3)(48/K)^(1/4)(log ξ)^(3/4))` once `K log ξ ≥ 48`.
-/

open Finset Real

namespace ErdosStraus.Barrier

section General

variable {ι : Type*} [DecidableEq ι]

/-- Probability of the configuration `S` (the events that occur) for independent events. -/
noncomputable def cfg (s : Finset ι) (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ t ∈ S, p t) * ∏ t ∈ s \ S, (1 - p t)

/-- Expectation over configurations. -/
noncomputable def E (s : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ s.powerset, cfg s p S * f S

/-- Indicator that event `t` occurs in configuration `S`. -/
def ind (S : Finset ι) (t : ι) : ℝ := if t ∈ S then 1 else 0

/-- The sieve polynomial `Q(S) = ∑_{T ∈ 𝒯} λ_T ∏_{t ∈ T} 1[t ∈ S]`. -/
def Qf (𝒯 : Finset (Finset ι)) (lam : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ 𝒯, lam T * ∏ t ∈ T, ind S t

/-- The centred products `ψ_U(S) = ∏_{t ∈ U} (1[t ∈ S] - p t)`. -/
def psi (p : ι → ℝ) (U S : Finset ι) : ℝ := ∏ t ∈ U, (ind S t - p t)

lemma prod_ite_of_subset {S s : Finset ι} (hS : S ⊆ s) (A B : ι → ℝ) :
    ∏ t ∈ s, (if t ∈ S then A t else B t) = (∏ t ∈ S, A t) * ∏ t ∈ s \ S, B t := by
  rw [← prod_sdiff hS, mul_comm]
  congr 1
  · exact prod_congr rfl fun t ht => if_pos ht
  · exact prod_congr rfl fun t ht => if_neg (mem_sdiff.1 ht).2

/-- Expectation of a product-form function factorises. -/
lemma E_prod (s : Finset ι) (p : ι → ℝ) (A B : ι → ℝ) :
    E s p (fun S => ∏ t ∈ s, (if t ∈ S then A t else B t)) =
      ∏ t ∈ s, (p t * A t + (1 - p t) * B t) := by
  rw [prod_add, E]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_ite_of_subset (mem_powerset.1 hS), cfg, prod_mul_distrib, prod_mul_distrib]
  ring

lemma psi_mul_psi_eq {s U V : Finset ι} (hU : U ⊆ s) (hV : V ⊆ s) (p : ι → ℝ) (S : Finset ι) :
    psi p U S * psi p V S =
      ∏ t ∈ s, (if t ∈ S then
          (if t ∈ U then 1 - p t else 1) * (if t ∈ V then 1 - p t else 1)
        else (if t ∈ U then -p t else 1) * (if t ∈ V then -p t else 1)) := by
  have key : ∀ W ⊆ s, psi p W S = ∏ t ∈ s, (if t ∈ W then ind S t - p t else 1) := by
    intro W hW
    rw [psi, ← prod_sdiff hW]
    rw [prod_congr rfl (fun t ht => if_neg (mem_sdiff.1 ht).2),
      prod_congr rfl (fun t ht => if_pos ht)]
    simp
  rw [key U hU, key V hV, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  by_cases hS : t ∈ S <;> by_cases hU' : t ∈ U <;> by_cases hV' : t ∈ V <;>
    simp [hS, hU', hV', ind]

/-- Orthogonality of the centred products. -/
lemma E_psi_psi {s U V : Finset ι} (hU : U ⊆ s) (hV : V ⊆ s) (p : ι → ℝ) :
    E s p (fun S => psi p U S * psi p V S) =
      if U = V then ∏ t ∈ U, (p t * (1 - p t)) else 0 := by
  have h := E_prod s p (fun t => (if t ∈ U then 1 - p t else 1) * (if t ∈ V then 1 - p t else 1))
    (fun t => (if t ∈ U then -p t else 1) * (if t ∈ V then -p t else 1))
  have hfun : (fun S => psi p U S * psi p V S) = (fun S => ∏ t ∈ s, (if t ∈ S then
      (if t ∈ U then 1 - p t else 1) * (if t ∈ V then 1 - p t else 1)
      else (if t ∈ U then -p t else 1) * (if t ∈ V then -p t else 1))) := by
    funext S; exact psi_mul_psi_eq hU hV p S
  rw [hfun, h]
  split_ifs with hUV
  · subst hUV
    rw [← prod_sdiff hU]
    rw [prod_congr rfl (fun t ht => by
      have : t ∉ U := (mem_sdiff.1 ht).2
      simp [this] : ∀ t ∈ s \ U, _ = (1 : ℝ))]
    rw [prod_const_one, one_mul]
    refine prod_congr rfl fun t ht => ?_
    simp [ht]; ring
  · have : ∃ t, (t ∈ U ∧ t ∉ V) ∨ (t ∉ U ∧ t ∈ V) := by
      by_contra hne
      push_neg at hne
      apply hUV
      ext t
      constructor
      · intro h; exact (hne t).1 h
      · intro h; by_contra h'; exact (hne t).2 h' h
    obtain ⟨t, ht⟩ := this
    apply prod_eq_zero (i := t)
    · rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hU h1
      · exact hV h2
    · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> ring

lemma E_sum {I : Type*} (s : Finset ι) (p : ι → ℝ) (J : Finset I) (f : I → Finset ι → ℝ) :
    E s p (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, E s p (f i) := by
  unfold E
  simp_rw [mul_sum]
  exact sum_comm

lemma E_const_mul (s : Finset ι) (p : ι → ℝ) (c : ℝ) (f : Finset ι → ℝ) :
    E s p (fun S => c * f S) = c * E s p f := by
  unfold E
  rw [mul_sum]
  refine sum_congr rfl fun S _ => by ring

lemma indprod_expand (p : ι → ℝ) (T S : Finset ι) :
    ∏ t ∈ T, ind S t = ∑ U ∈ T.powerset, psi p U S * ∏ t ∈ T \ U, p t := by
  have h : ∀ t, ind S t = (ind S t - p t) + p t := fun t => by ring
  calc ∏ t ∈ T, ind S t = ∏ t ∈ T, ((ind S t - p t) + p t) := prod_congr rfl fun t _ => h t
    _ = _ := by rw [prod_add]; rfl

/-- Coefficients of `Q` in the centred basis. -/
noncomputable def dcoef (𝒯 : Finset (Finset ι)) (lam : Finset ι → ℝ) (p : ι → ℝ)
    (U : Finset ι) : ℝ :=
  ∑ T ∈ 𝒯.filter (fun T => U ⊆ T), lam T * ∏ t ∈ T \ U, p t

lemma Qf_expand (𝒯 : Finset (Finset ι)) (hdown : ∀ T ∈ 𝒯, ∀ U ⊆ T, U ∈ 𝒯)
    (lam : Finset ι → ℝ) (p : ι → ℝ) (S : Finset ι) :
    Qf 𝒯 lam S = ∑ U ∈ 𝒯, dcoef 𝒯 lam p U * psi p U S := by
  unfold Qf dcoef
  simp_rw [indprod_expand p, mul_sum, sum_mul]
  rw [sum_comm' (t' := 𝒯) (s' := fun U => 𝒯.filter (fun T => U ⊆ T))]
  · refine sum_congr rfl fun U _ => sum_congr rfl fun T _ => by ring
  · intro T U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hT, hUT⟩; exact ⟨⟨hT, hUT⟩, hdown T hT U hUT⟩
    · rintro ⟨⟨hT, hUT⟩, _⟩; exact ⟨hT, hUT⟩

lemma E_Q_sq (s : Finset ι) (p : ι → ℝ) (𝒯 : Finset (Finset ι)) (h𝒯 : ∀ T ∈ 𝒯, T ⊆ s)
    (hdown : ∀ T ∈ 𝒯, ∀ U ⊆ T, U ∈ 𝒯) (lam : Finset ι → ℝ) :
    E s p (fun S => Qf 𝒯 lam S ^ 2) =
      ∑ U ∈ 𝒯, dcoef 𝒯 lam p U ^ 2 * ∏ t ∈ U, (p t * (1 - p t)) := by
  have hsq : (fun S => Qf 𝒯 lam S ^ 2) = fun S => ∑ U ∈ 𝒯, ∑ V ∈ 𝒯,
      (dcoef 𝒯 lam p U * dcoef 𝒯 lam p V) * (psi p U S * psi p V S) := by
    funext S
    rw [Qf_expand 𝒯 hdown lam p S, sq, sum_mul_sum]
    refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => by ring
  rw [hsq, E_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [E_sum]
  simp_rw [E_const_mul]
  rw [sum_congr rfl (fun V hV => by rw [E_psi_psi (h𝒯 U hU) (h𝒯 V hV) p])]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq 𝒯 U, if_pos hU]
  ring

/-- **Christoffel bound.** A square sieve weight with `Q = 1` where no event occurs has
`1 ≤ E[Q²] · ∑_{T ∈ 𝒯} ∏_{t ∈ T} p/(1-p)`. -/
theorem christoffel (s : Finset ι) (p : ι → ℝ) (hp : ∀ t ∈ s, 0 < p t ∧ p t < 1)
    (𝒯 : Finset (Finset ι)) (h𝒯 : ∀ T ∈ 𝒯, T ⊆ s) (hdown : ∀ T ∈ 𝒯, ∀ U ⊆ T, U ∈ 𝒯)
    (lam : Finset ι → ℝ) (hQ : Qf 𝒯 lam ∅ = 1) :
    1 ≤ E s p (fun S => Qf 𝒯 lam S ^ 2) * ∑ T ∈ 𝒯, ∏ t ∈ T, (p t / (1 - p t)) := by
  set a : Finset ι → ℝ := fun U => psi p U ∅ with ha
  set w : Finset ι → ℝ := fun U => ∏ t ∈ U, (p t * (1 - p t)) with hw
  have hpos : ∀ U ∈ 𝒯, 0 < w U := fun U hU =>
    prod_pos fun t ht => mul_pos (hp t (h𝒯 U hU ht)).1 (by linarith [(hp t (h𝒯 U hU ht)).2])
  have ha0 : ∀ U ∈ 𝒯, a U ≠ 0 := fun U hU => by
    simp only [ha, psi, ind, notMem_empty, if_false, zero_sub]
    exact prod_ne_zero_iff.2 fun t ht => neg_ne_zero.2 (hp t (h𝒯 U hU ht)).1.ne'
  have hratio : ∀ U ∈ 𝒯, a U ^ 2 / w U = ∏ t ∈ U, (p t / (1 - p t)) := by
    intro U hU
    simp only [ha, hw, psi, ind, notMem_empty, if_false, zero_sub]
    rw [← prod_pow, ← prod_div_distrib]
    refine prod_congr rfl fun t ht => ?_
    have h1 := (hp t (h𝒯 U hU ht)).1
    have h2 : (1 - p t) ≠ 0 := by linarith [(hp t (h𝒯 U hU ht)).2]
    field_simp
  have hQ0 : ∑ U ∈ 𝒯, dcoef 𝒯 lam p U * a U = 1 := by
    rw [← hQ, Qf_expand 𝒯 hdown lam p ∅]
  have hG : 0 < ∑ U ∈ 𝒯, a U ^ 2 / w U := by
    have hne : 𝒯.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, Qf, sum_empty] at hQ
      exact zero_ne_one hQ
    exact sum_pos (fun U hU => div_pos (sq_pos_of_ne_zero (ha0 U hU)) (hpos U hU)) hne
  have titu := sq_sum_div_le_sum_sq_div 𝒯 (fun U => dcoef 𝒯 lam p U * a U)
    (g := fun U => a U ^ 2 / w U) (fun U hU => div_pos (sq_pos_of_ne_zero (ha0 U hU)) (hpos U hU))
  rw [hQ0, one_pow] at titu
  have hrhs : ∑ U ∈ 𝒯, (dcoef 𝒯 lam p U * a U) ^ 2 / (a U ^ 2 / w U) =
      E s p (fun S => Qf 𝒯 lam S ^ 2) := by
    rw [E_Q_sq s p 𝒯 h𝒯 hdown lam]
    refine sum_congr rfl fun U hU => ?_
    have := ha0 U hU
    have := (hpos U hU).ne'
    field_simp
    ring
  rw [hrhs] at titu
  rw [sum_congr rfl hratio] at hG titu
  rwa [div_le_iff₀ hG] at titu

end General

section Rankin

/-- **Rankin's trick.** If `∏_{t∈T} u_t ≤ ξ` for every `T ∈ 𝒯`, then for `σ ≥ 0`,
`∑_{T∈𝒯} ∏_{t∈T} g_t ≤ ξ^σ exp(∑_t g_t u_t^(-σ))`. -/
theorem rankin {κ : Type*} (s : Finset κ) (u g : κ → ℝ) (hu : ∀ t ∈ s, 1 ≤ u t)
    (hg : ∀ t ∈ s, 0 ≤ g t) (𝒯 : Finset (Finset κ)) (h𝒯 : ∀ T ∈ 𝒯, T ⊆ s) (ξ : ℝ)
    (hξ : 0 ≤ ξ) (hT : ∀ T ∈ 𝒯, ∏ t ∈ T, u t ≤ ξ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∑ T ∈ 𝒯, ∏ t ∈ T, g t ≤ ξ ^ σ * exp (∑ t ∈ s, g t * u t ^ (-σ)) := by
  have hstep : ∀ T ∈ 𝒯, ∏ t ∈ T, g t ≤ ξ ^ σ * ∏ t ∈ T, (g t * u t ^ (-σ)) := by
    intro T hT'
    have hTs := h𝒯 T hT'
    have hP1 : 1 ≤ ∏ t ∈ T, u t := by
      have := prod_le_prod₀ (s := T) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
        (fun t ht => hu t (hTs ht))
      simpa using this
    have hP0 : 0 < ∏ t ∈ T, u t := by linarith
    have hg0 : 0 ≤ ∏ t ∈ T, g t := prod_nonneg fun t ht => hg t (hTs ht)
    rw [prod_mul_distrib, Real.finsetProd_rpow T u (fun t ht => by linarith [hu t (hTs ht)]),
      rpow_neg hP0.le]
    have hPs : 0 < (∏ t ∈ T, u t) ^ σ := rpow_pos_of_pos hP0 σ
    have hle : (∏ t ∈ T, u t) ^ σ ≤ ξ ^ σ := rpow_le_rpow hP0.le (hT T hT') hσ
    have h1 : 1 ≤ ξ ^ σ * ((∏ t ∈ T, u t) ^ σ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hPs]; exact hle
    nlinarith
  have hx0 : ∀ t ∈ s, 0 ≤ g t * u t ^ (-σ) := fun t ht =>
    mul_nonneg (hg t ht) (rpow_nonneg (by linarith [hu t ht]) _)
  calc ∑ T ∈ 𝒯, ∏ t ∈ T, g t ≤ ∑ T ∈ 𝒯, ξ ^ σ * ∏ t ∈ T, (g t * u t ^ (-σ)) :=
        sum_le_sum hstep
    _ = ξ ^ σ * ∑ T ∈ 𝒯, ∏ t ∈ T, (g t * u t ^ (-σ)) := by rw [mul_sum]
    _ ≤ ξ ^ σ * ∑ T ∈ s.powerset, ∏ t ∈ T, (g t * u t ^ (-σ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
            (fun T hT' => mem_powerset.2 (h𝒯 T hT')) fun T hT' _ =>
              prod_nonneg fun t ht => hx0 t (mem_powerset.1 hT' ht)) (rpow_nonneg hξ σ)
    _ = ξ ^ σ * ∏ t ∈ s, (1 + g t * u t ^ (-σ)) := by rw [prod_one_add]
    _ ≤ ξ ^ σ * ∏ t ∈ s, exp (g t * u t ^ (-σ)) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun t ht => by linarith [hx0 t ht])
          fun t _ => by linarith [add_one_le_exp (g t * u t ^ (-σ))]) (rpow_nonneg hξ σ)
    _ = ξ ^ σ * exp (∑ t ∈ s, g t * u t ^ (-σ)) := by rw [exp_sum]

end Rankin

section TypeII

/-- Telescoping step: `1/((x+1)(x+1)^σ) ≤ (x^(-σ) - (x+1)^(-σ))/σ` for `x ≥ 1`, `0 < σ ≤ 1`. -/
lemma tele_step (x σ : ℝ) (hx : 1 ≤ x) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    1 / ((x + 1) * (x + 1) ^ σ) ≤ (1 / x ^ σ - 1 / (x + 1) ^ σ) / σ := by
  have hz : 0 < x + 1 := by linarith
  have hA : 0 < x ^ σ := rpow_pos_of_pos (by linarith) σ
  have hB : 0 < (x + 1) ^ σ := rpow_pos_of_pos hz σ
  have hbern := rpow_one_add_le_one_add_mul_self (s := -1 / (x + 1))
    (by rw [neg_div, neg_le_neg_iff, div_le_one hz]; linarith) hσ.le hσ1
  have heq : 1 + -1 / (x + 1) = x / (x + 1) := by field_simp <;> ring
  rw [heq, div_rpow (by linarith) hz.le] at hbern
  -- hbern : x^σ / (x+1)^σ ≤ 1 + σ * (-1/(x+1))
  set A := x ^ σ
  set B := (x + 1) ^ σ
  have h1 : A * (x + 1) ≤ B * (x + 1) - σ * B := by
    rw [div_le_iff₀ hB] at hbern
    have : (1 + σ * (-1 / (x + 1))) * B * (x + 1) = B * (x + 1) - σ * B := by
      field_simp <;> ring
    nlinarith
  have hAB : A ≤ B := by nlinarith
  rw [le_div_iff₀ hσ, div_sub_div _ _ hA.ne' hB.ne', div_mul_eq_mul_div, div_le_div_iff₀
    (by positivity) (by positivity)]
  have h2 : σ * A ≤ (B - A) * (x + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hB.le]

lemma harmonic_sigma_aux (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (M : ℕ) :
    ∑ n ∈ Icc 1 (M + 1), 1 / ((n : ℝ) * (n : ℝ) ^ σ) ≤
      1 + (1 - 1 / ((M + 1 : ℕ) : ℝ) ^ σ) / σ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := tele_step ((M + 1 : ℕ) : ℝ) σ (by norm_num) hσ hσ1
    push_cast at this ih ⊢
    have e : (1 - 1 / ((M:ℝ) + 1 + 1) ^ σ) / σ =
        (1 - 1 / ((M:ℝ) + 1) ^ σ) / σ + (1 / ((M:ℝ) + 1) ^ σ - 1 / ((M:ℝ) + 1 + 1) ^ σ) / σ := by
      field_simp <;> ring
    rw [e]
    linarith

/-- `∑_{n=1}^{M} n^{-1-σ} ≤ 2/σ` for `0 < σ ≤ 1`. -/
lemma harmonic_sigma_le (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (M : ℕ) :
    ∑ n ∈ Icc 1 M, 1 / ((n : ℝ) * (n : ℝ) ^ σ) ≤ 2 / σ := by
  rcases M with _ | M
  · simp; positivity
  · refine (harmonic_sigma_aux σ hσ hσ1 M).trans ?_
    have h0 : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) ^ σ := by positivity
    have : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ]; linarith
    have h3 : (1 - 1 / ((M + 1 : ℕ) : ℝ) ^ σ) / σ ≤ 1 / σ :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    have e : 2 / σ = 1 / σ + 1 / σ := by ring
    linarith

/-- The modulus `u = Kacd - 1` of the Type II class of the triple `t = (a, c, d)`. -/
noncomputable def uII (K : ℕ) (t : ℕ × ℕ × ℕ) : ℝ := (K : ℝ) * ((t.1 : ℝ) * t.2.1 * t.2.2) - 1

lemma typeII_term (K : ℝ) (hK : 4 ≤ K) (m : ℝ) (hm : 1 ≤ m) (σ : ℝ) (hσ : 0 ≤ σ) :
    1 / (K * m - 1 - 1) * (K * m - 1) ^ (-σ) ≤ 2 / K * (1 / (m * m ^ σ)) := by
  have hKm : 4 ≤ K * m := by nlinarith
  have hu : m ≤ K * m - 1 := by nlinarith
  have hm0 : 0 < m := by linarith
  have hmσ : 0 < m ^ σ := rpow_pos_of_pos hm0 σ
  have hle : m ^ σ ≤ (K * m - 1) ^ σ := rpow_le_rpow hm0.le hu hσ
  rw [rpow_neg (by linarith)]
  have h1 : 1 / (K * m - 1 - 1) ≤ 2 / (K * m) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h2 : ((K * m - 1) ^ σ)⁻¹ ≤ (m ^ σ)⁻¹ := inv_anti₀ hmσ hle
  have e : 2 / K * (1 / (m * m ^ σ)) = 2 / (K * m) * (m ^ σ)⁻¹ := by
    field_simp <;> ring
  rw [e]
  exact mul_le_mul h1 h2 (inv_nonneg.2 (rpow_nonneg (by linarith) σ)) (by positivity)

/-- **Type II sum.** For `K ≥ 4` and `0 < σ ≤ 1`, any finite set of Type II triples has
`∑_t g_t u_t^(-σ) ≤ 16/(K σ³)`, where `u_t = Kacd - 1` and `g_t = 1/(u_t - 1)`. -/
theorem typeII_sum_le (K : ℕ) (hK : 4 ≤ K) (s : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ t ∈ s, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∑ t ∈ s, 1 / (uII K t - 1) * uII K t ^ (-σ) ≤ 16 / (K * σ ^ 3) := by
  set f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * (n : ℝ) ^ σ) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  set M := s.sup (fun t => t.1 ⊔ t.2.1 ⊔ t.2.2) with hM
  set box := Icc 1 M ×ˢ (Icc 1 M ×ˢ Icc 1 M) with hbox
  have hsub : s ⊆ box := by
    intro t ht
    have hle : t.1 ⊔ t.2.1 ⊔ t.2.2 ≤ M := le_sup (f := fun t => t.1 ⊔ t.2.1 ⊔ t.2.2) ht
    obtain ⟨h1, h2, h3⟩ := hs t ht
    simp only [hbox, mem_product, mem_Icc]
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩⟩ <;> omega
  have hterm : ∀ t ∈ s, 1 / (uII K t - 1) * uII K t ^ (-σ) ≤
      2 / K * (f t.1 * f t.2.1 * f t.2.2) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hs t ht
    have r1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast h1
    have r2 : (1 : ℝ) ≤ t.2.1 := by exact_mod_cast h2
    have r3 : (1 : ℝ) ≤ t.2.2 := by exact_mod_cast h3
    have hm : (1 : ℝ) ≤ (t.1 : ℝ) * t.2.1 * t.2.2 := by
      have := mul_le_mul r1 r2 zero_le_one (by linarith)
      have := mul_le_mul this r3 zero_le_one (by positivity)
      simpa using this
    have := typeII_term K hK' _ hm σ hσ.le
    have hfm : 1 / (((t.1 : ℝ) * t.2.1 * t.2.2) * ((t.1 : ℝ) * t.2.1 * t.2.2) ^ σ) =
        f t.1 * f t.2.1 * f t.2.2 := by
      simp only [hf]
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity)]
      field_simp <;> ring
    rw [hfm] at this
    simpa [uII] using this
  calc ∑ t ∈ s, 1 / (uII K t - 1) * uII K t ^ (-σ)
      ≤ ∑ t ∈ s, 2 / K * (f t.1 * f t.2.1 * f t.2.2) := sum_le_sum hterm
    _ ≤ ∑ t ∈ box, 2 / K * (f t.1 * f t.2.1 * f t.2.2) :=
        sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by
          have := hf0 t.1; have := hf0 t.2.1; have := hf0 t.2.2; positivity
    _ = 2 / K * (∑ n ∈ Icc 1 M, f n) ^ 3 := by
        rw [← mul_sum, hbox, sum_product]
        congr 1
        simp_rw [sum_product]
        rw [pow_succ, pow_two, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
    _ ≤ 2 / K * (2 / σ) ^ 3 := by
        gcongr
        · exact sum_nonneg fun n _ => hf0 n
        · exact harmonic_sigma_le σ hσ hσ1 M
    _ = 16 / (K * σ ^ 3) := by field_simp <;> ring

lemma one_le_prod_of_one_le' {κ : Type*} (T : Finset κ) (f : κ → ℝ) (h : ∀ t ∈ T, 1 ≤ f t) :
    1 ≤ ∏ t ∈ T, f t := by
  have := prod_le_prod₀ (s := T) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) h
  simpa using this

lemma three_le_uII (K : ℕ) (hK : 4 ≤ K) (t : ℕ × ℕ × ℕ)
    (ht : 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) : 3 ≤ uII K t := by
  obtain ⟨h1, h2, h3⟩ := ht
  have : 4 ≤ K * (t.1 * t.2.1 * t.2.2) := by
    have : 1 ≤ t.1 * t.2.1 * t.2.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have : (4 : ℝ) ≤ (K : ℝ) * ((t.1 : ℝ) * t.2.1 * t.2.2) := by exact_mod_cast this
  unfold uII; linarith

/-- **Barrier (Proposition 9.1).** Independent events, one for each Type II triple `t ∈ s`, with
`P(E_t) = 1/u_t`, `u_t = Kacd - 1`.  If `Q` is any linear combination of the products
`∏_{t∈T} 1[E_t]` over the sets `T ⊆ s` with `∏_{t∈T} u_t ≤ ξ`, and `Q = 1` where no event occurs,
then `E[Q²] ≥ exp(-(4/3)(48/K)^(1/4)(log ξ)^(3/4))`, provided `K log ξ ≥ 48`. -/
theorem barrier (K : ℕ) (hK : 4 ≤ K) (s : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ t ∈ s, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (ξ : ℝ) (hξ : 0 < ξ)
    (hKξ : 48 ≤ K * log ξ) (lam : Finset (ℕ × ℕ × ℕ) → ℝ)
    (hQ : Qf (s.powerset.filter fun T => ∏ t ∈ T, uII K t ≤ ξ) lam ∅ = 1) :
    exp (-(4 / 3 * (48 / K) ^ (1 / 4 : ℝ) * log ξ ^ (3 / 4 : ℝ))) ≤
      E s (fun t => 1 / uII K t)
        (fun S => Qf (s.powerset.filter fun T => ∏ t ∈ T, uII K t ≤ ξ) lam S ^ 2) := by
  set u := uII K with hu_def
  set 𝒯 := s.powerset.filter fun T => ∏ t ∈ T, u t ≤ ξ with h𝒯_def
  set L := log ξ with hL_def
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 0 < L := by nlinarith
  have hξ1 : 1 ≤ ξ := by
    by_contra h; push_neg at h; linarith [log_nonpos hξ.le h.le]
  have hu3 : ∀ t ∈ s, 3 ≤ u t := fun t ht => three_le_uII K hK t (hs t ht)
  have h𝒯 : ∀ T ∈ 𝒯, T ⊆ s := fun T hT => mem_powerset.1 (mem_filter.1 hT).1
  have hdown : ∀ T ∈ 𝒯, ∀ U ⊆ T, U ∈ 𝒯 := by
    intro T hT U hUT
    obtain ⟨hTs, hTξ⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨mem_powerset.2 (hUT.trans (mem_powerset.1 hTs)), ?_⟩
    have h1 : 1 ≤ ∏ t ∈ T \ U, u t := one_le_prod_of_one_le' _ _ fun t ht =>
      by linarith [hu3 t (mem_powerset.1 hTs (mem_sdiff.1 ht).1)]
    have h0 : 0 ≤ ∏ t ∈ U, u t := prod_nonneg fun t ht =>
      by linarith [hu3 t (mem_powerset.1 hTs (hUT ht))]
    rw [← prod_sdiff hUT] at hTξ
    nlinarith
  have hp : ∀ t ∈ s, 0 < 1 / u t ∧ 1 / u t < 1 := fun t ht => by
    have := hu3 t ht
    exact ⟨div_pos one_pos (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
  have hC := christoffel s (fun t => 1 / u t) hp 𝒯 h𝒯 hdown lam hQ
  -- G in terms of g = 1/(u-1)
  have hG : ∑ T ∈ 𝒯, ∏ t ∈ T, (1 / u t / (1 - 1 / u t)) = ∑ T ∈ 𝒯, ∏ t ∈ T, (1 / (u t - 1)) := by
    refine sum_congr rfl fun T hT => prod_congr rfl fun t ht => ?_
    have := hu3 t (h𝒯 T hT ht)
    have h1 : u t ≠ 0 := by linarith
    have h2 : u t - 1 ≠ 0 := by linarith
    field_simp
  rw [hG] at hC
  set G := ∑ T ∈ 𝒯, ∏ t ∈ T, (1 / (u t - 1)) with hG_def
  have hemp : (∅ : Finset (ℕ × ℕ × ℕ)) ∈ 𝒯 :=
    mem_filter.2 ⟨empty_mem_powerset s, by rw [prod_empty]; exact hξ1⟩
  have hGpos : 0 < G := by
    have hnn : ∀ T ∈ 𝒯, 0 ≤ ∏ t ∈ T, (1 / (u t - 1)) := fun T hT =>
      prod_nonneg fun t ht => by have := hu3 t (h𝒯 T hT ht); exact div_nonneg zero_le_one (by linarith)
    have := single_le_sum hnn hemp
    rw [prod_empty] at this
    linarith
  -- the choice of σ
  set σ := (48 / (K * L)) ^ (1 / 4 : ℝ) with hσ_def
  have hx0 : 0 < 48 / (K * L) := by positivity
  have hσ0 : 0 < σ := rpow_pos_of_pos hx0 _
  have hσ1 : σ ≤ 1 := rpow_le_one hx0.le (by rw [div_le_one (by positivity)]; exact hKξ)
    (by norm_num)
  have hσ4 : σ ^ 4 = 48 / (K * L) := by
    rw [hσ_def, ← rpow_natCast, ← rpow_mul hx0.le]; norm_num
  have hR := rankin s u (fun t => 1 / (u t - 1)) (fun t ht => by linarith [hu3 t ht])
    (fun t ht => by have := hu3 t ht; exact div_nonneg zero_le_one (by linarith)) 𝒯 h𝒯 ξ hξ.le
    (fun T hT => (mem_filter.1 hT).2) σ hσ0.le
  have hS := typeII_sum_le K hK s hs σ hσ0 hσ1
  have hid : 16 / (K * σ ^ 3) = σ * L / 3 := by
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    have : σ ^ 4 * (K * L) = 48 := by rw [hσ4]; field_simp
    field_simp
    nlinarith [this]
  have hσL : σ * L = (48 / K) ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
    rw [hσ_def, ← div_div, div_rpow (by positivity) hL.le, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, rpow_sub hL, rpow_one]
  have hX : G ≤ exp (4 / 3 * (48 / K) ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by
    calc G ≤ ξ ^ σ * exp (∑ t ∈ s, 1 / (u t - 1) * u t ^ (-σ)) := hR
      _ ≤ ξ ^ σ * exp (16 / (K * σ ^ 3)) := by gcongr
      _ = exp (4 / 3 * (48 / K) ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by
        rw [rpow_def_of_pos hξ, ← exp_add, hid, ← hL_def]
        congr 1
        rw [mul_assoc (4 / 3 : ℝ), ← hσL]; ring
  have hE : 1 / G ≤ E s (fun t => 1 / u t) (fun S => Qf 𝒯 lam S ^ 2) := by
    rw [div_le_iff₀ hGpos]; exact hC
  calc exp (-(4 / 3 * (48 / K) ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)))
      = 1 / exp (4 / 3 * (48 / K) ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by rw [exp_neg, inv_eq_one_div]
    _ ≤ 1 / G := one_div_le_one_div_of_le hGpos hX
    _ ≤ _ := hE

end TypeII

end ErdosStraus.Barrier
