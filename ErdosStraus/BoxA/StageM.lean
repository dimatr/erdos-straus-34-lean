module

public import ErdosStraus.BoxA.FamZ
public import ErdosStraus.Uniform.Final

@[expose] public section
/-!
# Theorem `thm:A` (the explicit theorem in `M`)

The class bound through the deduplicated full family `DedZ` with its core holds for every `M` with
`μ ≥ L³/M`, that is for every `M ≥ 2¹⁸ K` (`mass_ge_XFKZ`). The level `L₀ = max(2²³, ⌈(2⁹ M)^{1/3}⌉)`
(Lemma `lem:L0K`); the hypotheses on `h = ⌊log₂ N⌋` are `M h ≥ 2⁹⁷` and `2⁵³ M ≤ h³`, and the conclusion is
`E_K(N) ≤ N exp(−(log N)^{3/4}/(9.7 M^{1/4}))`.
-/
namespace ErdosStraus.BoxA

set_option linter.unusedSectionVars false
variable [Numer]

open Finset Classical ErdosStraus ErdosStraus.Params73 ErdosStraus.Mertens ErdosStraus.Annealed
  ErdosStraus.Annealed.ClassBound ErdosStraus.Free ErdosStraus.FreeBoot ErdosStraus.Uniform

/-- The parameter `Ckp` with `XmF L (CkM M) = L³/M`. -/
noncomputable def CkM (M : ℕ) : ℝ := (M:ℝ) / (2 ^ 37 * (Numer.K:ℝ))

theorem K_pos_real : (0:ℝ) < Numer.K := by exact_mod_cast lt_of_lt_of_le (by norm_num) Numer.hK

theorem CkM_pos {M : ℕ} (hM : 1 ≤ M) : 0 < CkM M := by
  unfold CkM; have := K_pos_real
  have : (0:ℝ) < M := by exact_mod_cast hM
  positivity

theorem XmF_CkM (L : ℕ) {M : ℕ} (hM : 1 ≤ M) : XmF L (CkM M) = (L:ℝ) ^ 3 / M := by
  unfold XmF CkM
  have hK := K_pos_real
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  field_simp

/-- `M T ≤ L³ < M (T + 1)` for `T = ⌊L³/M⌋`. -/
theorem TcF_boundsM (L : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    M * TcF L (CkM M) ≤ L ^ 3 ∧ L ^ 3 < M * (TcF L (CkM M) + 1) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hX := XmF_CkM L hM
  have hX0 : 0 ≤ XmF L (CkM M) := by rw [hX]; positivity
  have h1 : (TcF L (CkM M) : ℝ) ≤ XmF L (CkM M) := Nat.floor_le hX0
  have h2 : XmF L (CkM M) < TcF L (CkM M) + 1 := Nat.lt_floor_add_one _
  rw [hX] at h1 h2
  rw [le_div_iff₀ hMr] at h1
  rw [div_lt_iff₀ hMr] at h2
  constructor
  · have : ((M * TcF L (CkM M) : ℕ) : ℝ) ≤ ((L ^ 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((L ^ 3 : ℕ) : ℝ) < ((M * (TcF L (CkM M) + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The mass bound for every `M ≥ 2¹⁸ K`. -/
theorem mass_ge_M {L r M : ℕ} (hL : 2 ^ 23 ≤ L) (hK : Numer.K ≤ 2 ^ (3 * ell L))
    (hM : 2 ^ 18 * Numer.K ≤ M) (hr : Nat.Coprime r (P0u (2 ^ ell L))) :
    XmF L (CkM M) ≤ ∑ τ ∈ pruneC (P0u (2 ^ ell L)) (DedZ L (P0u (2 ^ ell L)) (r:ℤ)),
      (1:ℝ) / vPart (P0u (2 ^ ell L)) τ := by
  refine le_trans ?_ (mass_ge_XFKZ hL hK rfl hr)
  have hKr := K_pos_real
  have hMr : (2:ℝ) ^ 18 * Numer.K ≤ M := by exact_mod_cast hM
  have hc : (1:ℝ) / 2 ^ 19 ≤ CkM M := by
    unfold CkM; rw [le_div_iff₀ (by positivity)]; nlinarith
  unfold XmF
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (0:ℝ) < 2 ^ 37 * (Numer.K:ℝ) := by positivity
  nlinarith

/-- `class_bound_genF` in `HypU` form, for every `M ≥ 2¹⁸ K`. -/
theorem clsKM {L M : ℕ} (h23 : 2 ^ 23 ≤ L) (hKL : Numer.K ≤ L ^ 3) (hM : 2 ^ 18 * Numer.K ≤ M)
    (r : ℕ) (hr : Nat.Coprime r (P0u (2 ^ ell L))) (N' : ℕ) :
    (2:ℤ) ^ AcF L (CkM M) * ((((range (N' + 1)).filter
        (fun m => ¬ Representable (r + P0u (2 ^ ell L) * m))).card : ℕ) : ℤ)
      ≤ 2 * N' + (2:ℤ) ^ AcF L (CkM M) * (((2 ^ L * (L + 1) ^ 2) ^ (2 * kcF L (CkM M)) : ℕ) : ℤ)
        + (2:ℤ) ^ AcF L (CkM M) * ((2 ^ (2 * L + 2) : ℕ) : ℤ) := by
  have hM1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
  have hT : TcF L (CkM M) ≤ L ^ 3 := by
    have := (TcF_boundsM L hM1).1
    calc TcF L (CkM M) = 1 * TcF L (CkM M) := (one_mul _).symm
      _ ≤ M * TcF L (CkM M) := Nat.mul_le_mul_right _ hM1
      _ ≤ L ^ 3 := this
  have hK := K_le_of L hKL
  have h := class_bound_genF h23 (CkM_pos hM1) hT _ (condOK_dedZ h23 hK hr) (mass_ge_M h23 hK hM hr) N'
  have hU : (Usz L : ℤ) ≤ ((2 ^ (2 * L + 2) : ℕ) : ℤ) := by
    have : Usz L ≤ 2 ^ (2 * L + 2) := by
      unfold Usz
      have h1 : 2 ^ L + 1 ≤ 2 ^ (L + 2) := by
        rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
      calc (2 ^ L + 1) * 2 ^ L ≤ 2 ^ (L + 2) * 2 ^ L := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; ring
    exact_mod_cast this
  have hp : (0:ℤ) ≤ (2:ℤ) ^ AcF L (CkM M) := by positivity
  have := mul_le_mul_of_nonneg_left hU hp
  push_cast at h this ⊢
  linarith

/-- **The class bound supplies `HypU`** for every `M ≥ 2¹⁸ K`. -/
noncomputable def hypUKM (M L0 : ℕ) (hM : 2 ^ 18 * Numer.K ≤ M) (h23 : 2 ^ 23 ≤ L0)
    (hL0M : 2 ^ 9 * M ≤ L0 ^ 3) : HypU where
  L0 := L0
  M := M
  hM := le_trans (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
  hL0 := h23
  hL0M := hL0M
  A := fun L => AcF L (CkM M)
  k := fun L => kcF L (CkM M)
  hA := fun L _ => by
    have hM1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
    have h := (TcF_boundsM L hM1).2
    have h2 : 10 * TcF L (CkM M) ≤ 7 * AcF L (CkM M) + 16 := by unfold AcF; omega
    have : M * (10 * (TcF L (CkM M) + 1)) ≤ M * (7 * AcF L (CkM M) + 26) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  hAu := fun L _ => by
    have hM1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
    have h := (TcF_boundsM L hM1).1
    have h2 : 7 * AcF L (CkM M) ≤ 10 * TcF L (CkM M) := by unfold AcF; omega
    have : M * (7 * AcF L (CkM M)) ≤ M * (10 * TcF L (CkM M)) := Nat.mul_le_mul_left _ h2
    nlinarith
  hk := fun L _ => by
    have hM1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
    have h := (TcF_boundsM L hM1).1
    show M * (13 * TcF L (CkM M)) ≤ 13 * L ^ 3
    nlinarith
  cls := fun L hL r hr N' => by
    have hL23 : 2 ^ 23 ≤ L := le_trans h23 hL
    have hKM : Numer.K ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hM
    have hKL : Numer.K ≤ L ^ 3 :=
      le_trans (le_trans hKM (Nat.le_mul_of_pos_left _ (by norm_num)))
        (le_trans hL0M (Nat.pow_le_pow_left hL 3))
    exact clsKM hL23 hKL hM r hr N'

theorem cubeM_ex (M : ℕ) : ∃ L, 2 ^ 9 * M ≤ L ^ 3 := by
  by_cases h : M = 0
  · exact ⟨0, by simp [h]⟩
  · have h1 : 1 ≤ 2 ^ 9 * M := Nat.mul_pos (by positivity) (by omega)
    exact ⟨2 ^ 9 * M, by
      calc 2 ^ 9 * M = (2 ^ 9 * M) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ 9 * M) ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)⟩

/-- The least `L` with `2⁹ M ≤ L³`. -/
noncomputable def cubeM (M : ℕ) : ℕ := Nat.find (cubeM_ex M)

theorem cubeM_spec (M : ℕ) : 2 ^ 9 * M ≤ cubeM M ^ 3 := Nat.find_spec (cubeM_ex M)

theorem cubeM_min {M : ℕ} (hM : 1 ≤ M) : (cubeM M - 1) ^ 3 < 2 ^ 9 * M := by
  by_cases h : cubeM M = 0
  · rw [h]; exact Nat.mul_pos (by positivity) (by omega)
  · have := Nat.find_min (cubeM_ex M) (show cubeM M - 1 < cubeM M by omega)
    push_neg at this
    exact this

/-- `L₀ = max(2²³, cubeM M)`. -/
noncomputable def L0M (M : ℕ) : ℕ := max (2 ^ 23) (cubeM M)

/-- **The base level** (Lemma `lem:L0K`). -/
theorem L0M_props {M n' : ℕ} (hM : 1 ≤ M) (h1 : 105 * 2 ^ 90 ≤ M * n') (h2 : 2 ^ 52 * M ≤ n' ^ 3) :
    2 ^ 23 ≤ L0M M ∧ 2 ^ 9 * M ≤ L0M M ^ 3 ∧ 105 * L0M M ^ 4 ≤ 4 * M * n' := by
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact le_trans (cubeM_spec M) (Nat.pow_le_pow_left (le_max_right _ _) 3)
  · by_cases hc : cubeM M ≤ 2 ^ 23
    · have hL : L0M M = 2 ^ 23 := max_eq_left hc
      rw [hL]
      calc 105 * (2 ^ 23) ^ 4 = 4 * (105 * 2 ^ 90) := by norm_num
        _ ≤ 4 * (M * n') := Nat.mul_le_mul_left _ h1
        _ = 4 * M * n' := by ring
    · push_neg at hc
      have hL : L0M M = cubeM M := max_eq_right hc.le
      rw [hL]
      set m := cubeM M - 1 with hm
      have hcm : cubeM M = m + 1 := by omega
      have hm24 : 24 ≤ m := by omega
      have hm3 : m ^ 3 < 2 ^ 9 * M := cubeM_min hM
      rw [hcm]
      have h12 : 24 ^ 12 * (m + 1) ^ 12 ≤ 25 ^ 12 * m ^ 12 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by omega) 12
      have h12' : (m + 1) ^ 12 ≤ 2 * m ^ 12 := by
        have : 25 ^ 12 * m ^ 12 ≤ 24 ^ 12 * (2 * m ^ 12) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
        exact Nat.le_of_mul_le_mul_left (h12.trans this) (by norm_num)
      have hm12 : m ^ 12 ≤ (2 ^ 9 * M) ^ 4 := by
        rw [show m ^ 12 = (m ^ 3) ^ 4 by ring]; exact Nat.pow_le_pow_left hm3.le 4
      have key : (105 * (m + 1) ^ 4) ^ 3 ≤ (4 * M * n') ^ 3 := by
        calc (105 * (m + 1) ^ 4) ^ 3 = 105 ^ 3 * (m + 1) ^ 12 := by ring
          _ ≤ 105 ^ 3 * (2 * m ^ 12) := Nat.mul_le_mul_left _ h12'
          _ ≤ 105 ^ 3 * (2 * (2 ^ 9 * M) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm12)
          _ = 2 ^ 6 * M ^ 3 * (105 ^ 3 * 2 ^ 31 * M) := by ring
          _ ≤ 2 ^ 6 * M ^ 3 * (2 ^ 52 * M) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
          _ ≤ 2 ^ 6 * M ^ 3 * n' ^ 3 := Nat.mul_le_mul_left _ h2
          _ = (4 * M * n') ^ 3 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp key

/-- **Theorem `thm:A`.** For `h = ⌊log₂ N⌋ ≥ 4096` and an integer `M ≥ 2¹⁸ K` with `M h ≥ 2⁹⁷` and
`2⁵³ M ≤ h³`: `E_K(N) ≤ N exp(−(log N)^{3/4}/(9.7 M^{1/4}))`. -/
theorem erdos_straus_uniformM (M : ℕ) (hM : 2 ^ 18 * Numer.K ≤ M) (N : ℕ) (hn4 : 4096 ≤ Nat.log 2 N)
    (h97 : 2 ^ 97 ≤ M * Nat.log 2 N) (h53 : 2 ^ 53 * M ≤ (Nat.log 2 N) ^ 3) :
    (EQ N : ℝ) ≤ N * Real.exp (-(cU M) * Real.log N ^ ((3 : ℝ) / 4)) := by
  set n := Nat.log 2 N
  set n' := 15 * n / 16
  have hM1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by have := Numer.hK; omega))) hM
  have hn' : 93 * n ≤ 100 * n' := by omega
  have h1 : 105 * 2 ^ 90 ≤ M * n' := by
    have h1 : M * (93 * n) ≤ M * (100 * n') := Nat.mul_le_mul_left _ hn'
    have h2 : 93 * 2 ^ 97 ≤ 100 * (M * n') := by nlinarith
    omega
  have h2 : 2 ^ 52 * M ≤ n' ^ 3 := by
    have e1 : (93 * n) ^ 3 ≤ (100 * n') ^ 3 := Nat.pow_le_pow_left hn' 3
    have e2 : 93 ^ 3 * (2 ^ 53 * M) ≤ 93 ^ 3 * n ^ 3 := Nat.mul_le_mul_left _ h53
    have e3 : 93 ^ 3 * n ^ 3 ≤ 100 ^ 3 * n' ^ 3 := by
      calc 93 ^ 3 * n ^ 3 = (93 * n) ^ 3 := by ring
        _ ≤ (100 * n') ^ 3 := e1
        _ = 100 ^ 3 * n' ^ 3 := by ring
    have e4 : 100 ^ 3 * (2 ^ 52 * M) ≤ 93 ^ 3 * (2 ^ 53 * M) := by
      rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    exact Nat.le_of_mul_le_mul_left (e4.trans (e2.trans e3)) (by norm_num)
  obtain ⟨a1, a2, a3⟩ := L0M_props hM1 h1 h2
  have hn3 : 2 ^ 28 * M ≤ n ^ 3 :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num)) h53
  exact final_atU (hypUKM M (L0M M) hM a1 a2) N hn4 a3 hn3

omit [Numer] in
/-- **Theorem `thm:A`, instance-free.** -/
theorem erdos_straus_EK_M (K : ℕ) (hK : 4 ≤ K) (M : ℕ) (hM : 2 ^ 18 * K ≤ M) (N : ℕ)
    (hn4 : 4096 ≤ Nat.log 2 N) (h97 : 2 ^ 97 ≤ M * Nat.log 2 N) (h53 : 2 ^ 53 * M ≤ (Nat.log 2 N) ^ 3) :
    (EKu K N : ℝ) ≤ N * Real.exp (-(cU M) * Real.log N ^ ((3 : ℝ) / 4)) := by
  letI : Numer := ⟨K, hK⟩
  exact erdos_straus_uniformM M hM N hn4 h97 h53

end ErdosStraus.BoxA
