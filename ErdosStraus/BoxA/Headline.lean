module

public import ErdosStraus.BoxA.StageM

@[expose] public section
/-!
# The headline statements: Theorem `thm:main` and Corollary `cor:ES`

From Theorem `thm:A` (`erdos_straus_EK_M`):
Thresholds `N ≥ 2^{2^m}` are stated as `2^m ≤ ⌊log₂ N⌋`, which is equivalent and keeps the numerals small.
* `thm_main_gen`: for `18 ≤ s ≤ 56`, `N ≥ 2^{2^{95−s}}` and `4 ≤ K ≤ (log N)³/2^{54+s}`,
  `E_K(N) ≤ N exp(−((log N)³/K)^{1/4}/C)` whenever `9.7⁴ · 2^s ≤ C⁴` (the case `M = 2^s K`);
* `thm_main` (`s = 18`, `C = 220`, `N₀ = 2^{2^77}`, `B = 2⁷²`), `thm_main_59` (`s = 36`, `C = 4970`,
  `N₀ = 2^{2^59}`, `B = 2⁹⁰`) and `thm_main_39` (`s = 56`, `C = 159000`, `N₀ = 2^{2^39}`, `B = 2¹¹⁰`);
* `cor_ES`: for `N ≥ 2^{2^59}`, `E_4(N) ≤ N exp(−(log N)^{3/4}/(9.7 M^{1/4}))` with
  `M = max(2²⁰, ⌈2⁹⁷/h⌉)`, `h = ⌊log₂ N⌋`;
* `cor_ES_59`, `cor_ES_68`, `cor_ES_77`: the constant `9.7 M^{1/4}` is at most `7024`, `1477`, `311` for
  `N ≥ 2^{2^59}`, `2^{2^68}`, `2^{2^77}`.
-/
namespace ErdosStraus.BoxA

open ErdosStraus.Uniform ErdosStraus.FreeBoot

/-- `(h + 1)³ ≤ 2h³` for `h ≥ 4`. -/
theorem cube_succ_le {h : ℝ} (h4 : 4 ≤ h) : (h + 1) ^ 3 ≤ 2 * h ^ 3 := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ h - 4) (by positivity : (0:ℝ) ≤ h ^ 2)]

/-- `9.7 M^{1/4} ≤ C` once `9.7⁴ M ≤ C⁴`. -/
theorem const_le {M : ℕ} {C : ℝ} (hC : 0 < C) (h : 9.7 ^ 4 * (M:ℝ) ≤ C ^ 4) :
    9.7 * (M:ℝ) ^ ((1:ℝ) / 4) ≤ C := by
  set m := (M:ℝ) ^ ((1:ℝ) / 4) with hm
  have hm0 : 0 ≤ m := by positivity
  have hm4 : m ^ 4 = M := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]; norm_num
  by_contra hlt
  push_neg at hlt
  have := pow_lt_pow_left₀ hlt hC.le (by norm_num : (4:ℕ) ≠ 0)
  rw [mul_pow, hm4] at this
  linarith

/-- `E ≤ N exp(−cU M x)` gives `E ≤ N exp(−x/C)` once `9.7 M^{1/4} ≤ C`. -/
theorem exp_weaken {E N x C : ℝ} {M : ℕ} (hM : 1 ≤ M) (hN : 0 ≤ N) (hx : 0 ≤ x) (_hC : 0 < C)
    (hMC : 9.7 * (M:ℝ) ^ ((1:ℝ) / 4) ≤ C) (h : E ≤ N * Real.exp (-(cU M) * x)) :
    E ≤ N * Real.exp (-(x / C)) := by
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN)
  have hm : 0 < 9.7 * (M:ℝ) ^ ((1:ℝ) / 4) := by
    have : (0:ℝ) < M := by exact_mod_cast hM
    positivity
  have hc : 1 / C ≤ cU M := by
    unfold cU; exact one_div_le_one_div_of_le hm hMC
  have : x / C ≤ cU M * x := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hc hx
  linarith

/-- **Theorem `thm:main`, the family of remark `rem:N0`.** For `18 ≤ s ≤ 56`, `N ≥ 2^{2^{95−s}}` and
`4 ≤ K ≤ (log N)³/2^{54+s}`: `E_K(N) ≤ N exp(−((log N)³/K)^{1/4}/C)` whenever `9.7⁴ · 2^s ≤ C⁴`
(the case `M = 2^s K` of `erdos_straus_EK_M`). -/
theorem thm_main_gen (K N s : ℕ) (C : ℝ) (hK : 4 ≤ K) (hs18 : 18 ≤ s) (hs : s ≤ 56)
    (hN : 2 ^ (95 - s) ≤ Nat.log 2 N) (hKB : (K:ℝ) * 2 ^ (54 + s) ≤ Real.log N ^ 3)
    (hC : 0 < C) (hC4 : 9.7 ^ 4 * (2:ℝ) ^ s ≤ C ^ 4) :
    (EKu K N : ℝ) ≤ N * Real.exp (-(1 / C * (Real.log N ^ 3 / K) ^ ((1:ℝ) / 4))) := by
  set h := Nat.log 2 N with hh
  have hhs : 2 ^ (95 - s) ≤ h := hN
  have hh38 : 2 ^ 38 ≤ h := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hhs
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have : h = 0 := by rw [hh, h0]; simp
      omega
    · exact h0
  have hNr : (0:ℝ) < N := by exact_mod_cast hN1
  have hlN : Real.log N < (h + 1 : ℝ) := by
    have h2 : (N:ℝ) < 2 ^ (h + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    have := Real.log_lt_log hNr h2
    rw [Real.log_pow] at this
    have hl2 := Real.log_two_lt_d9
    have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
    push_cast at this
    nlinarith
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  -- `2⁵³ M ≤ h³` with `M = 2^s K`
  have h53 : 2 ^ 53 * (2 ^ s * K) ≤ h ^ 3 := by
    have h1 : (K:ℝ) * 2 ^ (54 + s) ≤ ((h:ℝ) + 1) ^ 3 := by
      refine hKB.trans (le_of_lt ?_)
      exact pow_lt_pow_left₀ hlN hlN0 (by norm_num)
    have h4 : (4:ℝ) ≤ h := by
      have : 4 ≤ h := le_trans (by norm_num) hh38
      exact_mod_cast this
    have h2 : ((h:ℝ) + 1) ^ 3 ≤ 2 * (h:ℝ) ^ 3 := cube_succ_le h4
    have : ((2 ^ 53 * (2 ^ s * K) : ℕ) : ℝ) ≤ ((h ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have e : (2:ℝ) ^ 53 * (2 ^ s * (K:ℝ)) = (K:ℝ) * 2 ^ (54 + s) / 2 := by
        rw [pow_add]; ring
      rw [e]; linarith only [h1, h2]
    exact_mod_cast this
  have h97 : 2 ^ 97 ≤ 2 ^ s * K * h := by
    calc 2 ^ 97 = 2 ^ s * 4 * 2 ^ (95 - s) := by
          rw [mul_comm (2 ^ s) 4, mul_assoc, ← pow_add, show s + (95 - s) = 95 by omega]; norm_num
      _ ≤ 2 ^ s * K * h := Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hhs
  have hM : 2 ^ 18 * K ≤ 2 ^ s * K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hs18)
  have hmain := erdos_straus_EK_M K hK (2 ^ s * K) hM N (le_trans (by norm_num) hh38) h97 h53
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNr.le)
  -- `cU(2^s K) (log N)^{3/4} ≥ ((log N)³/K)^{1/4}/C`
  have hK0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set x := Real.log N
  have e1 : (x ^ 3 / K) ^ ((1:ℝ) / 4) = x ^ ((3:ℝ) / 4) / (K:ℝ) ^ ((1:ℝ) / 4) := by
    rw [Real.div_rpow (by positivity) hK0.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlN0]; norm_num
  have e2 : ((2 ^ s * K : ℕ) : ℝ) ^ ((1:ℝ) / 4) = ((2:ℝ) ^ s) ^ ((1:ℝ) / 4) * (K:ℝ) ^ ((1:ℝ) / 4) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by positivity) hK0.le]
  have ht : 9.7 * ((2:ℝ) ^ s) ^ ((1:ℝ) / 4) ≤ C := by
    have := const_le (M := 2 ^ s) (C := C) hC (by push_cast; exact hC4)
    push_cast at this; exact this
  set t := ((2:ℝ) ^ s) ^ ((1:ℝ) / 4) with htdef
  have ht0 : 0 < t := by positivity
  set k := (K:ℝ) ^ ((1:ℝ) / 4)
  have hk0 : 0 < k := by positivity
  have hx0 : 0 ≤ x ^ ((3:ℝ) / 4) := by positivity
  rw [e1]
  unfold cU
  rw [e2]
  have hle : 1 / C * (x ^ ((3:ℝ) / 4) / k) ≤ 1 / (9.7 * (t * k)) * x ^ ((3:ℝ) / 4) := by
    have l1 : 1 / C * (x ^ ((3:ℝ) / 4) / k) = x ^ ((3:ℝ) / 4) / (C * k) := by
      field_simp
    have l2 : 1 / (9.7 * (t * k)) * x ^ ((3:ℝ) / 4) = x ^ ((3:ℝ) / 4) / (9.7 * (t * k)) := by
      field_simp
    rw [l1, l2]
    apply div_le_div_of_nonneg_left hx0 (by positivity)
    nlinarith
  linarith

/-- **Theorem `thm:main`** with `c = 1/220`, `B = 2⁷²`, `N₀ = 2^{2^77}` (`s = 18`). -/
theorem thm_main (K N : ℕ) (hK : 4 ≤ K) (hN : 2 ^ 77 ≤ Nat.log 2 N) (hKB : (K:ℝ) * 2 ^ 72 ≤ Real.log N ^ 3) :
    (EKu K N : ℝ) ≤ N * Real.exp (-(1 / 220 * (Real.log N ^ 3 / K) ^ ((1:ℝ) / 4))) :=
  thm_main_gen K N 18 220 hK le_rfl (by norm_num) hN hKB (by norm_num) (by norm_num)

/-- Remark `rem:N0` at `N₀ = 2^{2^59}` (`s = 36`): `c = 1/4970`, `B = 2⁹⁰`. -/
theorem thm_main_59 (K N : ℕ) (hK : 4 ≤ K) (hN : 2 ^ 59 ≤ Nat.log 2 N) (hKB : (K:ℝ) * 2 ^ 90 ≤ Real.log N ^ 3) :
    (EKu K N : ℝ) ≤ N * Real.exp (-(1 / 4970 * (Real.log N ^ 3 / K) ^ ((1:ℝ) / 4))) :=
  thm_main_gen K N 36 4970 hK (by norm_num) (by norm_num) hN hKB (by norm_num) (by norm_num)

/-- Remark `rem:N0` at `N₀ = 2^{2^39}` (`s = 56`): `c = 1/159000`, `B = 2¹¹⁰`. -/
theorem thm_main_39 (K N : ℕ) (hK : 4 ≤ K) (hN : 2 ^ 39 ≤ Nat.log 2 N) (hKB : (K:ℝ) * 2 ^ 110 ≤ Real.log N ^ 3) :
    (EKu K N : ℝ) ≤ N * Real.exp (-(1 / 159000 * (Real.log N ^ 3 / K) ^ ((1:ℝ) / 4))) :=
  thm_main_gen K N 56 159000 hK (by norm_num) le_rfl hN hKB (by norm_num) (by norm_num)

/-- `⌈2⁹⁷/h⌉` and the choice `M = max(2²⁰, ⌈2⁹⁷/h⌉)` of Corollary `cor:ES`. -/
def MES (h : ℕ) : ℕ := max (2 ^ 20) ((2 ^ 97 + h - 1) / h)

theorem MES_ge (h : ℕ) (hh : 1 ≤ h) : 2 ^ 20 ≤ MES h ∧ 2 ^ 97 ≤ MES h * h := by
  refine ⟨le_max_left _ _, ?_⟩
  have h1 : 2 ^ 97 ≤ (2 ^ 97 + h - 1) / h * h := by
    have := Nat.lt_mul_div_succ (2 ^ 97 + h - 1) (show 0 < h by omega)
    have e : h * ((2 ^ 97 + h - 1) / h + 1) = (2 ^ 97 + h - 1) / h * h + h := by ring
    omega
  exact le_trans h1 (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem MES_le {h e : ℕ} (hh : 2 ^ (97 - e) ≤ h) (he : e ≤ 97) (he20 : 20 ≤ e) : MES h ≤ 2 ^ e + 1 := by
  have h0 : 1 ≤ h := le_trans Nat.one_le_two_pow hh
  apply max_le (le_trans (Nat.pow_le_pow_right (by norm_num) he20) (Nat.le_succ _))
  apply Nat.div_le_of_le_mul
  have h1 : 2 ^ 97 = 2 ^ e * 2 ^ (97 - e) := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ e * 2 ^ (97 - e) ≤ 2 ^ e * h := Nat.mul_le_mul_left _ hh
  show 2 ^ 97 + h - 1 ≤ h * (2 ^ e + 1)
  rw [show h * (2 ^ e + 1) = 2 ^ e * h + h by ring]
  omega

/-- **Corollary `cor:ES`.** For `N ≥ 2^{2^59}` and `M = max(2²⁰, ⌈2⁹⁷/h⌉)`, `h = ⌊log₂ N⌋`:
`E_4(N) ≤ N exp(−(log N)^{3/4}/(9.7 M^{1/4}))`. -/
theorem cor_ES (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    (EKu 4 N : ℝ) ≤ N * Real.exp (-(cU (MES (Nat.log 2 N))) * Real.log N ^ ((3 : ℝ) / 4)) := by
  set h := Nat.log 2 N
  have hh : 2 ^ 59 ≤ h := hN
  obtain ⟨hM1, hM2⟩ := MES_ge h (le_trans Nat.one_le_two_pow hh)
  have hM3 : MES h ≤ 2 ^ 38 + 1 := MES_le (e := 38) (by simpa using hh) (by norm_num) (by norm_num)
  have h53 : 2 ^ 53 * MES h ≤ h ^ 3 := by
    calc 2 ^ 53 * MES h ≤ 2 ^ 53 * (2 ^ 38 + 1) := Nat.mul_le_mul_left _ hM3
      _ ≤ (2 ^ 59) ^ 3 := by norm_num
      _ ≤ h ^ 3 := Nat.pow_le_pow_left hh 3
  exact erdos_straus_EK_M 4 le_rfl (MES h) (by simpa using hM1) N (le_trans (by norm_num) hh) hM2 h53

/-- The three constants of Corollary `cor:ES`. -/
theorem cor_ES_const (N : ℕ) (e : ℕ) (C : ℝ) (hN : 2 ^ (97 - e) ≤ Nat.log 2 N) (he : e ≤ 38) (he20 : 20 ≤ e)
    (hC : 0 < C) (hC4 : 9.7 ^ 4 * ((2:ℝ) ^ e + 1) ≤ C ^ 4) :
    (EKu 4 N : ℝ) ≤ N * Real.exp (-(Real.log N ^ ((3 : ℝ) / 4) / C)) := by
  set h := Nat.log 2 N
  have hh : 2 ^ (97 - e) ≤ h := hN
  have hh59 : 2 ^ 59 ≤ h := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hh
  have hN59 : 2 ^ 59 ≤ Nat.log 2 N := hh59
  have hM3 : MES h ≤ 2 ^ e + 1 := MES_le hh (by omega) he20
  have hM1 : 1 ≤ MES h := le_trans (by norm_num) (MES_ge h (le_trans Nat.one_le_two_pow hh)).1
  have hMC : 9.7 * ((MES h : ℕ) : ℝ) ^ ((1:ℝ) / 4) ≤ C := by
    apply const_le hC
    have : ((MES h : ℕ) : ℝ) ≤ (2:ℝ) ^ e + 1 := by exact_mod_cast hM3
    nlinarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hx : 0 ≤ Real.log N ^ ((3 : ℝ) / 4) := by
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    positivity
  exact exp_weaken hM1 hN0 hx hC hMC (by rw [neg_mul] at *; simpa [neg_mul] using cor_ES N hN59)

/-- `E_4(N) ≤ N exp(−(log N)^{3/4}/7024)` for `N ≥ 2^{2^59}`. -/
theorem cor_ES_59 (N : ℕ) (hN : 2 ^ 59 ≤ Nat.log 2 N) :
    (EKu 4 N : ℝ) ≤ N * Real.exp (-(Real.log N ^ ((3 : ℝ) / 4) / 7024)) :=
  cor_ES_const N 38 7024 (by simpa using hN) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `E_4(N) ≤ N exp(−(log N)^{3/4}/1477)` for `N ≥ 2^{2^68}`. -/
theorem cor_ES_68 (N : ℕ) (hN : 2 ^ 68 ≤ Nat.log 2 N) :
    (EKu 4 N : ℝ) ≤ N * Real.exp (-(Real.log N ^ ((3 : ℝ) / 4) / 1477)) :=
  cor_ES_const N 29 1477 (by simpa using hN) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `E_4(N) ≤ N exp(−(log N)^{3/4}/311)` for `N ≥ 2^{2^77}`. -/
theorem cor_ES_77 (N : ℕ) (hN : 2 ^ 77 ≤ Nat.log 2 N) :
    (EKu 4 N : ℝ) ≤ N * Real.exp (-(Real.log N ^ ((3 : ℝ) / 4) / 311)) := by
  set h := Nat.log 2 N
  have hh : 2 ^ 77 ≤ h := hN
  have hM : MES h = 2 ^ 20 := by
    apply le_antisymm _ (MES_ge h (le_trans Nat.one_le_two_pow hh)).1
    apply max_le le_rfl
    have hpos : 0 < h := lt_of_lt_of_le (by norm_num) hh
    have h1 : 2 ^ 20 * 2 ^ 77 ≤ 2 ^ 20 * h := Nat.mul_le_mul_left _ hh
    have e : (2:ℕ) ^ 20 * 2 ^ 77 = 2 ^ 97 := by norm_num
    have hlt : (2 ^ 97 + h - 1) / h < 2 ^ 20 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos, show (2 ^ 20 + 1) * h = 2 ^ 20 * h + h by ring]
      omega
    omega
  have hMC : 9.7 * ((MES h : ℕ) : ℝ) ^ ((1:ℝ) / 4) ≤ 311 := by
    apply const_le (by norm_num); rw [hM]; norm_num
  have hN59 : 2 ^ 59 ≤ Nat.log 2 N := le_trans (by norm_num) hN
  have hx : 0 ≤ Real.log N ^ ((3 : ℝ) / 4) := by
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    positivity
  exact exp_weaken (by rw [hM]; norm_num) (Nat.cast_nonneg N) hx (by norm_num) hMC
    (by simpa [neg_mul] using cor_ES N hN59)

end ErdosStraus.BoxA
