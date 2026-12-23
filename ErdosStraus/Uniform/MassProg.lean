module

public import ErdosStraus.Annealed.FrMass
public import ErdosStraus.Uniform.BrunK

@[expose] public section
/-!
# Mass along one progression (Lemma `lem:massprog`)

`massprog`: for integers `W, q, e ≥ 1` with `K ∣ W`, `e ∣ q`, `(q/e) ∣ W`, `e ∣ W z₀ − 1`, and `X = 16 Y`,
`X'' = ⌊Y/q⌋ ≥ 2^{J₀}`, `(2WX/e)(2²⁵ℓ²)² ≤ X''²`, `X ≤ 2^t`, `t + 2 ≤ 2^ℓ`:
`Σ_{z ∈ [X, 2X), z ≡ z₀ (q), (Wz−1)/e good} e/(Wz − 1) ≥ λ_K e/(443 W q ℓ)`.
The window `[X, 2X)` is cut into sixteen intervals `[X + kY, X + (k+1)Y)`, each carrying `X''` terms of the
progression, and Brun's sieve (`good_affineFU`) runs on each; `16 Σ_{m=17}^{32} 1/m ≥ 10.844`.
-/
namespace ErdosStraus.Uniform

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Free ErdosStraus.Annealed

/-- `Σ_{k<16} 1/(17 + k) ≥ 0.6777`. -/
theorem harm16 : (0.6777:ℝ) ≤ ∑ k ∈ range 16, (1:ℝ) / (17 + k) := by
  simp only [sum_range_succ, sum_range_zero]; norm_num

/-- A representative of `z₀ mod q` in `[s, s + q)`. -/
theorem rep_in (s z0 q : ℕ) (hq : 1 ≤ q) :
    ∃ z, s ≤ z ∧ z < s + q ∧ z % q = z0 % q := by
  refine ⟨s + (z0 + q * s - s) % q, by omega, by have := Nat.mod_lt (z0 + q * s - s) (by omega : 0 < q); omega, ?_⟩
  have h1 : (s + (z0 + q * s - s) % q) % q = (s + (z0 + q * s - s)) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : s ≤ z0 + q * s := le_add_left (Nat.le_mul_of_pos_left s hq)
  rw [h1, show s + (z0 + q * s - s) = z0 + q * s by omega, Nat.add_mul_mod_self_left]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 10000 in
/-- **Mass along one progression** (Lemma `lem:massprog`). -/
theorem massprog (L W q e z0 Y t : ℕ) (hL : 2 ^ 23 ≤ L) (hW1 : 1 ≤ W) (he : 1 ≤ e)
    (hKW : Numer.K ∣ W) (hqe : e ∣ q) (hcW : q / e ∣ W) (hz0 : e ∣ W * z0 - 1) (hWz0 : 1 ≤ W * z0)
    (hJ : 2 ^ J0F L ≤ Y / q)
    (hUX : (2 * W * (16 * Y) / e) * ((2 ^ 25 * ell L ^ 2) * (2 ^ 25 * ell L ^ 2)) ≤ (Y / q) * (Y / q))
    (hXt : 16 * Y ≤ 2 ^ t) (ht : t + 2 ≤ 2 ^ ell L) :
    lamK (2 ^ ell L) * e / (443 * (W:ℝ) * q * (ell L : ℝ))
      ≤ ∑ z ∈ (Ico (16 * Y) (2 * (16 * Y))).filter
          (fun z => z % q = z0 % q ∧ GoodUF L ((W * z - 1) / e)),
          (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) := by
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso; rw [h0, Nat.div_zero] at hJ; have := Nat.one_le_two_pow (n := J0F L); omega
    · exact h0
  have hqX : q * (Y / q) ≤ Y := Nat.mul_div_le Y q
  have hYq : Y < q * (Y / q + 1) := Nat.lt_mul_div_succ Y (by omega)
  generalize hX'' : Y / q = X'' at hJ hUX hqX hYq ⊢
  have hJ1 : 1 ≤ 2 ^ J0F L := Nat.one_le_two_pow
  have hX''1 : 1 ≤ X'' := le_trans hJ1 hJ
  have hY1 : 1 ≤ Y := le_trans (Nat.le_mul_of_pos_left 1 (by omega)) (le_trans (Nat.mul_le_mul_left q hX''1) hqX)
  set c := q / e with hcdef
  have hqc : q = e * c := (Nat.mul_div_cancel' hqe).symm
  set A := W * c with hAdef
  have hKA : Numer.K ∣ A := Dvd.dvd.mul_right hKW c
  have hWz0e : W * z0 ≡ 1 [MOD e] := ((Nat.modEq_iff_dvd' hWz0).mpr hz0).symm
  -- the pieces
  have hlam1 : 1 ≤ lamK (2 ^ ell L) := lamK_ge_one _
  generalize hlam : lamK (2 ^ ell L) = lam at hlam1 ⊢
  have hl : (0:ℝ) < (ell L : ℝ) := by
    have : 0 < ell L := by unfold ell; omega
    exact_mod_cast this
  have hl300 : (0:ℝ) < 300 * (ell L : ℝ) := mul_pos (by norm_num) hl
  choose zk hzk1 hzk2 hzk3 using fun k : ℕ => rep_in (16 * Y + k * Y) z0 q hq
  set Gk : ℕ → Finset ℕ := fun k => ((Ico 0 (0 + X'')).filter (fun m => GoodUF L (A * m + (W * zk k - 1) / e))).image
    (fun m => zk k + q * m) with hGk
  clear_value Gk
  -- piece facts
  have hrange : ∀ k < 16, ∀ m < X'', 16 * Y + k * Y ≤ zk k + q * m ∧ zk k + q * m < 16 * Y + (k + 1) * Y := by
    intro k _ m hm
    have h1 := hzk1 k
    have h2 := hzk2 k
    have h3 : q * m + q ≤ q * X'' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q hm
    constructor
    · omega
    · have : (k + 1) * Y = k * Y + Y := by ring
      omega
  have hdivk : ∀ k, e ∣ W * zk k - 1 ∧ 1 ≤ W * zk k := by
    intro k
    have hz1 : 1 ≤ zk k := le_trans (le_trans hY1 (Nat.le_mul_of_pos_left Y (by norm_num))) (le_trans (Nat.le_add_right _ _) (hzk1 k))
    have hWz : 1 ≤ W * zk k := Nat.mul_pos hW1 hz1
    have hmq : zk k ≡ z0 [MOD q] := hzk3 k
    have hme : zk k ≡ z0 [MOD e] := Nat.ModEq.of_dvd hqe hmq
    have : W * zk k ≡ 1 [MOD e] := (hme.mul_left W).trans hWz0e
    exact ⟨(Nat.modEq_iff_dvd' hWz).mp this.symm, hWz⟩
  have hidk : ∀ k m, (W * (zk k + q * m) - 1) / e = A * m + (W * zk k - 1) / e := by
    intro k m
    obtain ⟨hd, hWz⟩ := hdivk k
    obtain ⟨B, hB⟩ := hd
    have e1 : W * (zk k + q * m) - 1 = e * (A * m + B) := by
      rw [hAdef, hqc]
      have : W * (zk k + e * c * m) = W * zk k + e * (W * c * m) := by ring
      rw [this, mul_add]; omega
    rw [e1, hB, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have hcopk : ∀ k, Nat.Coprime A ((W * zk k - 1) / e) := by
    intro k
    obtain ⟨hd, hWz⟩ := hdivk k
    have hWB : Nat.Coprime W ((W * zk k - 1) / e) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd) (AffineBrun.coprime_sub_one W (zk k) hWz)
    exact Nat.Coprime.mul_left hWB (Nat.Coprime.coprime_dvd_left hcW hWB)
  -- Brun on each piece
  have hcard : ∀ k < 16, (X'':ℝ) * lam ≤ 300 * (ell L : ℝ) * (Gk k).card := by
    intro k hk
    have hinj : Set.InjOn (fun m => zk k + q * m)
        ((Ico 0 (0 + X'')).filter (fun m => GoodUF L (A * m + (W * zk k - 1) / e)) : Set ℕ) := by
      intro m1 _ m2 _ h
      have : q * m1 = q * m2 := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [hGk, card_image_of_injOn hinj]
    have hU : ∀ m ∈ Ico 0 (0 + X''), A * m + (W * zk k - 1) / e ≤ 2 * W * (16 * Y) / e := by
      intro m hm
      rw [← hidk]
      apply Nat.div_le_div_right
      have := (hrange k hk m (by simpa using (mem_Ico.mp hm).2)).2
      have h2 : zk k + q * m ≤ 2 * (16 * Y) := by
        have : (k + 1) * Y ≤ 16 * Y := Nat.mul_le_mul_right Y (by omega)
        omega
      have := Nat.mul_le_mul_left W h2
      have e2 : 2 * W * (16 * Y) = W * (2 * (16 * Y)) := by ring
      omega
    have h := good_affineFU L A ((W * zk k - 1) / e) 0 X'' (2 * W * (16 * Y) / e) t hL (hcopk k) hJ hKA hU hUX
      (by rw [← hX'']; exact le_trans (le_trans (Nat.div_le_self Y q) (Nat.le_mul_of_pos_left Y (by norm_num))) hXt) ht
    rw [hlam] at h; exact h
  have hsub : ∀ k < 16, Gk k ⊆
      (Ico (16 * Y) (2 * (16 * Y))).filter (fun z => z % q = z0 % q ∧ GoodUF L ((W * z - 1) / e)) := by
    intro k hk z hz
    rw [hGk] at hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hm1, hmg⟩ := mem_filter.mp hm
    have hmX : m < X'' := by simpa using (mem_Ico.mp hm1).2
    obtain ⟨r1, r2⟩ := hrange k hk m hmX
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
    · have : (k + 1) * Y ≤ 16 * Y := Nat.mul_le_mul_right Y (by omega)
      omega
    · rw [Nat.add_mul_mod_self_left]; exact hzk3 k
    · rw [hidk]; exact hmg
  have hdisj : ((range 16 : Finset ℕ) : Set ℕ).PairwiseDisjoint Gk := by
    intro k hk k' hk' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z h1 h2
    rw [hGk] at h1 h2
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h1
    obtain ⟨m', hm', hz⟩ := mem_image.mp h2
    have hk16 : k < 16 := by simpa using hk
    have hk'16 : k' < 16 := by simpa using hk'
    obtain ⟨a1, a2⟩ := hrange k hk16 m (by simpa using (mem_Ico.mp (mem_filter.mp hm).1).2)
    obtain ⟨b1, b2⟩ := hrange k' hk'16 m' (by simpa using (mem_Ico.mp (mem_filter.mp hm').1).2)
    rw [← hz] at a1 a2
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k + 1) * Y ≤ k' * Y := Nat.mul_le_mul_right Y h
      omega
    · have : (k' + 1) * Y ≤ k * Y := Nat.mul_le_mul_right Y h
      omega
  -- the term bound
  have hYr : (1:ℝ) ≤ Y := by exact_mod_cast hY1
  have hWr : (1:ℝ) ≤ W := by exact_mod_cast hW1
  have her : (1:ℝ) ≤ e := by exact_mod_cast he
  have hterm : ∀ k < 16, ∀ z ∈ Gk k, (e:ℝ) / ((W:ℝ) * Y * (17 + k)) ≤ (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) := by
    intro k hk z hz
    rw [hGk] at hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨r1, r2⟩ := hrange k hk m (by simpa using (mem_Ico.mp (mem_filter.mp hm).1).2)
    have hz2 : 2 ≤ zk k + q * m := by
      have : 16 ≤ 16 * Y := by omega
      omega
    have hpos : 1 ≤ W * (zk k + q * m) - 1 := by
      have := Nat.mul_le_mul hW1 hz2; omega
    have hle : W * (zk k + q * m) - 1 ≤ W * (Y * (17 + k)) := by
      have h3 : zk k + q * m ≤ Y * (17 + k) := by
        have : 16 * Y + (k + 1) * Y = Y * (17 + k) := by ring
        omega
      have := Nat.mul_le_mul_left W h3; omega
    have hpr : (0:ℝ) < ((W * (zk k + q * m) - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hler : ((W * (zk k + q * m) - 1 : ℕ) : ℝ) ≤ (W:ℝ) * Y * (17 + k) := by
      have : ((W * (zk k + q * m) - 1 : ℕ) : ℝ) ≤ ((W * (Y * (17 + k)) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at this; linarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg e) hpr hler
  -- assemble
  have hstep : ∀ k < 16, (X'':ℝ) * lam / (300 * (ell L : ℝ)) * ((e:ℝ) / ((W:ℝ) * Y * (17 + k)))
      ≤ ∑ z ∈ Gk k, (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) := by
    intro k hk
    have hc := hcard k hk
    have hc' : (X'':ℝ) * lam / (300 * (ell L : ℝ)) ≤ (Gk k).card := by
      rw [div_le_iff₀ hl300]; linarith only [hc]
    have hd0 : (0:ℝ) ≤ (e:ℝ) / ((W:ℝ) * Y * (17 + k)) := by
      apply div_nonneg (Nat.cast_nonneg e)
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg W) (Nat.cast_nonneg Y)) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)] : (0:ℝ) ≤ 17 + k)
      exact this
    calc (X'':ℝ) * lam / (300 * (ell L : ℝ)) * ((e:ℝ) / ((W:ℝ) * Y * (17 + k)))
        ≤ (Gk k).card * ((e:ℝ) / ((W:ℝ) * Y * (17 + k))) := mul_le_mul_of_nonneg_right hc' hd0
      _ = ∑ z ∈ Gk k, (e:ℝ) / ((W:ℝ) * Y * (17 + k)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (hterm k hk)
  have hbig : ∑ k ∈ range 16, (X'':ℝ) * lam / (300 * (ell L : ℝ)) * ((e:ℝ) / ((W:ℝ) * Y * (17 + k)))
      ≤ ∑ z ∈ (Ico (16 * Y) (2 * (16 * Y))).filter (fun z => z % q = z0 % q ∧ GoodUF L ((W * z - 1) / e)),
          (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) := by
    calc _ ≤ ∑ k ∈ range 16, ∑ z ∈ Gk k, (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) :=
          sum_le_sum fun k hk => hstep k (by simpa using hk)
      _ = ∑ z ∈ (range 16).biUnion Gk, (e:ℝ) / ((W * z - 1 : ℕ) : ℝ) := (sum_biUnion hdisj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun z hz => by obtain ⟨k, hk, hz'⟩ := mem_biUnion.mp hz; exact hsub k (by simpa using hk) hz')
          (fun z _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hfac : ∑ k ∈ range 16, (X'':ℝ) * lam / (300 * (ell L : ℝ)) * ((e:ℝ) / ((W:ℝ) * Y * (17 + k)))
      = (X'':ℝ) * lam * e / (300 * (ell L : ℝ) * W * Y) * ∑ k ∈ range 16, (1:ℝ) / (17 + k) := by
    rw [mul_sum]; apply sum_congr rfl; intro k _
    have : (17:ℝ) + k ≠ 0 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    field_simp <;> ring
  rw [hfac] at hbig
  refine le_trans ?_ hbig
  -- `300 Y ≤ 443 · 0.6777 · q X''`
  have hH := harm16
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hYq' : (Y:ℝ) ≤ q * X'' + q := by
    have : Y ≤ q * X'' + q := by rw [Nat.mul_succ] at hYq; omega
    exact_mod_cast this
  have hX''big : (2 ^ 30 : ℝ) ≤ X'' := by
    have h30F : 30 ≤ J0F L := by unfold J0F; omega
    have h30 : 2 ^ 30 ≤ 2 ^ J0F L := Nat.pow_le_pow_right (by norm_num) h30F
    have h := le_trans h30 hJ
    have h' : ((2 ^ 30 : ℕ) : ℝ) ≤ (X'' : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_pow, Nat.cast_ofNat] at h'
    exact h'
  have hkey : (Y:ℝ) * 300 ≤ 443 * 0.6777 * (q * X'') := by
    have hqX : (q:ℝ) * 2 ^ 30 ≤ q * X'' := mul_le_mul_of_nonneg_left hX''big (by linarith)
    linarith
  have hA0 : (0:ℝ) < 300 * (ell L : ℝ) * W * Y := by
    have := mul_pos (mul_pos hl300 (by linarith : (0:ℝ) < W)) (by linarith : (0:ℝ) < Y); linarith
  have hB0 : (0:ℝ) < 443 * (W:ℝ) * q * (ell L : ℝ) := by
    have := mul_pos (mul_pos (by linarith : (0:ℝ) < 443 * W) (by linarith : (0:ℝ) < q)) hl; linarith
  have hlam0 : (0:ℝ) ≤ lam * e := mul_nonneg (by linarith) (Nat.cast_nonneg e)
  have hY0 : (0:ℝ) < (Y:ℝ) * 300 := by linarith
  have hratio : (1:ℝ) ≤ (443 * 0.6777 * ((q:ℝ) * X'')) / ((Y:ℝ) * 300) := by
    rw [le_div_iff₀ hY0]; linarith
  have hq0 : (q:ℝ) ≠ 0 := by linarith
  have hW0 : (W:ℝ) ≠ 0 := by linarith
  have hYne : (Y:ℝ) ≠ 0 := by linarith
  have hl0 : (ell L : ℝ) ≠ 0 := hl.ne'
  have eq : (X'':ℝ) * lam * e / (300 * (ell L : ℝ) * W * Y) * 0.6777
      = lam * e / (443 * (W:ℝ) * q * (ell L : ℝ)) * ((443 * 0.6777 * ((q:ℝ) * X'')) / ((Y:ℝ) * 300)) := by
    field_simp <;> ring
  calc lam * e / (443 * (W:ℝ) * q * (ell L : ℝ))
      ≤ (X'':ℝ) * lam * e / (300 * (ell L : ℝ) * W * Y) * 0.6777 := by
        rw [eq]; exact le_mul_of_one_le_right (div_nonneg hlam0 hB0.le) hratio
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (div_nonneg (by
          have := mul_nonneg (mul_nonneg (Nat.cast_nonneg X'') (by linarith : (0:ℝ) ≤ lam)) (by linarith : (0:ℝ) ≤ e)
          linarith) hA0.le)

end ErdosStraus.Uniform
