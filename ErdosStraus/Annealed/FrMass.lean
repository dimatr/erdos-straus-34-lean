module

public import ErdosStraus.Annealed.FrBrun
public import ErdosStraus.Annealed.MassCondFull
public import ErdosStraus.Annealed.MassCondFull2
public import ErdosStraus.Annealed.WeightedPairs

@[expose] public section
/-!
# The conditional mass at the free-order parameters `Q = QF L = 2^{128ℓ}`, `E0 = E0F L = 2^{5ℓ}`

Roughness `QF L` (Brun's sieve, fraction `λ_K/(300ℓ)`) and cutoff `E0F L`:
* `GoodUF`, `goodDeF`: the good cofactors and the good `d` of a pair `(a, c)`;
* `condFam_of_goodF`, `TsetF`, `ScaleOKF` (the size conditions of Lemmas `lem:massprog`, `lem:wpairs`);
* `EsetF`, `blocksJ4F`, `boxTF`, `blocksT` (the triangle `x + x' < m` of `(a, c)` scales), `FamFullF`;
* `countT`: `Σ #J4F ≥ L³/53`; `scaleOK_blocksF`, `vPart_ge_twoF`, `mem_boxTF`;
-/

/-! ## The `D`-free part of the key-lemma bound -/

namespace ErdosStraus.Annealed

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73

end ErdosStraus.Annealed

namespace ErdosStraus.Free

set_option linter.unusedSectionVars false
variable [Numer]

open Finset ErdosStraus ErdosStraus.Params73 ErdosStraus.Sieve5 ErdosStraus.Region5 ErdosStraus.KeyLemmaB
  ErdosStraus.Annealed

/-! ## One progression -/

/-- Good values at `Q = QF L`: squarefree, `Q`-rough, `ω ≤ K₀`. -/
def GoodUF (L u : ℕ) : Prop :=
  Squarefree u ∧ Nat.Coprime u (∏ q ∈ Mertens.primesLe (QF L), q) ∧ u.primeFactors.card ≤ K0f L

instance (L : ℕ) : DecidablePred (GoodUF L) := fun u => by unfold GoodUF; infer_instance

/-- Good `d` in `[X, 2X)` along the progression `e ∣ Kacd − 1`. -/
def goodDeF (L a c e X : ℕ) : Finset ℕ :=
  (Ico X (2 * X)).filter (fun d => e ∣ Numer.K * a * c * d - 1 ∧ GoodUF L ((Numer.K * a * c * d - 1) / e))

/-- **Membership in the conditional family** at `Q = QF L`. -/
theorem condFam_of_goodF {Y L P0 E0 : ℕ} {r : ℤ} (t : Triple) (e : ℕ)
    (hY : 1 ≤ Y) (ha : Y ≤ t.a) (hc : Y ≤ t.c) (had : t.a ≤ t.d) (hcd : t.c ≤ t.d)
    (hg : Nat.gcd t.a t.c = 1) (hu : t.u ≤ 2 ^ L)
    (heP : e ∣ P0) (hP0 : P0 ≠ 0) (heE : e ≤ E0) (hcl : (e:ℤ) ∣ (t.a:ℤ) + r * t.c)
    (hdiv : e ∣ t.u) (hgood : GoodUF L (t.u / e))
    (hP0Q : ∀ p, p.Prime → p ∣ P0 → p ≤ QF L) :
    CondFam Y L (QF L) P0 E0 r t ∧ sPart P0 t = e ∧ vPart P0 t = t.u / e := by
  set v := t.u / e with hv
  have huv : t.u = e * v := (Nat.mul_div_cancel' hdiv).symm
  have hprod : ∀ p, p.Prime → p ≤ QF L → p ∣ v → False := by
    intro p hp hpQ hpv
    have h1 : p ∣ ∏ q ∈ Mertens.primesLe (QF L), q :=
      Finset.dvd_prod_of_mem _ (Mertens.mem_primesLe.mpr ⟨hpQ, hp⟩)
    have := Nat.dvd_gcd hpv h1
    rw [hgood.2.1] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hvP : Nat.Coprime v P0 := by
    apply Nat.coprime_of_dvd
    intro p hp hpv hpP
    exact hprod p hp (hP0Q p hp hpP) hpv
  have hs : sPart P0 t = e := by
    unfold sPart
    obtain ⟨f, hf⟩ := heP
    rw [huv, hf, Nat.gcd_mul_left]
    have : Nat.Coprime v f := Nat.Coprime.coprime_dvd_right (Dvd.intro_left e hf.symm) hvP
    rw [this, mul_one]
  have hvv : vPart P0 t = v := by unfold vPart; rw [hs]
  refine ⟨⟨adm0w_of t hY ha hc had hcd hg hu, by rw [hs]; exact heE, by rw [hs]; exact hcl, ?_⟩, hs, hvv⟩
  intro k hk2 hkQ hkv
  rw [hvv] at hkv
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  exact hprod _ hmp ((Nat.minFac_le (by omega)).trans hkQ) ((Nat.minFac_dvd k).trans hkv)

/-- The triples of one box and one `e`. -/
def TsetF (L A B X e : ℕ) (r : ℤ) : Finset Triple :=
  ((boxN A B).filter (fun p => (e:ℤ) ∣ (p.1:ℤ) + r * p.2 ∧ Nat.gcd p.1 p.2 = 1)).biUnion
    (fun p => (goodDeF L p.1 p.2 e X).image (fun d => (⟨p.1, p.2, d⟩ : Triple)))

/-- The numerical conditions on one scale `(A, B, X)` and one `e`: `[X, 2X)` is cut into sixteen intervals, each
carrying `⌊X/(16e)⌋` terms of the progression (Lemma `lem:massprog`), and the pairs satisfy Lemma `lem:wpairs`. -/
def ScaleOKF (L A B X e : ℕ) : Prop :=
  16 ∣ X ∧ 2 ^ J0F L ≤ X / 16 / e ∧
  (2 * Numer.K * (2 * A) * (2 * B) * X / e) * ((2 ^ 25 * ell L ^ 2) * (2 ^ 25 * ell L ^ 2))
    ≤ (X / 16 / e) * (X / 16 / e) ∧
  2 ^ 22 * (e:ℝ) * (2 + Real.log (2 * A)) ≤ A ∧ 2 ^ 22 * (e:ℝ) * (2 + Real.log (2 * A)) ≤ B ∧
  2 ^ 22 * (e:ℝ) ^ 2 ≤ B

/-! ## All scale boxes -/

/-- The `e`'s: `e ∣ P0`, `e ≤ E0F`, `(e, K) = 1`. -/
def EsetF (L P0 : ℕ) : Finset ℕ :=
  (Nat.divisors P0).filter (fun e => e ≤ E0F L ∧ Nat.Coprime e Numer.K)

/-- `d` scales: lower end `J0F + G + 5ℓ + 1 + s` (so that `X/e ≥ 2^{J0F+1}` for `e ≤ 2^{5ℓ}`). -/
def blocksJ4F (L s : ℕ) : Finset ℕ := Ico (J0F L + Gf L + 5 * ell L + 1 + s) (L - Hf L - s)

/-- One scale box, all `e`. -/
def boxTF (L P0 : ℕ) (r : ℤ) (i i' j : ℕ) : Finset Triple :=
  (EsetF L P0).biUnion (fun e => TsetF L (2 ^ i) (2 ^ i') (2 ^ j) e r)

/-- `Δ = L − H − J₁ − G − 4ℓ³` with `J₁ = J0F + 5ℓ + 1`. -/
def DeltaF (L : ℕ) : ℕ := L - Hf L - (J0F L + 5 * ell L + 1) - Gf L - 4 * ell L ^ 3
/-- `m = ⌊Δ/2⌋`. -/
def mF (L : ℕ) : ℕ := DeltaF L / 2

/-- The triangle `x + x' < m`. -/
def triT (m : ℕ) : Finset (ℕ × ℕ) := (range m ×ˢ range m).filter (fun xx => xx.1 + xx.2 < m)

/-- The `(a, c)` scales: `i = ℓ³ + x`, `i' = ℓ³ + x'`, `x + x' < m`. -/
def blocksT (L : ℕ) : Finset (ℕ × ℕ) :=
  (triT (mF L)).image (fun xx => (ell L ^ 3 + xx.1, ell L ^ 3 + xx.2))

theorem mem_blocksT {L : ℕ} {ii : ℕ × ℕ} (h : ii ∈ blocksT L) :
    ell L ^ 3 ≤ ii.1 ∧ ell L ^ 3 ≤ ii.2 ∧ ii.1 + ii.2 < 2 * ell L ^ 3 + mF L := by
  obtain ⟨xx, hxx, rfl⟩ := mem_image.mp h
  have := (mem_filter.mp hxx).2
  simp only
  omega

/-- **The family** at `Q = QF L`, `E0 = E0F L`: all scale boxes, all `e`. -/
def FamFullF (L P0 : ℕ) (r : ℤ) : Finset Triple :=
  (blocksT L).biUnion
    (fun ii => (blocksJ4F L (ii.1 + ii.2)).biUnion (fun j => boxTF L P0 r ii.1 ii.2 j))

/-! ## The count of scales -/

/-- `Σ_{x + x' < m} g(x + x') = Σ_{σ < m} (σ + 1) g(σ)`. -/
theorem tri_sum (g : ℕ → ℝ) : ∀ m : ℕ,
    ∑ xx ∈ triT m, g (xx.1 + xx.2) = ∑ σ ∈ range m, ((σ:ℝ) + 1) * g σ
  | 0 => by simp [triT]
  | m + 1 => by
    have hsplit : triT (m + 1) = triT m ∪ antidiagonal m := by
      ext ⟨x, x'⟩
      simp only [triT, mem_filter, mem_product, mem_range, mem_union, mem_antidiagonal]
      omega
    have hdisj : Disjoint (triT m) (antidiagonal m) := by
      rw [disjoint_left]
      rintro ⟨x, x'⟩ h1 h2
      simp only [triT, mem_filter, mem_antidiagonal] at h1 h2
      omega
    rw [hsplit, sum_union hdisj, tri_sum g m, sum_range_succ]
    congr 1
    have : ∀ xx ∈ antidiagonal m, g (xx.1 + xx.2) = g m := fun xx hxx => by
      rw [mem_antidiagonal.mp hxx]
    rw [sum_congr rfl this, sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast; ring

/-- `Σ_{σ<m} (σ + 1)(Δ − 2σ) = m(m + 1)(3Δ − 4m + 4)/6`. -/
theorem tri_closed (Δ : ℝ) : ∀ m : ℕ,
    ∑ σ ∈ range m, ((σ:ℝ) + 1) * (Δ - 2 * σ) = (m:ℝ) * (m + 1) * (3 * Δ - 4 * m + 4) / 6
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, tri_closed Δ m]; push_cast; ring

theorem J0F_le_poly (ℓ : ℕ) : 30 + ℓ + (128 * ℓ + 1) * rB ℓ ≤ 128 * ℓ ^ 2 + 5506 * ℓ + 73 := by
  have h1 : rB ℓ ≤ ℓ + 43 := by unfold rB; omega
  have h2 := Nat.mul_le_mul_left (128 * ℓ + 1) h1
  have h3 : (128 * ℓ + 1) * (ℓ + 43) = 128 * ℓ ^ 2 + 5505 * ℓ + 43 := by ring
  omega

theorem cube_le_powF : ∀ ℓ : ℕ, 24 ≤ ℓ → 1024 * ℓ ^ 3 ≤ 2 ^ ℓ := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h1 : k ^ 2 * 24 ≤ k ^ 2 * k := Nat.mul_le_mul_left (k ^ 2) hk
    have h2 : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
    have h3 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h4 : k ^ 3 = k ^ 2 * k := by ring
    omega

theorem quad_le_powF : ∀ ℓ : ℕ, 24 ≤ ℓ → 80 * (128 * ℓ ^ 2 + 5519 * ℓ + 141) ≤ 2 ^ ℓ := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h2 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

/-- `100 (H + J₁ + G + 4ℓ³) ≤ 23 L`, so `Δ ≥ 0.77 L`. -/
theorem DeltaF_ge {L : ℕ} (hL : 2 ^ 23 ≤ L) : 77 * L ≤ 100 * DeltaF L := by
  have hℓ := Sieve73.ell_ge_of_pow hL
  have hP := Mass73.pow_ell_le (L := L) (by have := Nat.one_le_two_pow (n := 23); omega)
  have hP2 : 2 ^ ell L ≤ 2 * L := by
    have : 2 ^ ell L = 2 * 2 ^ (ell L - 1) := by rw [← pow_succ']; congr 1
    omega
  have h1 := cube_le_powF (ell L) (by omega)
  have h2 := quad_le_powF (ell L) (by omega)
  have h3 := J0F_le_poly (ell L)
  unfold DeltaF Hf Gf J0F
  omega

/-- **`Σ_{(i,i')} #J4F ≥ L³/53`** (Proposition `prop:massF0`, counting scales). -/
theorem countT {L : ℕ} (hL : 2 ^ 23 ≤ L) :
    (L:ℝ) ^ 3 / 53 ≤ ∑ ii ∈ blocksT L, ((blocksJ4F L (ii.1 + ii.2)).card : ℝ) := by
  have hΔ := DeltaF_ge hL
  have hm : 2 * mF L ≤ DeltaF L ∧ DeltaF L ≤ 2 * mF L + 1 := by unfold mF; omega
  have hinj : Set.InjOn (fun xx : ℕ × ℕ => (ell L ^ 3 + xx.1, ell L ^ 3 + xx.2))
      (triT (mF L) : Set (ℕ × ℕ)) := by
    rintro ⟨x, x'⟩ _ ⟨y, y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]; omega
  rw [blocksT, sum_image hinj]
  have hcard : ∀ xx ∈ triT (mF L), ((DeltaF L : ℕ) : ℝ) - 2 * ((xx.1 + xx.2 : ℕ) : ℝ)
      ≤ ((blocksJ4F L ((ell L ^ 3 + xx.1) + (ell L ^ 3 + xx.2))).card : ℝ) := by
    intro xx hxx
    have hlt := (mem_filter.mp hxx).2
    unfold blocksJ4F
    rw [Nat.card_Ico]
    have e : L - Hf L - (ell L ^ 3 + xx.1 + (ell L ^ 3 + xx.2))
        - (J0F L + Gf L + 5 * ell L + 1 + (ell L ^ 3 + xx.1 + (ell L ^ 3 + xx.2)))
        = DeltaF L - 2 * (xx.1 + xx.2) := by unfold DeltaF; omega
    rw [e]
    have h2 : 2 * (xx.1 + xx.2) ≤ DeltaF L := by omega
    rw [Nat.cast_sub h2]; push_cast; linarith
  refine le_trans ?_ (sum_le_sum hcard)
  rw [tri_sum (fun σ => ((DeltaF L : ℕ) : ℝ) - 2 * (σ:ℝ)) (mF L), tri_closed]
  generalize hD : ((DeltaF L : ℕ) : ℝ) = Δ
  generalize hM : ((mF L : ℕ) : ℝ) = m
  have hLr : (2:ℝ) ^ 23 ≤ L := by exact_mod_cast hL
  have hΔr : 77 * (L:ℝ) ≤ 100 * Δ := by rw [← hD]; exact_mod_cast hΔ
  have hm1 : 2 * m ≤ Δ := by rw [← hD, ← hM]; exact_mod_cast hm.1
  have hm2 : Δ ≤ 2 * m + 1 := by rw [← hD, ← hM]; exact_mod_cast hm.2
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Δ - 2 * m := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hm0 : (1:ℝ) ≤ m := by nlinarith
  have hΔeq : Δ = 2 * m + u := by linarith
  -- `m(m+1)(3Δ − 4m + 4)/6 ≥ Δ³/24`
  have hcube : Δ ^ 3 / 24 ≤ m * (m + 1) * (3 * Δ - 4 * m + 4) / 6 := by
    rw [hΔeq]
    have hmu : 0 ≤ m * u := mul_nonneg (by linarith) hu0
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : u ^ 3 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hmu hu0]
  have hL3 : (L:ℝ) ^ 3 / 53 ≤ Δ ^ 3 / 24 := by
    have h077 : 0.77 * (L:ℝ) ≤ Δ := by linarith
    have hL0 : (0:ℝ) ≤ L := by linarith
    have : (0.77 * (L:ℝ)) ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (by positivity) h077 3
    have e : (0.77 * (L:ℝ)) ^ 3 = 0.456533 * (L:ℝ) ^ 3 := by ring
    have hL30 : (0:ℝ) ≤ (L:ℝ) ^ 3 := by positivity
    nlinarith
  linarith

/-- `2²² e (2 + log 2A) ≤ 2^m` from `2²² e (i + 3) ≤ 2^m`, `A = 2^i`. -/
theorem real_cond22 (e i m : ℕ) (P1 : 2 ^ 22 * e * (i + 3) ≤ 2 ^ m) :
    2 ^ 22 * (e:ℝ) * (2 + Real.log (2 * ((2 ^ i : ℕ) : ℝ))) ≤ ((2 ^ m : ℕ) : ℝ) := by
  have hlog : Real.log (2 * ((2 ^ i : ℕ) : ℝ)) ≤ (i:ℝ) + 1 := by
    have : (2:ℝ) * ((2 ^ i : ℕ) : ℝ) = (2:ℝ) ^ (i + 1) := by push_cast; ring
    rw [this, Real.log_pow]
    have := Params73.log_two_bounds.2
    have hi : (0:ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((i + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((i + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left this hi
      _ = (i:ℝ) + 1 := by push_cast; ring
  have hP : ((2 ^ 22 * e * (i + 3) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast P1
  have he0 : (0:ℝ) ≤ 2 ^ 22 * (e:ℝ) := by positivity
  calc 2 ^ 22 * (e:ℝ) * (2 + Real.log (2 * ((2 ^ i : ℕ) : ℝ))) ≤ 2 ^ 22 * (e:ℝ) * ((i:ℝ) + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) he0
    _ = ((2 ^ 22 * e * (i + 3) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := hP

/-- **The `ScaleOKF` conditions on the blocks** (`1 ≤ e ≤ 2^{5ℓ}`, `K ≤ 2^{3ℓ}`). -/
theorem scaleOK_blocksF {L i i' j e : ℕ} (hL : 2 ^ 23 ≤ L) (hK : Numer.K ≤ 2 ^ (3 * ell L))
    (hii : (i, i') ∈ blocksT L) (hj : j ∈ blocksJ4F L (i + i'))
    (he : 1 ≤ e) (heE : e ≤ E0F L) :
    ScaleOKF L (2 ^ i) (2 ^ i') (2 ^ j) e := by
  have hℓ := Sieve73.ell_ge_of_pow hL
  obtain ⟨i1, i1', hs⟩ := mem_blocksT hii
  simp only at i1 i1' hs
  obtain ⟨j1, j2⟩ := mem_Ico.mp hj
  have hmL : mF L ≤ DeltaF L := Nat.div_le_self _ _
  have hiL : i ≤ L := by unfold DeltaF at hmL; omega
  have hi3 := le_two_pow_succ hiL
  have hl2 : 24 * ell L ≤ ell L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hl3 : 24 * ell L ^ 2 ≤ ell L ^ 3 := by
    rw [show ell L ^ 3 = ell L * ell L ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
  have c1 : 6 * ell L + 23 ≤ ell L ^ 3 := by omega
  have c2 : 10 * ell L + 22 ≤ ell L ^ 3 := by omega
  have heE' : e ≤ 2 ^ (5 * ell L) := heE
  have P1 : 2 ^ 22 * e * (i + 3) ≤ 2 ^ ((ell L) ^ 3) := by
    calc 2 ^ 22 * e * (i + 3) ≤ 2 ^ 22 * 2 ^ (5 * ell L) * 2 ^ ((ell L) + 1) := by gcongr
      _ = 2 ^ (6 * ell L + 23) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((ell L) ^ 3) := Nat.pow_le_pow_right (by norm_num) c1
  have P2 : 2 ^ 22 * e ^ 2 ≤ 2 ^ ((ell L) ^ 3) := by
    calc 2 ^ 22 * e ^ 2 ≤ 2 ^ 22 * (2 ^ (5 * ell L)) ^ 2 := by gcongr
      _ = 2 ^ (10 * ell L + 22) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((ell L) ^ 3) := Nat.pow_le_pow_right (by norm_num) c2
  have hAi : 2 ^ ((ell L) ^ 3) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) i1
  have hAi' : 2 ^ ((ell L) ^ 3) ≤ 2 ^ i' := Nat.pow_le_pow_right (by norm_num) i1'
  have hJ0 : 70 + 4 * (ell L) ≤ J0F L + Gf L := by
    unfold J0F Gf
    have : 1 ≤ rB (ell L) := by unfold rB; omega
    have : 128 * ell L + 1 ≤ (128 * ell L + 1) * rB (ell L) := Nat.le_mul_of_pos_right _ this
    omega
  have hjl : 5 * ell L + 4 ≤ j := by omega
  have hZ : 2 ^ (j - (5 * ell L + 4)) ≤ 2 ^ j / 16 / e := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_div hjl (by norm_num), pow_add]
    exact Nat.div_le_div_left (by rw [mul_comm]; exact Nat.mul_le_mul_right 16 heE') (by omega)
  set Z := 2 ^ j / 16 / e with hZdef
  have hjs : 63 + 4 * (ell L) + (i + i') ≤ j - (5 * ell L + 4) := by omega
  have hZbig : 2 ^ (63 + 4 * (ell L) + (i + i')) ≤ Z :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hjs) hZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨2 ^ (j - 4), by rw [show (16:ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega⟩
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hZ
  · set m := 2 * Numer.K * (2 * 2 ^ i) * (2 * 2 ^ i') with hm
    set C := (2 ^ 25 * (ell L) ^ 2) * (2 ^ 25 * (ell L) ^ 2) with hCdef
    show m * 2 ^ j / e * C ≤ Z * Z
    have hX : 2 ^ j ≤ 16 * e * (Z + 1) := by
      have h1 := (Nat.lt_mul_div_succ (2 ^ j) (show 0 < 16 * e by omega)).le
      rw [← Nat.div_div_eq_div_mul] at h1
      exact h1
    have hmX : m * 2 ^ j / e ≤ 16 * m * (Z + 1) := by
      calc m * 2 ^ j / e ≤ (e * (16 * m * (Z + 1))) / e := by
            apply Nat.div_le_div_right
            calc m * 2 ^ j ≤ m * (16 * e * (Z + 1)) := Nat.mul_le_mul_left m hX
              _ = e * (16 * m * (Z + 1)) := by ring
        _ = 16 * m * (Z + 1) := Nat.mul_div_cancel_left _ (by omega)
    have hl4 : (ell L) ^ 4 ≤ 2 ^ ((ell L) + 5) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by norm_num : 4 ≤ 6)) (pow6_le (ell L) (by omega))
    have h2mC : 32 * m * C ≤ 2 ^ (63 + 4 * (ell L) + (i + i')) := by
      calc 32 * m * C = 2 ^ 58 * Numer.K * (2 ^ i * 2 ^ i') * (ell L) ^ 4 := by rw [hm, hCdef]; ring
        _ ≤ 2 ^ 58 * 2 ^ (3 * (ell L)) * (2 ^ i * 2 ^ i') * 2 ^ ((ell L) + 5) := by gcongr
        _ = 2 ^ (63 + 4 * (ell L) + (i + i')) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hZ1 : 1 ≤ Z := le_trans Nat.one_le_two_pow hZbig
    calc m * 2 ^ j / e * C ≤ 16 * m * (Z + 1) * C := Nat.mul_le_mul_right C hmX
      _ ≤ 16 * m * (2 * Z) * C := by gcongr; omega
      _ = (32 * m * C) * Z := by ring
      _ ≤ Z * Z := Nat.mul_le_mul_right _ (h2mC.trans hZbig)
  · exact (real_cond22 e i _ P1).trans (by exact_mod_cast hAi)
  · exact (real_cond22 e i _ P1).trans (by exact_mod_cast hAi')
  · have : ((2 ^ 22 * e ^ 2 : ℕ) : ℝ) ≤ (((2 ^ i' : ℕ) : ℕ) : ℝ) := by exact_mod_cast P2.trans hAi'
    push_cast at this ⊢; norm_num at this ⊢; exact this

/-- A family triple with `Y = 2^{ℓ³}` and `E0 = 2^{5ℓ}` has `v ≥ 2`. -/
theorem vPart_ge_twoF {L Q P0 : ℕ} {r : ℤ} (hL : 2 ^ 23 ≤ L) (τ : Triple)
    (hτ : CondFam (Yf L) L Q P0 (E0F L) r τ) : 2 ≤ vPart P0 τ := by
  have hℓ := Sieve73.ell_ge_of_pow hL
  have hA := hτ.1
  have hu := u_eq τ hA
  have hvs := vPart_mul_sPart P0 τ
  have hs := hτ.2.1
  have hc : 1 ≤ τ.c := hA.hY.trans hA.hc
  have hd : 1 ≤ τ.d := (hA.hY.trans hA.ha).trans hA.had
  have h4 : 4 * τ.a ≤ Numer.K * τ.a * τ.c * τ.d := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right τ.a Numer.hK) hc) hd
    simpa using this
  have hYa : 2 ^ (ell L ^ 3) ≤ τ.a := hA.ha
  have hE : 2 ^ (5 * ell L) ≤ 2 ^ (ell L ^ 3) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have h2 : 24 * ell L ≤ ell L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : 24 * ell L ^ 2 ≤ ell L ^ 3 := by
      rw [show ell L ^ 3 = ell L * ell L ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hs' : sPart P0 τ ≤ 2 ^ (5 * ell L) := hs
  have h1 : 1 ≤ 2 ^ (5 * ell L) := Nat.one_le_two_pow
  by_contra hlt
  push_neg at hlt
  have : vPart P0 τ * sPart P0 τ ≤ 1 * sPart P0 τ := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mem_boxTF {L P0 : ℕ} {r : ℤ} {i i' j : ℕ} {τ : Triple} (h : τ ∈ boxTF L P0 r i i' j) :
    (2 ^ i ≤ τ.a ∧ τ.a < 2 * 2 ^ i) ∧ (2 ^ i' ≤ τ.c ∧ τ.c < 2 * 2 ^ i') ∧
      (2 ^ j ≤ τ.d ∧ τ.d < 2 * 2 ^ j) := by
  obtain ⟨e, -, hτ⟩ := mem_biUnion.mp h
  obtain ⟨p, hp, hτ'⟩ := mem_biUnion.mp hτ
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hτ'
  obtain ⟨hpb, -⟩ := mem_filter.mp hp
  obtain ⟨ha, hc⟩ := mem_product.mp hpb
  obtain ⟨hdI, -⟩ := mem_filter.mp hd
  exact ⟨mem_Ico.mp ha, mem_Ico.mp hc, mem_Ico.mp hdI⟩

/-! ## Pruning -/

end ErdosStraus.Free
