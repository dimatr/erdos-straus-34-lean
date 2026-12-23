module

public import ErdosStraus.Mertens5
public import ErdosStraus.Annealed.DivSumGain

@[expose] public section
/-!
# Mertens from below, with an exact head (Lemma `lem:mertlow`)

The primes up to `100` are handled exactly, with upper bounds `log p ≤ (s/r) log 2` from `p^r ≤ 2^s`
(`log_le_q`, `qu`):
* `S0_le`: `Σ_{p≤100} log p/p ≤ 3.39`; `c1_le`: `Σ_{p≤100} log p/(p(p−1)) ≤ 0.749`; `tail_logsq`: the tail
  `Σ_{m>100} log m/(m(m−1)) ≤ (log 101 + 1)/100 ≤ 0.0563`;
* `mertens1_lower'` (a): `Σ_{p≤n} log p/p ≥ log n − 1.81` for `n ≥ 1`;
* `tail_recip_ge` (b): `Σ_{100<p≤z} 1/p ≥ log log z − log log 101 − 0.131` for `z ≥ 101` (`tail_recip_lower`);
* `prod_one_add_ge` (c): `Π_{p≤z}(1 + 1/p) ≥ 0.95 log z` for `z ≥ 101`.
-/
namespace ErdosStraus.Mertens6

open Finset Real ErdosStraus.Mertens ErdosStraus.Mertens2 ErdosStraus.Mertens3 ErdosStraus.Mertens5
  ErdosStraus.Annealed.MertensUpper ErdosStraus.Annealed.DivSumGain

/-- `log p ≤ (s/r) log 2` from `p^r ≤ 2^s`. -/
theorem log_le_q (p r s : ℕ) (hp : 0 < p) (hr : 0 < r) (h : p ^ r ≤ 2 ^ s) :
    Real.log (p:ℝ) ≤ (s:ℝ) / r * Real.log 2 := by
  have h1 : (p:ℝ) ^ r ≤ (2:ℝ) ^ s := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hr']; linarith

/-- The rational `s/r` with `p^r ≤ 2^s` used for each prime `p ≤ 100`. -/
def qu : ℕ → ℚ
  | 2 => 1/1
  | 3 => 8/5
  | 5 => 7/3
  | 7 => 31/11
  | 11 => 7/2
  | 13 => 26/7
  | 17 => 45/11
  | 19 => 17/4
  | 23 => 50/11
  | 29 => 39/8
  | 31 => 5/1
  | 37 => 47/9
  | 41 => 59/11
  | 43 => 38/7
  | 47 => 50/9
  | 53 => 23/4
  | 59 => 53/9
  | 61 => 6/1
  | 67 => 73/12
  | 71 => 37/6
  | 73 => 31/5
  | 79 => 19/3
  | 83 => 32/5
  | 89 => 13/2
  | 97 => 33/5
  | _ => 0

theorem log_le_qu : ∀ p ∈ primesLe 100, Real.log (p:ℝ) ≤ ((qu p : ℚ) : ℝ) * Real.log 2 := by
  intro p hp
  rw [primes100] at hp
  simp only [Finset.mem_mk, Multiset.mem_coe, L100, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [qu] using log_le_q 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 3 5 8 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 5 3 7 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 7 11 31 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 11 2 7 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 13 7 26 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 17 11 45 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 19 4 17 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 23 11 50 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 29 8 39 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 31 1 5 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 37 9 47 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 41 11 59 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 43 7 38 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 47 9 50 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 53 4 23 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 59 9 53 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 61 1 6 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 67 12 73 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 71 6 37 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 73 5 31 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 79 3 19 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 83 5 32 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 89 2 13 (by norm_num) (by norm_num) (by norm_num)
  · simpa [qu] using log_le_q 97 5 33 (by norm_num) (by norm_num) (by norm_num)

/-- **`S(100) = Σ_{p≤100} log p/p ≤ 3.39`.** -/
theorem S0_le : ∑ p ∈ primesLe 100, Real.log (p:ℝ) / p ≤ 3.39 := by
  have hterm : ∀ p ∈ primesLe 100, Real.log (p:ℝ) / p ≤ ((qu p : ℚ) : ℝ) * Real.log 2 / p :=
    fun p hp => div_le_div_of_nonneg_right (log_le_qu p hp) (Nat.cast_nonneg _)
  refine (sum_le_sum hterm).trans ?_
  have hre : ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) * Real.log 2 / p
      = (∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / p) * Real.log 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun p _ => by ring)
  have hq : ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / p ≤ 4.882 := by
    rw [primes100]
    simp only [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe, L100, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num [qu]
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / p := by
    apply sum_nonneg; intro p hp
    have := (le_trans (Real.log_nonneg (by
      have := (mem_primesLe.mp hp).2.two_le; exact_mod_cast (show 1 ≤ p by omega))) (log_le_qu p hp))
    exact div_nonneg (nonneg_of_mul_nonneg_left this hl0) (Nat.cast_nonneg _)
  rw [hre]; nlinarith

/-- **`Σ_{p≤100} log p/(p(p−1)) ≤ 0.749`.** -/
theorem c1_le : ∑ p ∈ primesLe 100, Real.log (p:ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) ≤ 0.749 := by
  have hpos : ∀ p ∈ primesLe 100, (0:ℝ) < (p:ℝ) * ((p:ℝ) - 1) := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (mem_primesLe.mp hp).2.two_le
    nlinarith
  have hterm : ∀ p ∈ primesLe 100, Real.log (p:ℝ) / ((p:ℝ) * ((p:ℝ) - 1))
      ≤ ((qu p : ℚ) : ℝ) * Real.log 2 / ((p:ℝ) * ((p:ℝ) - 1)) :=
    fun p hp => div_le_div_of_nonneg_right (log_le_qu p hp) (hpos p hp).le
  refine (sum_le_sum hterm).trans ?_
  have hre : ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) * Real.log 2 / ((p:ℝ) * ((p:ℝ) - 1))
      = (∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1))) * Real.log 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun p _ => by ring)
  have hq : ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) ≤ 1.0795 := by
    rw [primes100]
    simp only [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe, L100, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    norm_num [qu]
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ ∑ p ∈ primesLe 100, ((qu p : ℚ) : ℝ) / ((p:ℝ) * ((p:ℝ) - 1)) := by
    apply sum_nonneg; intro p hp
    have := (le_trans (Real.log_nonneg (by
      have := (mem_primesLe.mp hp).2.two_le; exact_mod_cast (show 1 ≤ p by omega))) (log_le_qu p hp))
    exact div_nonneg (nonneg_of_mul_nonneg_left this hl0) (hpos p hp).le
  rw [hre]; nlinarith

/-- The telescoping step `log(k+1)/((k+1)k) ≤ G(k) − G(k+1)`, `G(k) = (log(k+1) + 1)/k`
(summation by parts: `(k − 1) log(1 + 1/k) ≤ 1`). -/
theorem log_div_sq_step1 (k : ℝ) (hk : 1 ≤ k) :
    Real.log (k + 1) / ((k + 1) * k)
      ≤ (Real.log (k + 1) + 1) / k - (Real.log (k + 1 + 1) + 1) / (k + 1) := by
  have hk0 : 0 < k := by linarith
  have h1 : Real.log ((k + 1 + 1) / (k + 1)) ≤ (k + 1 + 1) / (k + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have e : (k + 1 + 1) / (k + 1) - 1 = 1 / (k + 1) := by field_simp <;> ring
  rw [e] at h1
  have h2 : k * (Real.log (k + 1 + 1) - Real.log (k + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hk0.le
    have e2 : k * (1 / (k + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    linarith
  rw [div_sub_div _ _ hk0.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  nlinarith [mul_pos hk0 (show (0:ℝ) < k + 1 by linarith)]

/-- `Σ_{101 ≤ m < N+101} log m/(m(m−1)) ≤ G(100) − G(N+100)`, `G(k) = (log(k+1) + 1)/k`. -/
theorem tail_logsq : ∀ N : ℕ,
    ∑ m ∈ Ico 101 (N + 101), Real.log m / ((m:ℝ) * ((m:ℝ) - 1))
      ≤ (Real.log 101 + 1) / 100 - (Real.log ((N:ℝ) + 100 + 1) + 1) / ((N:ℝ) + 100)
  | 0 => by norm_num
  | N + 1 => by
    rw [show N + 1 + 101 = (N + 101) + 1 by omega, sum_Ico_succ_top (by omega)]
    have ih := tail_logsq N
    have hs := log_div_sq_step1 ((N:ℝ) + 100) (by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith)
    have e1 : ((N + 101 : ℕ) : ℝ) = (N:ℝ) + 100 + 1 := by push_cast; ring
    rw [e1, show (N:ℝ) + 100 + 1 - 1 = (N:ℝ) + 100 by ring]
    push_cast
    have e2 : (N:ℝ) + 1 + 100 = (N:ℝ) + 100 + 1 := by ring
    rw [e2]
    linarith

/-- **`Σ_{p≤n} log p/(p(p−1)) ≤ 0.749 + 0.0563`.** -/
theorem sum_log_div_sq_le' (n : ℕ) :
    ∑ p ∈ primesLe n, Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) ≤ 0.8053 := by
  have hnn : ∀ p : ℕ, 2 ≤ p → 0 ≤ Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  rw [← sum_filter_add_sum_filter_not (primesLe n) (fun p => p ≤ 100)]
  have h1 : ∑ p ∈ (primesLe n).filter (fun p => p ≤ 100), Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) ≤ 0.749 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) c1_le
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact mem_primesLe.mpr ⟨h2, (mem_primesLe.mp h1).2⟩
    · intro p hp _; exact hnn p (mem_primesLe.mp hp).2.two_le
  have h2 : ∑ p ∈ (primesLe n).filter (fun p => ¬ p ≤ 100), Real.log p / ((p:ℝ) * ((p:ℝ) - 1))
      ≤ 0.0563 := by
    have hsub : (primesLe n).filter (fun p => ¬ p ≤ 100) ⊆ Ico 101 (n + 101) := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨by omega, by have := (mem_primesLe.mp h1).1; omega⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m (by
      have := (mem_Ico.mp hm).1; omega))) ?_
    have ht := tail_logsq n
    have hG : 0 ≤ (Real.log ((n:ℝ) + 100 + 1) + 1) / ((n:ℝ) + 100) := by
      have : 0 ≤ Real.log ((n:ℝ) + 100 + 1) := Real.log_nonneg (by
        have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
      positivity
    have hl := Real.log_two_lt_d9
    have h101 : Real.log 101 ≤ 20 / 3 * Real.log 2 := by
      simpa using log_le_q 101 3 20 (by norm_num) (by norm_num) (by norm_num)
    have : (Real.log 101 + 1) / 100 ≤ 0.0563 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  linarith

/-- **Mertens' first theorem from below** (Lemma `lem:mertlow`(a)): `log n − 1.81 ≤ Σ_{p ≤ n} log p/p`, `n ≥ 1`. -/
theorem mertens1_lower' (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 1.81 ≤ ∑ p ∈ primesLe n, Real.log p / p := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge n
  have h2 := log_factorial_le_legendre n
  have h3 := sum_log_div_sq_le' n
  have e : ∑ p ∈ primesLe n, (n:ℝ) / ((p:ℝ) - 1) * Real.log p
      = n * (∑ p ∈ primesLe n, Real.log p / p + ∑ p ∈ primesLe n, Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_primesLe.mp hp).2.two_le
    have hp0 : (p:ℝ) ≠ 0 := by positivity
    have hp1 : (p:ℝ) - 1 ≠ 0 := by intro h; linarith
    field_simp <;> ring
  rw [e] at h2
  have h4 : (n:ℝ) * (Real.log n - 1.81) ≤ n * ∑ p ∈ primesLe n, Real.log p / p := by nlinarith
  exact le_of_mul_le_mul_left h4 hnr

/-- `log 101 ≥ (73/11) log 2`. -/
theorem log101_ge : 73 / 11 * Real.log 2 ≤ Real.log 101 := by
  have := log_ge 101 11 73 (by norm_num) (by norm_num)
  simpa using this

/-- `log 101 ≤ (20/3) log 2`. -/
theorem log101_le : Real.log 101 ≤ 20 / 3 * Real.log 2 := by
  have := log_le_q 101 3 20 (by norm_num) (by norm_num) (by norm_num)
  simpa using this

/-- **`Σ_{100<p≤z} 1/p ≥ log log z − log log 101 + 1 − c/log 101 − 1/(100 log² 101)`** with `c = 5.2`. -/
theorem tail_recip_lower (z : ℕ) (hz : 101 ≤ z) :
    Real.log (Real.log z) - Real.log (Real.log 101) + 1 - 5.2 / Real.log 101
        - 1 / (100 * Real.log 101 ^ 2)
      ≤ ∑ p ∈ (primesLe z).filter (fun p => 100 < p), (1:ℝ) / p := by
  obtain ⟨N, rfl⟩ : ∃ N, z = N + 2 := ⟨z - 2, by omega⟩
  have hN : 99 ≤ N := by omega
  set c : ℝ := 5.2 with hc
  set l : ℝ := Real.log 101 with hl
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  set g : ℕ → ℝ := fun p => if 100 < p then Real.log p / p else 0 with hg
  set a : ℕ → ℝ := fun i => if Nat.Prime (i + 2) then g (i + 2) else 0 with ha
  set b : ℕ → ℝ := fun i => 1 / Real.log (i + 2 : ℕ) with hb
  set U : ℕ → ℝ := fun i => if i < 99 then 0 else Real.log (i + 2 : ℕ) - c with hU
  have hlogpos : ∀ i : ℕ, 0 < Real.log (i + 2 : ℕ) := fun i =>
    Real.log_pos (by exact_mod_cast (show 1 < i + 2 by omega))
  have hsum : ∑ p ∈ (primesLe (N + 2)).filter (fun p => 100 < p), (1:ℝ) / p
      = ∑ i ∈ range (N + 1), a i * b i := by
    rw [sum_filter, sum_primesLe_shift]
    apply sum_congr rfl; intro i _
    simp only [a, b, g]
    split_ifs with hp h1
    · have h4 : Real.log ((i + 2 : ℕ) : ℝ) ≠ 0 := (hlogpos i).ne'
      have h3 : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at h3 h4 ⊢
      field_simp
    · ring
    · ring
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p; simp only [g]; split_ifs with h
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))) (Nat.cast_nonneg _)
    · exact le_rfl
  have hP : ∀ k ≤ N, U k ≤ ∑ i ∈ range (k + 1), a i := by
    intro k _
    have e := sum_primesLe_shift g k
    rw [← e]
    by_cases hk : k < 99
    · simp only [U, if_pos hk]
      exact sum_nonneg fun p _ => hg0 p
    · simp only [U, if_neg hk]
      have h1 := mertens1_lower' (k + 2) (by omega)
      have h0 := S0_le
      have hsplit := sum_filter_add_sum_filter_not (primesLe (k + 2)) (fun p => 100 < p)
        (fun p => Real.log (p:ℝ) / p)
      rw [low_eq (k + 2) (by omega)] at hsplit
      have hg' : ∑ p ∈ primesLe (k + 2), g p
          = ∑ p ∈ (primesLe (k + 2)).filter (fun p => 100 < p), Real.log (p:ℝ) / p := by
        simp only [g]; rw [sum_filter]
      rw [hg']; push_cast at h1 ⊢; linarith
  have hbm : ∀ k, b (k + 1) ≤ b k := by
    intro k; simp only [b]
    apply div_le_div_of_nonneg_left (by norm_num) (hlogpos k)
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hb0 : ∀ k, 0 ≤ b k := fun k => by simp only [b]; exact (div_pos one_pos (hlogpos k)).le
  have hab := abel_ge a b U N hbm hb0 hP
  set Φ : ℕ → ℝ := fun k => Real.log (Real.log (max k 99 + 2 : ℕ)) + c * b (max k 99)
    + 1 / (((max k 99 : ℕ) : ℝ) + 1) / l ^ 2 with hΦ
  have hterm : ∀ k, Φ (k + 1) - Φ k ≤ U k * (b k - b (k + 1)) := by
    intro k
    by_cases hk : k < 99
    · simp only [U, if_pos hk, Φ]
      rw [max_eq_right (by omega : k + 1 ≤ 99), max_eq_right (by omega : k ≤ 99)]; simp
    · simp only [U, if_neg hk, Φ]
      rw [max_eq_left (by omega : 99 ≤ k + 1), max_eq_left (by omega : 99 ≤ k)]
      have hk0 := hlogpos k
      have hk1 := hlogpos (k + 1)
      have hle : Real.log (k + 2 : ℕ) ≤ Real.log (k + 1 + 2 : ℕ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have hlk : l ≤ Real.log (k + 2 : ℕ) :=
        Real.log_le_log (by norm_num) (by push_cast; have : (99:ℝ) ≤ k := by exact_mod_cast (by omega : 99 ≤ k)
                                          linarith)
      have e : Real.log (k + 2 : ℕ) * (b k - b (k + 1))
          = 1 - Real.log (k + 2 : ℕ) / Real.log (k + 1 + 2 : ℕ) := by
        simp only [b]
        rw [mul_sub, mul_one_div_cancel hk0.ne', mul_one_div]
      have hkr : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hd : Real.log (k + 1 + 2 : ℕ) - Real.log (k + 2 : ℕ) ≤ 1 / ((k:ℝ) + 2) := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((k + 1 + 2 : ℕ) : ℝ) / (k + 2 : ℕ) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h
        have : ((k + 1 + 2 : ℕ) : ℝ) / (k + 2 : ℕ) - 1 = 1 / ((k:ℝ) + 2) := by
          push_cast; field_simp <;> ring
        linarith
      have hs := step_ineq hl0 hlk hle hd
      have hsq : (1 / ((k:ℝ) + 2)) ^ 2 ≤ 1 / ((k:ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_pow, one_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcs : (1 / ((k:ℝ) + 2)) ^ 2 / l ^ 2
          ≤ 1 / ((k:ℝ) + 1) / l ^ 2 - 1 / (((k + 1 : ℕ) : ℝ) + 1) / l ^ 2 := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hsq (by positivity)
      rw [sub_mul, e]
      have hbk : c * (b k - b (k + 1)) = c * b k - c * b (k + 1) := by ring
      push_cast at hs hcs ⊢
      nlinarith
  have hs1 : Φ N - Φ 0 ≤ ∑ k ∈ range N, U k * (b k - b (k + 1)) := by
    calc Φ N - Φ 0 = ∑ k ∈ range N, (Φ (k + 1) - Φ k) := (sum_range_sub Φ N).symm
      _ ≤ _ := sum_le_sum fun k _ => hterm k
  have hΦN : Φ N = Real.log (Real.log (N + 2 : ℕ)) + c * b N + 1 / ((N:ℝ) + 1) / l ^ 2 := by
    simp only [Φ]; rw [max_eq_left hN]
  have hΦ0 : Φ 0 = Real.log l + c * (1 / l) + 1 / 100 / l ^ 2 := by
    simp only [Φ, b, hl]; rw [max_eq_right (by omega)]; norm_num
  have hlast : U N * b N = 1 - c * b N := by
    simp only [U, if_neg (show ¬ N < 99 by omega), b]
    rw [sub_mul, mul_one_div_cancel (hlogpos N).ne']
  rw [hsum]
  rw [hΦN, hΦ0] at hs1
  have hNl : 0 ≤ 1 / ((N:ℝ) + 1) / l ^ 2 := by positivity
  have e1 : c / l = c * (1 / l) := by ring
  have e2 : 1 / (100 * l ^ 2) = 1 / 100 / l ^ 2 := by field_simp
  rw [e2]
  rw [hlast] at hab
  clear_value Φ U b a g l c
  linarith

/-- `exp 0.1361 ≤ 1.1459` (Taylor with remainder). -/
theorem exp_01361_le : Real.exp 0.1361 ≤ 1.1459 := by
  have h := Real.exp_bound (x := 0.1361) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_pos] at h
  have := (abs_le.mp h).2
  linarith

/-- **Lemma `lem:mertlow`(b):** `Σ_{100<p≤z} 1/p ≥ log(log z/log 101) − 0.131` for integers `z ≥ 101`. -/
theorem tail_recip_ge (z : ℕ) (hz : 101 ≤ z) :
    Real.log (Real.log z) - Real.log (Real.log 101) - 0.131
      ≤ ∑ p ∈ (primesLe z).filter (fun p => 100 < p), (1:ℝ) / p := by
  have h := tail_recip_lower z hz
  have hl2 := Real.log_two_gt_d9
  have hlo := log101_ge
  have hl46 : 4.5999 ≤ Real.log 101 := by nlinarith
  have hl0 : 0 < Real.log 101 := by linarith
  have h1 : 5.2 / Real.log 101 ≤ 5.2 / 4.5999 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl46
  have h2 : 1 / (100 * Real.log 101 ^ 2) ≤ 1 / (100 * 4.5999 ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h1' : 5.2 / Real.log 101 ≤ 1.13046 := h1.trans (by norm_num)
  have h2' : 1 / (100 * Real.log 101 ^ 2) ≤ 0.000473 := h2.trans (by norm_num)
  linarith

/-- `log(1 + t) ≥ t − 0.51 t²` for `0 ≤ t ≤ 1/101`. -/
theorem log_one_add_ge' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 101) : t - 0.51 * t ^ 2 ≤ Real.log (1 + t) := by
  have ht : |(-t)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le ht 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg, abs_of_nonneg h0] at h
  have hb := (abs_le.mp h).1
  have hden : 0 < 1 - t := by linarith
  have h3 : t ^ (2 + 1) / (1 - t) ≤ 0.01 * t ^ 2 := by
    rw [div_le_iff₀ hden]
    have : t ^ (2 + 1) = t * t ^ 2 := by ring
    rw [this]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  norm_num at hb h3 ⊢
  nlinarith

/-- `Π_{p≤100}(1 + 1/p) ≥ 5.0618`. -/
theorem P1_ge : (5.0618:ℝ) ≤ ∏ p ∈ primesLe 100, (1 + (1:ℝ) / p) := by
  rw [primes100]
  simp only [Finset.prod_mk, Multiset.map_coe, Multiset.prod_coe, L100, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  norm_num

/-- **`Π_{p≤z}(1 + 1/p) ≥ 0.95 log z`** for integers `z ≥ 101`. -/
theorem prod_one_add_ge (z : ℕ) (hz : 101 ≤ z) :
    0.95 * Real.log z ≤ ∏ p ∈ primesLe z, (1 + 1 / (p:ℝ)) := by
  have hl2 := Real.log_two_gt_d9
  have hl2u := Real.log_two_lt_d9
  set l : ℝ := Real.log 101 with hl
  have hlo := log101_ge
  have hhi := log101_le
  have hl0 : 0 < l := by rw [hl]; linarith
  have hzr : (101:ℝ) ≤ z := by exact_mod_cast hz
  have hlz : l ≤ Real.log z := Real.log_le_log (by norm_num) hzr
  have hlz0 : 0 < Real.log z := by linarith
  rw [← prod_filter_mul_prod_filter_not (primesLe z) (fun p => 100 < p)]
  rw [low_eq z (by omega)]
  set T := (primesLe z).filter (fun p => 100 < p)
  have hT : ∀ p ∈ T, 101 ≤ p := fun p hp => (mem_filter.mp hp).2
  have hpos : ∀ p ∈ T, 0 < 1 + 1 / (p:ℝ) := fun p _ => by positivity
  -- `log Π_T(1 + 1/p) ≥ Σ_T 1/p − 0.51 Σ_T 1/p²`
  have hlog : ∑ p ∈ T, ((1:ℝ) / p - 0.51 * ((1:ℝ) / p) ^ 2)
      ≤ Real.log (∏ p ∈ T, (1 + 1 / (p:ℝ))) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    apply sum_le_sum; intro p hp
    have hp : (101:ℝ) ≤ p := by exact_mod_cast hT p hp
    apply log_one_add_ge' (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [sum_sub_distrib, ← mul_sum] at hlog
  have hsq : ∑ p ∈ T, ((1:ℝ) / p) ^ 2 ≤ 1 / 100 := by
    have hsub : T ⊆ Ico 101 (z + 1) := fun p hp =>
      mem_Ico.mpr ⟨hT p hp, by have := (mem_primesLe.mp (mem_filter.mp hp).1).1; omega⟩
    have h := inv_sq_tail5' 100 (z + 1) (by norm_num)
    calc ∑ p ∈ T, ((1:ℝ) / p) ^ 2 = ∑ p ∈ T, (1:ℝ) / ((p:ℝ) * p) := by
          apply sum_congr rfl; intro p _; rw [div_pow, one_pow, sq]
      _ ≤ ∑ q ∈ Ico 101 (z + 1), (1:ℝ) / ((q:ℝ) * q) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / 100 := by simpa using h
  have hrec := tail_recip_ge z hz
  have key : Real.log (Real.log z) - Real.log l - 0.1361
      ≤ Real.log (∏ p ∈ T, (1 + 1 / (p:ℝ))) := by
    have : (0.51:ℝ) * (1 / 100) ≤ 0.0051 := by norm_num
    nlinarith
  have hP := prod_pos hpos
  have hTlow : Real.log z / l * Real.exp (-0.1361) ≤ ∏ p ∈ T, (1 + 1 / (p:ℝ)) := by
    calc Real.log z / l * Real.exp (-0.1361)
        = Real.exp (Real.log (Real.log z) - Real.log l - 0.1361) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_sub, Real.exp_log hlz0, Real.exp_log hl0]
      _ ≤ Real.exp (Real.log (∏ p ∈ T, (1 + 1 / (p:ℝ)))) := Real.exp_le_exp.mpr key
      _ = _ := Real.exp_log hP
  have hexp : 0.8726 ≤ Real.exp (-0.1361) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have := exp_01361_le
    nlinarith
  have hP1 := P1_ge
  have hl621 : l ≤ 4.621 := by rw [hl]; nlinarith
  have hratio : 0.95 * Real.log z ≤ 5.0618 * (Real.log z / l * 0.8726) := by
    have e : 5.0618 * (Real.log z / l * 0.8726) = (5.0618 * 0.8726 * Real.log z) / l := by
      field_simp <;> ring
    rw [e, le_div_iff₀ hl0]
    nlinarith
  have hT0 : 0 ≤ Real.log z / l * Real.exp (-0.1361) := by positivity
  calc 0.95 * Real.log z ≤ 5.0618 * (Real.log z / l * 0.8726) := hratio
    _ ≤ 5.0618 * (Real.log z / l * Real.exp (-0.1361)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by norm_num)
    _ ≤ (∏ p ∈ primesLe 100, (1 + (1:ℝ) / p)) * ∏ p ∈ T, (1 + 1 / (p:ℝ)) :=
        mul_le_mul hP1 hTlow (by positivity) (by linarith)
    _ = _ := by rw [mul_comm]

end ErdosStraus.Mertens6
