module

public import Shepp526.Basic

@[expose] public section

/-!
# Per-arc kernel bounds

For `0 ≤ r ≤ 1/4`, `t ≥ 0` and `u = (r - t)⁺`:
`(1 - r)² exp (u - 5 r²) ≤ q r t ≤ (1 - r)² exp (u + 4 r²)`, and products of these.
-/

open MeasureTheory Set Filter

namespace Shepp526

lemma q_eq {r t : ℝ} : q r t = 1 - 2 * r + max (r - t) 0 := by
  unfold q
  rcases le_total t r with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

lemma q_lower {r t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 4) (ht : 0 ≤ t) :
    (1 - r) ^ 2 * Real.exp (max (r - t) 0 - 5 * r ^ 2) ≤ q r t := by
  set u := max (r - t) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  have hur : u ≤ r := max_le (by linarith) h0
  have hA : Real.exp u * (1 - u) ≤ 1 := by
    have := Real.add_one_le_exp (-u)
    have h := Real.exp_pos u
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hB : Real.exp (-(5 * r ^ 2)) * (1 + 5 * r ^ 2) ≤ 1 := by
    have := Real.add_one_le_exp (5 * r ^ 2)
    calc Real.exp (-(5 * r ^ 2)) * (1 + 5 * r ^ 2)
        ≤ Real.exp (-(5 * r ^ 2)) * Real.exp (5 * r ^ 2) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hpoly : (1 - r) ^ 2 ≤ (1 - 2 * r + u) * (1 - u) * (1 + 5 * r ^ 2) := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.2 hur), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hur),
      mul_nonneg (mul_nonneg h0 h0) hu0, mul_nonneg (mul_nonneg hu0 hu0) (mul_nonneg h0 h0),
      mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 (sub_nonneg.2 h1))]
  have hq : q r t = 1 - 2 * r + u := q_eq
  rw [hq, show u - 5 * r ^ 2 = u + -(5 * r ^ 2) by ring, Real.exp_add]
  have hpos : 0 ≤ 1 - 2 * r + u := by linarith
  have hA0 := Real.exp_pos u
  have hB0 := Real.exp_pos (-(5 * r ^ 2))
  calc (1 - r) ^ 2 * (Real.exp u * Real.exp (-(5 * r ^ 2)))
      ≤ (1 - 2 * r + u) * (1 - u) * (1 + 5 * r ^ 2) * (Real.exp u * Real.exp (-(5 * r ^ 2))) := by
        gcongr
    _ = (1 - 2 * r + u) * ((Real.exp u * (1 - u)) * (Real.exp (-(5 * r ^ 2)) * (1 + 5 * r ^ 2))) := by
        ring
    _ ≤ (1 - 2 * r + u) * (1 * 1) := by
        gcongr
    _ = 1 - 2 * r + u := by ring

lemma q_upper {r t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 4) (ht : 0 ≤ t) :
    q r t ≤ (1 - r) ^ 2 * Real.exp (max (r - t) 0 + 4 * r ^ 2) := by
  set u := max (r - t) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  have hur : u ≤ r := max_le (by linarith) h0
  rw [q_eq]
  calc 1 - 2 * r + u ≤ (1 - r) ^ 2 * (u + 4 * r ^ 2 + 1) := by
        nlinarith [mul_nonneg hu0 (sub_nonneg.2 hur), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hur),
          mul_nonneg (mul_nonneg h0 h0) hu0,
          mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 (sub_nonneg.2 h1)),
          mul_nonneg h0 (sub_nonneg.2 hur)]
    _ ≤ (1 - r) ^ 2 * Real.exp (u + 4 * r ^ 2) := by
        gcongr; exact Real.add_one_le_exp _

/-- Sum of squares at stage `M`. -/
noncomputable def Lam (r : ℕ → ℝ) (M : ℕ) : ℝ := ∑ k ∈ Finset.range M, r k ^ 2

lemma prod_q_lower {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1 / 4) (M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (∏ k ∈ Finset.range M, (1 - r k)) ^ 2 * Real.exp (E r M t - 5 * Lam r M) ≤
      ∏ k ∈ Finset.range M, q (r k) t := by
  rw [← Finset.prod_pow, E, Lam, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => q_lower (h0 k) (h1 k) ht

lemma prod_q_upper {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1 / 4) (M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∏ k ∈ Finset.range M, q (r k) t ≤
      (∏ k ∈ Finset.range M, (1 - r k)) ^ 2 * Real.exp (E r M t + 4 * Lam r M) := by
  rw [← Finset.prod_pow, E, Lam, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => ?_) fun k _ => q_upper (h0 k) (h1 k) ht
  have := q_lower (h0 k) (h1 k) ht
  exact le_trans (by positivity) this

lemma continuous_E (ℓ : ℕ → ℝ) (M : ℕ) : Continuous (E ℓ M) := by
  unfold E; fun_prop

lemma E_nonneg (ℓ : ℕ → ℝ) (M : ℕ) (t : ℝ) : 0 ≤ E ℓ M t :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma E_anti (ℓ : ℕ → ℝ) (M : ℕ) {s t : ℝ} (h : s ≤ t) : E ℓ M t ≤ E ℓ M s :=
  Finset.sum_le_sum fun _ _ => max_le_max (by linarith) le_rfl

lemma E_mono_M (ℓ : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) (t : ℝ) : E ℓ M t ≤ E ℓ N t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    fun _ _ _ => le_max_right _ _

lemma intervalIntegrable_expE (ℓ : ℕ → ℝ) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => Real.exp (E ℓ M t)) MeasureTheory.volume a b :=
  ((continuous_E ℓ M).rexp).intervalIntegrable _ _

lemma integral_pos_part {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1 / 4) :
    ∫ t in (0 : ℝ)..1 / 4, max (ℓ - t) 0 = ℓ ^ 2 / 2 := by
  have hc : Continuous fun t : ℝ => max (ℓ - t) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ℓ) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in (0 : ℝ)..ℓ, max (ℓ - t) 0 = ∫ t in (0 : ℝ)..ℓ, (ℓ - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h0] at ht
    exact max_eq_left (by linarith [ht.2])
  have e2 : ∫ t in ℓ..(1 / 4 : ℝ), max (ℓ - t) 0 = ∫ t in ℓ..(1 / 4 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h1] at ht
    exact max_eq_right (by linarith [ht.1])
  rw [e1, e2, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]
  ring

lemma integral_E {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4) (M : ℕ) :
    ∫ t in (0 : ℝ)..1 / 4, E ℓ M t = Lam ℓ M / 2 := by
  unfold E Lam
  rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
    max (ℓ k - t) 0).intervalIntegrable _ _, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => integral_pos_part (h0 k) (h1 k)

/-- Energy controls the squares: `∑_{k<M} ℓ_k² ≤ 2 I_M`. -/
lemma Lam_le_I {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4) (M : ℕ) :
    Lam ℓ M ≤ 2 * I ℓ M := by
  have hE := integral_E h0 h1 M
  have : ∫ t in (0 : ℝ)..1 / 4, E ℓ M t ≤ I ℓ M := by
    unfold I
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_E ℓ M).intervalIntegrable _ _) (intervalIntegrable_expE ℓ M _ _) fun t _ => ?_
    linarith [Real.add_one_le_exp (E ℓ M t)]
  linarith

end Shepp526
