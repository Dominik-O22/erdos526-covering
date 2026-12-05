module

public import Shepp526.Core
public import Shepp526.NonCover
public import Shepp526.Kernel

@[expose] public section

/-!
# Shepp's theorem in energy form

For any lengths `a n < 1`: the arcs cover the circle almost surely iff
`∫_{(0,1/4)} exp (∑ n, (a n - t)⁺) dt = ∞`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

/-- The energy `∫_{(0,1/4)} exp (∑' n, (a n - t)⁺) dt` in `ℝ≥0∞`. -/
noncomputable def Energy (a : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) (1 / 4), EReal.exp ((∑' n, ENNReal.ofReal (a n - t) : ℝ≥0∞) : EReal)

/-- `exp` on `ℝ≥0∞`, through `EReal`. -/
noncomputable abbrev eexp (x : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (x : EReal)

lemma eexp_mono : Monotone eexp := fun _ _ h =>
  EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

lemma eexp_ofReal {x : ℝ} (hx : 0 ≤ x) : eexp (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp x) := by
  simp [eexp, EReal.coe_ennreal_ofReal, max_eq_left hx]

lemma eexp_add (x y : ℝ≥0∞) : eexp (x + y) = eexp x * eexp y := by
  simp only [eexp, EReal.coe_ennreal_add, EReal.exp_add]

lemma eexp_iSup (g : ℕ → ℝ≥0∞) : eexp (⨆ M, g M) = ⨆ M, eexp (g M) :=
  Monotone.map_ciSup_of_continuousAt
    ((ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).continuousAt) eexp_mono

lemma measurable_eexp : Measurable eexp :=
  (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable

lemma ofReal_E (a : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range M, ENNReal.ofReal (a k - t) = ENNReal.ofReal (E a M t) := by
  rw [E, ENNReal.ofReal_sum_of_nonneg fun k _ => le_max_right _ _]
  exact Finset.sum_congr rfl fun k _ => by
    rcases le_total (a k - t) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]

lemma eexp_tsum (a : ℕ → ℝ) (t : ℝ) :
    eexp (∑' n, ENNReal.ofReal (a n - t)) = ⨆ M, ENNReal.ofReal (Real.exp (E a M t)) := by
  rw [ENNReal.tsum_eq_iSup_nat, eexp_iSup]
  exact iSup_congr fun M => by rw [ofReal_E, eexp_ofReal (E_nonneg a M t)]

lemma I_mono (a : ℕ → ℝ) : Monotone (I a) := fun M N h =>
  intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_expE _ _ _ _)
    (intervalIntegrable_expE _ _ _ _) fun t _ => Real.exp_le_exp.2 (E_mono_M a h t)

lemma ofReal_I (a : ℕ → ℝ) (M : ℕ) :
    ENNReal.ofReal (I a M) = ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (Real.exp (E a M t)) := by
  rw [I, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_E a M).rexp.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact Eventually.of_forall fun t => (Real.exp_pos _).le

lemma energy_eq_iSup (a : ℕ → ℝ) : Energy a = ⨆ M, ENNReal.ofReal (I a M) := by
  simp only [Energy]
  rw [lintegral_congr fun t => eexp_tsum a t]
  rw [lintegral_iSup (f := fun M t => ENNReal.ofReal (Real.exp (E a M t)))
    (fun M => ENNReal.measurable_ofReal.comp ((continuous_E a M).rexp.measurable))
    fun M N h t => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (E_mono_M a h t))]
  exact iSup_congr fun M => (ofReal_I a M).symm

lemma energy_mono {a b : ℕ → ℝ} (h : ∀ n, a n ≤ max (b n) 0) : Energy a ≤ Energy b := by
  rw [energy_eq_iSup, energy_eq_iSup]
  refine iSup_mono fun M => ENNReal.ofReal_le_ofReal ?_
  refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_expE _ _ _ _)
    (intervalIntegrable_expE _ _ _ _) fun t ht => Real.exp_le_exp.2 ?_
  refine Finset.sum_le_sum fun k _ => max_le ?_ (le_max_right _ _)
  rcases le_total 0 (b k) with hb | hb
  · exact (by linarith [h k, max_eq_left hb] : a k - t ≤ b k - t).trans (le_max_left _ _)
  · have : a k ≤ 0 := (h k).trans (max_eq_right hb).le
    linarith [le_max_right (b k - t) 0, ht.1]

lemma ofReal_I_le_energy (a : ℕ → ℝ) (M : ℕ) : ENNReal.ofReal (I a M) ≤ Energy a := by
  rw [energy_eq_iSup]; exact le_iSup (fun M => ENNReal.ofReal (I a M)) M

lemma tendsto_I_of_energy {a : ℕ → ℝ} (h : Energy a = ⊤) : Tendsto (I a) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun C => ?_
  rw [energy_eq_iSup] at h
  obtain ⟨M, hM⟩ := lt_iSup_iff.1 (h ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal C < ⨆ M, _)
  exact ⟨M, fun N hN => ((ENNReal.ofReal_lt_ofReal_iff'.1 hM).1.le).trans (I_mono a hN)⟩

lemma exists_tail_le_of_energy {a : ℕ → ℝ} (h : Energy a ≠ ⊤) : ∃ N, ∀ n ≥ N, a n ≤ 1 / 4 := by
  by_contra hc
  push Not at hc
  have hinf : Set.Infinite {n | 1 / 4 < a n} := Nat.frequently_atTop_iff_infinite.1
    (frequently_atTop.2 hc)
  have : Infinite {n | 1 / 4 < a n} := hinf.to_subtype
  apply h
  simp only [Energy]
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (1 / 4), EReal.exp ((∑' n, ENNReal.ofReal (a n - t) : ℝ≥0∞) : EReal) = ⊤ := by
    intro t ht
    have hc : ENNReal.ofReal (1 / 4 - t) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith [ht.2])).ne'
    have htop : ∑' n, ENNReal.ofReal (a n - t) = ⊤ := by
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := {n | 1 / 4 < a n}) hc).ge.trans
        ((ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (by have := n.2; simp only [Set.mem_ofPred_eq] at this; linarith)).trans
          (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun n => ENNReal.ofReal (a n - t))))
    rw [htop]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  exact ENNReal.top_mul (by norm_num)

/-- Lengths clipped to `[0, 1/4]`. -/
noncomputable def clamp (a : ℕ → ℝ) (n : ℕ) : ℝ := min (max (a n) 0) (1 / 4)

lemma energy_clamp {a : ℕ → ℝ} (ha : ∀ n, a n < 1) (h : Energy a = ⊤)
    (hsq : Summable fun n => clamp a n ^ 2) : Energy (clamp a) = ⊤ := by
  set D : ℝ≥0∞ := ENNReal.ofReal (12 * ∑' n, clamp a n ^ 2)
  have hD : D = ∑' n, ENNReal.ofReal (12 * clamp a n ^ 2) := by
    simp only [D]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsq.mul_left 12), tsum_mul_left]
  have hDexp : eexp D ≠ ⊤ := by
    have : 0 ≤ ∑' n, clamp a n ^ 2 := (Summable.hasSum hsq).nonneg fun n => sq_nonneg _
    rw [eexp_ofReal (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hpt : ∀ t, ∑' n, ENNReal.ofReal (a n - t) ≤
      ∑' n, ENNReal.ofReal (clamp a n - t) + D := by
    intro t
    rw [hD, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    simp only [clamp]
    rcases le_total (a n) (1 / 4) with h | h
    · rw [min_eq_left (max_le h (by norm_num))]
      nlinarith [le_max_left (a n) 0, sq_nonneg (max (a n) 0)]
    · rw [min_eq_right (le_max_of_le_left h)]; nlinarith [ha n]
  have hle : Energy a ≤ Energy (clamp a) * eexp D := by
    simp only [Energy]
    rw [← lintegral_mul_const' _ _ hDexp]
    refine lintegral_mono fun t => ?_
    rw [← eexp_add]
    exact eexp_mono (hpt t)
  by_contra hne
  have : Energy (clamp a) * eexp D ≠ ⊤ := ENNReal.mul_ne_top hne hDexp
  exact this (top_le_iff.1 (h ▸ hle))

lemma crude_of_not_summable {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4)
    (hsq : ¬ Summable fun k => ℓ k ^ 2) :
    ∀ ε > 0, ∃ t, 0 < t ∧ t ≤ 1 / 8 ∧ ∃ M, Real.exp (-E ℓ M t) ≤ ε * t := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hbad⟩ := hne
  have hE : ∀ t, 0 < t → t ≤ 1 / 8 → ∀ M, E ℓ M t ≤ -Real.log ε - Real.log t := by
    intro t ht0 ht1 M
    have h2 := Real.log_lt_log (by positivity) (hbad t ht0 ht1 M)
    rw [Real.log_exp, Real.log_mul hε.ne' ht0.ne'] at h2
    linarith
  apply hsq
  have hint : IntervalIntegrable (fun t => -Real.log ε - Real.log t) volume 0 (1 / 8) :=
    (intervalIntegrable_const (μ := volume)).sub intervalIntegral.intervalIntegrable_log'
  refine summable_of_sum_range_le (c := 2 * ((∫ t in (0 : ℝ)..1 / 8, (-Real.log ε - Real.log t)) +
    1 / 8 * (-Real.log ε - Real.log (1 / 8)))) (fun k => sq_nonneg _) fun M => ?_
  have hLam := integral_E h0 h1 M
  have hc : ∀ a b : ℝ, IntervalIntegrable (E ℓ M) volume a b := fun a b =>
    (continuous_E ℓ M).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 8) (hc _ _) (hc _ _)] at hLam
  have b1 : ∫ t in (0 : ℝ)..1 / 8, E ℓ M t ≤ ∫ t in (0 : ℝ)..1 / 8, (-Real.log ε - Real.log t) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (hc _ _) hint
      fun t ht => hE t ht.1 ht.2.le M
  have b2 : ∫ t in (1 / 8 : ℝ)..1 / 4, E ℓ M t ≤ 1 / 8 * (-Real.log ε - Real.log (1 / 8)) := by
    have := intervalIntegral.integral_mono_on (by norm_num) (hc (1 / 8) (1 / 4))
      (intervalIntegrable_const (μ := volume) (c := -Real.log ε - Real.log (1 / 8))) fun t ht =>
        (E_anti ℓ M ht.1).trans (hE (1 / 8) (by norm_num) le_rfl M)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have : Lam ℓ M = ∑ k ∈ Finset.range M, ℓ k ^ 2 := rfl
  linarith

lemma cov_mono {a b : ℕ → ℝ} (h : ∀ n, 0 < a n → a n ≤ b n) : Cov a ⊆ Cov b := by
  intro ω hω x
  obtain ⟨n, hn⟩ := hω x
  refine ⟨n, ball_subset_ball ?_ hn⟩
  have hpos : 0 < a n := by
    by_contra h'
    have : a n / 2 ≤ 0 := by linarith
    simp [ball_eq_empty.2 this] at hn
  linarith [h n hpos]

theorem energy_theorem {a : ℕ → ℝ} (ha : ∀ n, a n < 1) :
    PP (Cov a) = 1 ↔ Energy a = ⊤ := by
  constructor
  · intro hcov
    by_contra hE
    obtain ⟨N, hN⟩ := exists_tail_le_of_energy hE
    set ap : ℕ → ℝ := fun n => max (a n) 0 with hap
    have hbdd : BddAbove (range (I ap)) := by
      have hlt : Energy ap < ⊤ :=
        lt_of_le_of_lt (energy_mono fun n => by simp [hap]) (lt_top_iff_ne_top.2 hE)
      refine ⟨(Energy ap).toReal, ?_⟩
      rintro _ ⟨M, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 (ofReal_I_le_energy ap M)
    have hlt := not_cover N (fun n => le_max_right _ _) (fun n => max_lt (ha n) one_pos)
      (fun n hn => max_le (hN n hn) (by norm_num)) hbdd
    refine hlt.ne (le_antisymm prob_le_one (hcov ▸ measure_mono (cov_mono fun n hn => ?_)))
    exact (max_eq_left hn.le).ge
  · intro hE
    have h0 : ∀ n, 0 ≤ clamp a n := fun n => le_min (le_max_right _ _) (by norm_num)
    have h1 : ∀ n, clamp a n ≤ 1 / 4 := fun n => min_le_right _ _
    have hsub : Cov (clamp a) ⊆ Cov a := cov_mono fun n hn => by
      have : max (a n) 0 ≠ 0 := by
        intro h0'; simp [clamp, h0'] at hn
      have : 0 < a n := by
        by_contra h'; exact this (max_eq_right (not_lt.1 h'))
      exact (min_le_left _ _).trans (max_eq_left this.le).le
    refine le_antisymm prob_le_one ?_
    rw [← show PP (Cov (clamp a)) = 1 from ?_]
    · exact measure_mono hsub
    by_cases hsq : Summable fun n => clamp a n ^ 2
    · exact cover_of_energy h0 h1 hsq (tendsto_I_of_energy (energy_clamp ha hE hsq))
    · exact cover_crude h0 (fun n => (h1 n).trans (by norm_num))
        (crude_of_not_summable h0 h1 hsq)

end Shepp526
