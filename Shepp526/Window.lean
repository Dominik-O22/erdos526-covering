module

public import Shepp526.Correlation

@[expose] public section

/-!
# Leftmost-gap bound on one window

Grid `g j = c + j η`, `j ≤ m`, with `m η ≤ 1/4`. If some grid point is missed, let `j` be the
first; the correlation inequality says that, given this, `g j + t` is missed with probability at
least `Q(t)/P`. Integrating over `t ∈ [0,1/4]` and summing over `j` bounds everything by the
expected uncovered length of `[c, c + 1/2]`, which is `P/2`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

/-- Product of the two-point miss probabilities. -/
noncomputable def Qf (r : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ := ∏ k ∈ Finset.range M, q (r k) t

lemma continuous_Qf (r : ℕ → ℝ) (M : ℕ) : Continuous (Qf r M) := by
  unfold Qf q; fun_prop

lemma Qf_nonneg {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1 / 4) (M : ℕ) {t : ℝ}
    (ht : t ≤ 1 / 4) : 0 ≤ Qf r M t :=
  Finset.prod_nonneg fun k _ => by
    unfold q; have := h1 k; have := min_le_left t (r k); linarith

theorem window_core {r : ℕ → ℝ} (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1 / 4) (M : ℕ) (c η : ℝ)
    (hη : 0 < η) (m : ℕ) (hm : (m : ℝ) * η ≤ 1 / 4) :
    PP {ω | ∃ j ≤ m, Missed r M ω ((c + j * η : ℝ) : UnitAddCircle)} *
        ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) ≤
      ENNReal.ofReal (1 / 2 * (∏ k ∈ Finset.range M, (1 - r k)) ^ 2) := by
  classical
  set g : ℕ → ℝ := fun j => c + j * η with hg
  set P : ℝ := ∏ k ∈ Finset.range M, (1 - r k) with hP
  have hP0 : 0 < P := Finset.prod_pos fun k _ => by linarith [h1 k]
  have hjη : ∀ j ≤ m, 0 ≤ (j : ℝ) * η ∧ (j : ℝ) * η ≤ 1 / 4 := fun j hj =>
    ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hη.le) hm⟩
  let Gs : ℕ → Finset UnitAddCircle :=
    fun j => (Finset.range j).image fun i => ((g i : ℝ) : UnitAddCircle)
  let F : ℕ → Set (ℕ → UnitAddCircle) :=
    fun j => CovSet r M (Gs j) ∩ {ω | Missed r M ω (g j)}
  have hFm : ∀ j, MeasurableSet (F j) := fun j =>
    (measurableSet_covSet _ _ _).inter (measurableSet_missed _ _ _)
  have hPmiss : ∀ s : UnitAddCircle, PP {ω | Missed r M ω s} = ENNReal.ofReal P :=
    fun s => PP_missed h0 (fun k => (h1 k).trans (by norm_num)) M s
  -- first missed grid point
  have ha : PP {ω | ∃ j ≤ m, Missed r M ω (g j)} ≤ ∑ j ∈ Finset.range (m + 1), PP (F j) := by
    refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
    rintro ω ⟨j, hj, hmiss⟩
    have hex : ∃ j, j ≤ m ∧ Missed r M ω (g j) := ⟨j, hj, hmiss⟩
    have hspec := Nat.find_spec hex
    refine Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2 (by omega), ?_, hspec.2⟩
    intro x hx hmx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi' := Finset.mem_range.1 hi
    exact Nat.find_min hex hi' ⟨by omega, hmx⟩
  -- correlation at each grid point
  have hb : ∀ j ≤ m, ∀ s ∈ Icc (g j) (g j + 1 / 4),
      PP (F j) * ENNReal.ofReal (Qf r M (s - g j)) ≤
        PP (F j ∩ {ω | Missed r M ω s}) * ENNReal.ofReal P := by
    intro j hj s hs
    have ht0 : 0 ≤ s - g j := by linarith [hs.1]
    have ht1 : s - g j ≤ 1 / 4 := by linarith [hs.2]
    have hH : ∀ k < M, ∀ z, ((g j : ℝ) : UnitAddCircle) ∉ ball z (r k / 2) →
        (s : UnitAddCircle) ∈ ball z (r k / 2) → ∀ g' ∈ Gs j, g' ∉ ball z (r k / 2) := by
      intro k _ z hx hy g' hg' hg'z
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg'
      have hi' : i < j := Finset.mem_range.1 hi
      have hij : (i : ℝ) * η ≤ j * η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi'.le) hη.le
      have hiη : 0 ≤ (i : ℝ) * η := by positivity
      have hjm := (hjη j hj).2
      exact hx (mem_ball_of_between (by linarith [h1 k]) z (u := g i) (v := g j) (w := s)
        (by simp only [hg]; linarith) hs.1 (by simp only [hg] at hs ⊢; linarith [hs.2]) hg'z hy)
    have hcorr := correlation_aux (Gs j) ((g j : ℝ) : UnitAddCircle) (s : UnitAddCircle) M r hH
      (Gs j) subset_rfl
    have e1 : PP {ω | Missed r M ω (g j) ∧ Missed r M ω s} = ENNReal.ofReal (Qf r M (s - g j)) := by
      have := PP_missed_two h0 h1 M (g j) ht0 ht1
      rwa [show g j + (s - g j) = s by ring] at this
    rw [e1, hPmiss] at hcorr
    have hset : F j ∩ {ω | Missed r M ω s} =
        CovSet r M (Gs j) ∩ {ω | Missed r M ω (g j) ∧ Missed r M ω s} := by
      ext ω; simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hset]; exact hcorr
  -- Tonelli on `(ℕ → circle) × ℝ`
  let μ2 : Measure ((ℕ → UnitAddCircle) × ℝ) := PP.prod volume
  let S : ℕ → Set ((ℕ → UnitAddCircle) × ℝ) := fun j =>
    {p | p.1 ∈ F j ∧ p.2 ∈ Icc (g j) (g j + 1 / 4) ∧ Missed r M p.1 (p.2 : UnitAddCircle)}
  have hJ := measurableSet_missed_real r M
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    ((hFm j).preimage measurable_fst).inter ((measurableSet_Icc.preimage measurable_snd).inter hJ)
  have hS_eq : ∀ j, μ2 (S j) =
      ∫⁻ s in Icc (g j) (g j + 1 / 4), PP (F j ∩ {ω | Missed r M ω s}) := by
    intro j
    rw [Measure.prod_apply_symm (hSm j), ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc (g j) (g j + 1 / 4)
    · rw [indicator_of_mem hs]
      congr 1; ext ω
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs, h.2⟩⟩
    · rw [indicator_of_notMem hs]
      convert measure_empty (μ := PP)
      ext ω
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hs h.2.1
  have htrans : ∀ j, ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) =
      ∫⁻ s in Icc (g j) (g j + 1 / 4), ENNReal.ofReal (Qf r M (s - g j)) := by
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_right (Qf r M)]
      congr 2 <;> ring
    · exact ((continuous_Qf r M).comp (continuous_id.sub continuous_const)).integrableOn_Icc
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
      exact Qf_nonneg h0 h1 M (by linarith [hs.2])
  have hlow : ∀ j ≤ m, PP (F j) * ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) ≤
      ENNReal.ofReal P * μ2 (S j) := by
    intro j hj
    rw [hS_eq, htrans j, ← lintegral_const_mul' _ _ (measure_ne_top _ _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [mul_comm (ENNReal.ofReal P)]
    exact hb j hj s hs
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1))) S := by
    intro j _ j' _ hjj'
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    rcases lt_or_gt_of_ne hjj' with h | h
    · exact hp'.1.1 _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 h, rfl⟩) hp.1.2
    · exact hp.1.1 _ (Finset.mem_image.2 ⟨j', Finset.mem_range.2 h, rfl⟩) hp'.1.2
  let S' : Set ((ℕ → UnitAddCircle) × ℝ) :=
    {p | p.2 ∈ Icc c (c + 1 / 2) ∧ Missed r M p.1 (p.2 : UnitAddCircle)}
  have hsub : (⋃ j ∈ Finset.range (m + 1), S j) ⊆ S' := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.1 hp
    have := hjη j (by have := Finset.mem_range.1 hj; omega)
    refine ⟨⟨?_, ?_⟩, hpj.2.2⟩
    · have := hpj.2.1.1; simp only [hg] at this; linarith
    · have := hpj.2.1.2; simp only [hg] at this; linarith
  have hS' : μ2 S' = ENNReal.ofReal P * ENNReal.ofReal (1 / 2) := by
    have hS'm : MeasurableSet S' := (measurableSet_Icc.preimage measurable_snd).inter hJ
    rw [Measure.prod_apply_symm hS'm]
    rw [show (∫⁻ s, PP ((fun x => (x, s)) ⁻¹' S')) =
        ∫⁻ s in Icc c (c + 1 / 2), ENNReal.ofReal P from ?_]
    · rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc c (c + 1 / 2)
    · rw [indicator_of_mem hs, ← hPmiss s]
      congr 1; ext ω
      simp only [S', Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    · rw [indicator_of_notMem hs]
      convert measure_empty (μ := PP)
      ext ω
      simp only [S', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hs h.1
  calc PP {ω | ∃ j ≤ m, Missed r M ω (g j)} * ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t)
      ≤ (∑ j ∈ Finset.range (m + 1), PP (F j)) *
          ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) := by gcongr
    _ = ∑ j ∈ Finset.range (m + 1),
          PP (F j) * ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal P * μ2 (S j) :=
        Finset.sum_le_sum fun j hj => hlow j (by have := Finset.mem_range.1 hj; omega)
    _ = ENNReal.ofReal P * μ2 (⋃ j ∈ Finset.range (m + 1), S j) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun j _ => hSm j]
    _ ≤ ENNReal.ofReal P * μ2 S' := by gcongr
    _ = ENNReal.ofReal (1 / 2 * P ^ 2) := by
        rw [hS', ← ENNReal.ofReal_mul hP0.le, ← ENNReal.ofReal_mul hP0.le]; congr 1; ring

end Shepp526
