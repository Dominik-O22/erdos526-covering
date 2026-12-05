module

public import Shepp526.Kernel
public import Shepp526.Window

@[expose] public section

/-!
# Non-covering: second moment of the uncovered length

`L(ω)` is the length of the part of `[0, 1/4]` missed by the first `M` arcs. Its first moment is
`P_M / 4`, its second moment at most `(1/2) H ∫₀^{1/4} Q`, where the finitely many long arcs
(index `< N`) only enter through single-point misses `H`. Paley–Zygmund then bounds
`P(some point missed at stage M)` below uniformly in `M`, and compactness of the circle passes
to all arcs.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

lemma paley_zygmund {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : Ω → ℝ≥0∞}
    (hL : Measurable L) :
    (∫⁻ ω, L ω ∂μ) ^ 2 ≤ (∫⁻ ω, L ω ^ 2 ∂μ) * μ {ω | L ω ≠ 0} := by
  have hS : MeasurableSet {ω | L ω ≠ 0} := (hL (measurableSet_singleton 0)).compl
  have hfg : (fun ω => L ω) = L * {ω | L ω ≠ 0}.indicator 1 := by
    ext ω
    by_cases h : L ω = 0
    · simp [h]
    · simp [Set.indicator_of_mem (show ω ∈ {ω | L ω ≠ 0} from h)]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    hL.aemeasurable ((measurable_one.indicator hS).aemeasurable)
  rw [← hfg] at h
  have hind : ∫⁻ ω, ({ω | L ω ≠ 0}.indicator (1 : Ω → ℝ≥0∞) ω) ^ (2 : ℝ) ∂μ =
      μ {ω | L ω ≠ 0} := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ {ω | L ω ≠ 0}
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  rw [hind] at h
  have hsq : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [hsq] at h
  calc (∫⁻ ω, L ω ∂μ) ^ 2
      ≤ ((∫⁻ ω, L ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ {ω | L ω ≠ 0} ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- The long arcs (index `< N`). -/
noncomputable def headL (ℓ : ℕ → ℝ) (N k : ℕ) : ℝ := if k < N then ℓ k else 0
/-- The short arcs (index `≥ N`). -/
noncomputable def tailL (ℓ : ℕ → ℝ) (N k : ℕ) : ℝ := if k < N then 0 else ℓ k

/-- Two-point miss probability, with the long arcs bounded by single-point misses. -/
lemma pair_bound {ℓ : ℕ → ℝ} {N : ℕ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k < 1)
    (hN : ∀ k, N ≤ k → ℓ k ≤ 1 / 4) (M : ℕ) (x : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    PP {ω | Missed ℓ M ω x ∧ Missed ℓ M ω ((x + u : ℝ) : UnitAddCircle)} ≤
      ENNReal.ofReal ((∏ k ∈ Finset.range M, (1 - headL ℓ N k)) * Qf (tailL ℓ N) M u) := by
  set B : ℕ → Set UnitAddCircle := fun k =>
    {z | (x : UnitAddCircle) ∉ ball z (ℓ k / 2) ∧ ((x + u : ℝ) : UnitAddCircle) ∉ ball z (ℓ k / 2)}
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    (measurableSet_not_mem_ball _ _).inter (measurableSet_not_mem_ball _ _)
  have hset : {ω | Missed ℓ M ω x ∧ Missed ℓ M ω ((x + u : ℝ) : UnitAddCircle)} =
      {ω | ∀ k < M, ω k ∈ B k} := by
    ext ω
    simp only [Missed, Set.mem_ofPred_eq, B]
    exact ⟨fun h k hk => ⟨h.1 k hk, h.2 k hk⟩, fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩⟩
  rw [hset, PP_box M B hB, Qf, ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_le_prod' fun k _ => ?_
    by_cases hk : k < N
    · have hq : q 0 u = 1 := by unfold q; rw [min_eq_right hu0]; ring
      rw [show headL ℓ N k = ℓ k from if_pos hk, show tailL ℓ N k = 0 from if_pos hk, hq, mul_one]
      exact (measure_mono (show B k ⊆ {z | (x : UnitAddCircle) ∉ ball z (ℓ k / 2)} from
        fun z hz => hz.1)).trans (lam_miss (h0 k) (h1 k).le _).le
    · rw [show headL ℓ N k = 0 from if_neg hk, show tailL ℓ N k = ℓ k from if_neg hk, sub_zero,
        one_mul]
      exact (lam_two_miss (h0 k) (hN k (by omega)) hu0 hu1 x).le
  · intro k _
    have hqt : 0 ≤ q (tailL ℓ N k) u := by
      have : tailL ℓ N k ≤ 1 / 4 := by
        unfold tailL; split_ifs with h
        · norm_num
        · exact hN k (by omega)
      unfold q; linarith [min_le_right u (tailL ℓ N k)]
    refine mul_nonneg ?_ hqt
    unfold headL; split_ifs <;> linarith [h1 k]

/-- `∫₀^{1/4} g(|s - t|) dt ≤ 2 ∫₀^{1/4} g`. -/
lemma integral_abs_sub_le {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ g u)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    ∫ t in (0 : ℝ)..1 / 4, g |s - t| ≤ 2 * ∫ u in (0 : ℝ)..1 / 4, g u := by
  have hc : Continuous fun t => g |s - t| := hg.comp (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in (0 : ℝ)..s, g |s - t| = ∫ u in (0 : ℝ)..s, g u := by
    rw [intervalIntegral.integral_congr (g := fun t => g (s - t)) fun t ht => by
      rw [uIcc_of_le hs.1] at ht
      simp only; rw [abs_of_nonneg (by linarith [ht.2])]]
    rw [intervalIntegral.integral_comp_sub_left (fun u => g u)]; simp
  have e2 : ∫ t in s..(1 / 4 : ℝ), g |s - t| = ∫ u in (0 : ℝ)..1 / 4 - s, g u := by
    rw [intervalIntegral.integral_congr (g := fun t => g (t - s)) fun t ht => by
      rw [uIcc_of_le hs.2] at ht
      simp only; rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]]
    rw [intervalIntegral.integral_comp_sub_right (fun u => g u)]; simp
  have hle : ∀ b ∈ Icc (0 : ℝ) (1 / 4), ∫ u in (0 : ℝ)..b, g u ≤ ∫ u in (0 : ℝ)..1 / 4, g u :=
    fun b hb => intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu =>
        hg0 u ⟨hu.1.le, hu.2⟩)) (hg.intervalIntegrable _ _)
  rw [e1, e2]
  linarith [hle s hs, hle (1 / 4 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]

lemma isClosed_someMissed (ℓ : ℕ → ℝ) (M : ℕ) :
    IsClosed {ω : ℕ → UnitAddCircle | ∃ x, Missed ℓ M ω x} := by
  have : {ω : ℕ → UnitAddCircle | ∃ x, Missed ℓ M ω x} =
      Prod.fst '' {p : (ℕ → UnitAddCircle) × UnitAddCircle | Missed ℓ M p.1 p.2} := by
    ext ω
    exact ⟨fun ⟨x, hx⟩ => ⟨(ω, x), hx, rfl⟩, fun ⟨p, hp, h⟩ => ⟨p.2, h ▸ hp⟩⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_missed ℓ M)

lemma headL_prod_ge {ℓ : ℕ → ℝ} {N : ℕ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k < 1) (M : ℕ) :
    ∏ k ∈ Finset.range N, (1 - ℓ k) ≤ ∏ k ∈ Finset.range M, (1 - headL ℓ N k) := by
  have hN : ∏ k ∈ Finset.range N, (1 - ℓ k) = ∏ k ∈ Finset.range N, (1 - headL ℓ N k) :=
    Finset.prod_congr rfl fun k hk => by simp [headL, Finset.mem_range.1 hk]
  have hnn : ∀ k, 0 ≤ 1 - headL ℓ N k := fun k => by
    unfold headL; split_ifs <;> linarith [h1 k]
  have hle1 : ∀ k, 1 - headL ℓ N k ≤ 1 := fun k => by
    unfold headL; split_ifs <;> linarith [h0 k]
  rw [hN]
  rcases le_total M N with h | h
  · rw [← Finset.prod_range_mul_prod_Ico _ h]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ => hnn k)
      (Finset.prod_le_one₀ (fun k _ => hnn k) fun k _ => hle1 k)
  · rw [← Finset.prod_range_mul_prod_Ico _ h, Finset.prod_eq_one (s := Finset.Ico N M)
      fun k hk => by simp [headL, not_lt.2 (Finset.mem_Ico.1 hk).1], mul_one]

/-- Uniform lower bound on the probability that some point is missed at stage `M`. -/
lemma someMissed_lower {ℓ : ℕ → ℝ} {N : ℕ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k < 1)
    (hN : ∀ k, N ≤ k → ℓ k ≤ 1 / 4) {J : ℝ} (hJ : ∀ M, I ℓ M ≤ J) (hJ0 : 0 < J) (M : ℕ) :
    ENNReal.ofReal ((∏ k ∈ Finset.range N, (1 - ℓ k)) / (8 * Real.exp (8 * J) * J)) ≤
      PP {ω | ∃ x, Missed ℓ M ω x} := by
  classical
  set A : Set ℝ := Icc 0 (1 / 4)
  set μA : Measure ℝ := volume.restrict A
  set ℓT := tailL ℓ N
  have hT0 : ∀ k, 0 ≤ ℓT k := fun k => by simp only [ℓT, tailL]; split_ifs <;> simp [h0]
  have hT1 : ∀ k, ℓT k ≤ 1 / 4 := fun k => by
    simp only [ℓT, tailL]; split_ifs with h
    · norm_num
    · exact hN k (by omega)
  have hTle : ∀ k, ℓT k ≤ ℓ k := fun k => by
    simp only [ℓT, tailL]; split_ifs <;> simp [h0]
  set H : ℝ := ∏ k ∈ Finset.range M, (1 - headL ℓ N k)
  set PT : ℝ := ∏ k ∈ Finset.range M, (1 - ℓT k)
  have hH : 0 < H := Finset.prod_pos fun k _ => by
    unfold headL; split_ifs <;> linarith [h1 k]
  have hPT : 0 < PT := Finset.prod_pos fun k _ => by linarith [hT1 k]
  have hP : ∏ k ∈ Finset.range M, (1 - ℓ k) = H * PT := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [ℓT, headL, tailL]; split_ifs <;> ring
  set QI : ℝ := ∫ u in (0 : ℝ)..1 / 4, Qf ℓT M u
  have hμA : μA Set.univ = ENNReal.ofReal (1 / 4) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  set m2 : Set ((ℕ → UnitAddCircle) × ℝ) := {p | Missed ℓ M p.1 (p.2 : UnitAddCircle)}
  have hm2 : MeasurableSet m2 := measurableSet_missed_real ℓ M
  set L : (ℕ → UnitAddCircle) → ℝ≥0∞ := fun ω => μA (Prod.mk ω ⁻¹' m2)
  have hL : Measurable L := measurable_measure_prodMk_left hm2
  -- first moment
  have hEL : ∫⁻ ω, L ω ∂PP = ENNReal.ofReal (H * PT) * ENNReal.ofReal (1 / 4) := by
    have e1 : ∫⁻ ω, L ω ∂PP = (PP.prod μA) m2 := (Measure.prod_apply hm2).symm
    have e2 : ∀ s : ℝ, PP ((fun x => (x, s)) ⁻¹' m2) = ENNReal.ofReal (H * PT) := fun s => by
      rw [← hP]; exact PP_missed h0 (fun k => (h1 k).le) M (s : UnitAddCircle)
    rw [e1, Measure.prod_apply_symm hm2, lintegral_congr e2, lintegral_const, hμA]
  -- second moment
  let m3 : Set ((ℕ → UnitAddCircle) × (ℝ × ℝ)) :=
    {p | Missed ℓ M p.1 (p.2.1 : UnitAddCircle) ∧ Missed ℓ M p.1 (p.2.2 : UnitAddCircle)}
  have hf1 : Measurable fun p : (ℕ → UnitAddCircle) × (ℝ × ℝ) => (p.1, p.2.1) := by fun_prop
  have hf2 : Measurable fun p : (ℕ → UnitAddCircle) × (ℝ × ℝ) => (p.1, p.2.2) := by fun_prop
  have hm3 : MeasurableSet m3 := by
    have := (hm2.preimage hf1).inter (hm2.preimage hf2)
    exact this
  have hL2 : ∫⁻ ω, L ω ^ 2 ∂PP = (PP.prod (μA.prod μA)) m3 := by
    rw [Measure.prod_apply hm3]
    refine lintegral_congr fun ω => ?_
    rw [show Prod.mk ω ⁻¹' m3 = (Prod.mk ω ⁻¹' m2) ×ˢ (Prod.mk ω ⁻¹' m2) from rfl,
      Measure.prod_prod, sq]
  set G : ℝ × ℝ → ℝ≥0∞ := fun st => ENNReal.ofReal (H * Qf ℓT M |st.1 - st.2|)
  have hG : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_const.mul ((continuous_Qf ℓT M).comp (by fun_prop))
  have hpt : ∀ s ∈ A, ∀ t ∈ A, PP ((fun x => (x, (s, t))) ⁻¹' m3) ≤ G (s, t) := by
    intro s hs t ht
    have hu1 : |s - t| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rcases le_total s t with hst | hst
    · have := pair_bound h0 h1 hN M s (abs_nonneg _) hu1
      rw [abs_sub_comm, abs_of_nonneg (by linarith), show s + (t - s) = t by ring] at this
      simpa [G, m3, abs_sub_comm s t, abs_of_nonneg (by linarith : 0 ≤ t - s)] using this
    · have := pair_bound h0 h1 hN M t (abs_nonneg _) hu1
      rw [abs_of_nonneg (by linarith), show t + (s - t) = s by ring] at this
      refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
      · congr 1; ext ω; simp only [m3, Set.mem_preimage, Set.mem_ofPred_eq]; exact and_comm
      · show _ = ENNReal.ofReal (H * Qf ℓT M |s - t|)
        rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]
  have hinner : ∀ s ∈ A, ∫⁻ t, G (s, t) ∂μA ≤ ENNReal.ofReal (H * (2 * QI)) := by
    intro s hs
    have hc : Continuous fun t => H * Qf ℓT M |s - t| :=
      continuous_const.mul ((continuous_Qf ℓT M).comp (by fun_prop))
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht =>
        mul_nonneg hH.le (Qf_nonneg hT0 hT1 M (by
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_sub_le (continuous_Qf ℓT M)
      (fun u hu => Qf_nonneg hT0 hT1 M hu.2) hs) hH.le
  have hEL2 : ∫⁻ ω, L ω ^ 2 ∂PP ≤ ENNReal.ofReal (H * (2 * QI)) * ENNReal.ofReal (1 / 4) := by
    rw [hL2, Measure.prod_apply_symm hm3]
    calc ∫⁻ st, PP ((fun x => (x, st)) ⁻¹' m3) ∂(μA.prod μA) ≤ ∫⁻ st, G st ∂(μA.prod μA) := by
          refine lintegral_mono_ae ?_
          rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
          exact Eventually.of_forall fun st hst => hpt st.1 hst.1 st.2 hst.2
      _ = ∫⁻ s, ∫⁻ t, G (s, t) ∂μA ∂μA := lintegral_prod _ hG.aemeasurable
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal (H * (2 * QI)) := setLIntegral_mono' measurableSet_Icc hinner
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc]; norm_num
  -- Paley–Zygmund
  have hPZ := paley_zygmund PP hL
  have hsub : {ω | L ω ≠ 0} ⊆ {ω | ∃ x, Missed ℓ M ω x} := by
    intro ω hω
    obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hω
    exact ⟨_, hs⟩
  -- the energy bound on `∫ Q`
  have hQI : QI ≤ PT ^ 2 * (Real.exp (8 * J) * J) := by
    have hIT : I ℓT M ≤ J := by
      refine le_trans ?_ (hJ M)
      refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_expE _ _ _ _)
        (intervalIntegrable_expE _ _ _ _) fun t _ => Real.exp_le_exp.2 ?_
      exact Finset.sum_le_sum fun k _ => max_le_max (by linarith [hTle k]) le_rfl
    have hLam : 4 * Lam ℓT M ≤ 8 * J := by linarith [Lam_le_I hT0 hT1 M]
    calc QI ≤ ∫ u in (0 : ℝ)..1 / 4, PT ^ 2 * Real.exp (4 * Lam ℓT M) * Real.exp (E ℓT M u) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_Qf ℓT M).intervalIntegrable _ _)
            (((continuous_E ℓT M).rexp.const_mul _).intervalIntegrable _ _) fun u hu => ?_
          refine (prod_q_upper hT0 hT1 M hu.1).trans_eq ?_
          rw [Real.exp_add]; ring
      _ = PT ^ 2 * Real.exp (4 * Lam ℓT M) * I ℓT M := intervalIntegral.integral_const_mul _ _
      _ ≤ PT ^ 2 * Real.exp (8 * J) * J := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hLam) (by positivity))
            hIT ?_ (by positivity)
          exact (intervalIntegral.integral_nonneg (by norm_num) fun t _ => (Real.exp_pos _).le)
      _ = PT ^ 2 * (Real.exp (8 * J) * J) := by ring
  have hQI0 : 0 ≤ QI := intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
    Qf_nonneg hT0 hT1 M hu.2
  set b : ℝ := H * (2 * (PT ^ 2 * (Real.exp (8 * J) * J))) * (1 / 4)
  have hb : 0 < b := by positivity
  have hmain : ENNReal.ofReal (H * PT * (1 / 4)) ^ 2 ≤
      ENNReal.ofReal b * PP {ω | ∃ x, Missed ℓ M ω x} := by
    calc ENNReal.ofReal (H * PT * (1 / 4)) ^ 2 = (∫⁻ ω, L ω ∂PP) ^ 2 := by
          rw [hEL, ENNReal.ofReal_mul (by positivity)]
      _ ≤ (∫⁻ ω, L ω ^ 2 ∂PP) * PP {ω | L ω ≠ 0} := hPZ
      _ ≤ (ENNReal.ofReal (H * (2 * QI)) * ENNReal.ofReal (1 / 4)) *
            PP {ω | ∃ x, Missed ℓ M ω x} := by gcongr
      _ ≤ ENNReal.ofReal b * PP {ω | ∃ x, Missed ℓ M ω x} := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hH.le (by linarith))]
          gcongr
          simp only [b]
          gcongr
  set δ0 : ℝ := H / (8 * Real.exp (8 * J) * J)
  have hδb : ENNReal.ofReal δ0 * ENNReal.ofReal b = ENNReal.ofReal (H * PT * (1 / 4)) ^ 2 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    simp only [δ0, b]
    field_simp
    ring
  have hδ : ENNReal.ofReal δ0 ≤ PP {ω | ∃ x, Missed ℓ M ω x} := by
    rw [← ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top, hδb,
      mul_comm (PP _)]
    exact hmain
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδ
  exact div_le_div_of_nonneg_right (headL_prod_ge h0 h1 M) (by positivity)

theorem not_cover {ℓ : ℕ → ℝ} (N : ℕ) (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k < 1)
    (hN : ∀ k, N ≤ k → ℓ k ≤ 1 / 4) (hI : BddAbove (range (I ℓ))) : PP (Cov ℓ) < 1 := by
  obtain ⟨J0, hJ0⟩ := hI
  set J := max J0 1
  have hJ : ∀ M, I ℓ M ≤ J := fun M => (hJ0 ⟨M, rfl⟩).trans (le_max_left _ _)
  have hJpos : 0 < J := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ := (∏ k ∈ Finset.range N, (1 - ℓ k)) / (8 * Real.exp (8 * J) * J)
  have hδ : 0 < δ := div_pos (Finset.prod_pos fun k _ => by linarith [h1 k]) (by positivity)
  set U : ℕ → Set (ℕ → UnitAddCircle) := fun M => {ω | ∃ x, Missed ℓ M ω x}
  have hUm : ∀ M, MeasurableSet (U M) := fun M => (isClosed_someMissed ℓ M).measurableSet
  have hUanti : Antitone U := fun M M' h ω ⟨x, hx⟩ => ⟨x, fun k hk => hx k (by omega)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := PP) (fun M => (hUm M).nullMeasurableSet)
    hUanti ⟨0, measure_ne_top _ _⟩
  have hInter : ENNReal.ofReal δ ≤ PP (⋂ M, U M) :=
    ge_of_tendsto' hlim fun M => someMissed_lower h0 h1 hN hJ hJpos M
  have hsub : (⋂ M, U M) ⊆ (Cov ℓ)ᶜ := by
    intro ω hω
    have hcl : ∀ M, IsClosed {x : UnitAddCircle | Missed ℓ M ω x} := fun M =>
      (isClosed_missed ℓ M).preimage (Continuous.prodMk_right ω)
    have hne : (⋂ M, {x : UnitAddCircle | Missed ℓ M ω x}).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
        (fun M x hx k hk => hx k (by omega)) (fun M => Set.mem_iInter.1 hω M)
        (hcl 0).isCompact hcl
    obtain ⟨x, hx⟩ := hne
    intro hc
    obtain ⟨n, hn⟩ := hc x
    exact (Set.mem_iInter.1 hx (n + 1)) n (by omega) hn
  have hdisj : Disjoint (Cov ℓ) (⋂ M, U M) :=
    Set.disjoint_left.2 fun ω h h' => hsub h' h
  calc PP (Cov ℓ) < PP (Cov ℓ) + ENNReal.ofReal δ :=
        ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'
    _ ≤ PP (Cov ℓ) + PP (⋂ M, U M) := by gcongr
    _ = PP (Cov ℓ ∪ ⋂ M, U M) := (measure_union hdisj (MeasurableSet.iInter hUm)).symm
    _ ≤ 1 := prob_le_one

end Shepp526
