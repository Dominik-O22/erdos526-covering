module

public import Shepp526.Window
public import Shepp526.Kernel

@[expose] public section

/-!
# Covering theorems

* `cover_of_energy`: small arcs with square-summable lengths and divergent energy cover a.s.
* `cover_crude`: a union bound over a grid; covers when `E ℓ M t` beats `log (1/t)`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

/-- Every point of `[c, c + L]` is within `η` of a grid point `c + j η`, `j ≤ m`. -/
lemma exists_grid {η L c s : ℝ} (hη : 0 < η) {m : ℕ} (hm : L ≤ m * η)
    (hs : s ∈ Icc c (c + L)) : ∃ j ≤ m, |s - (c + j * η)| ≤ η := by
  have h0 : 0 ≤ (s - c) / η := div_nonneg (by linarith [hs.1]) hη.le
  refine ⟨⌊(s - c) / η⌋₊, ?_, ?_⟩
  · refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hη]; linarith [hs.2]
  · have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((s - c) / η)
    rw [le_div_iff₀ hη] at h1
    rw [div_lt_iff₀ hη] at h2
    rw [abs_le]; constructor <;> nlinarith

/-- Every uncovered configuration leaves, at each stage, a point of one of four windows. -/
lemma compl_cov_subset (ℓ : ℕ → ℝ) (M : ℕ) :
    (Cov ℓ)ᶜ ⊆ ⋃ j ∈ Finset.range 4,
      {ω | ∃ s ∈ Icc ((j : ℝ) / 4) ((j : ℝ) / 4 + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} := by
  intro ω hω
  simp only [Cov, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hω
  obtain ⟨x, hx⟩ := hω
  obtain ⟨s0, rfl⟩ : ∃ s : ℝ, (s : UnitAddCircle) = x := QuotientAddGroup.mk_surjective x
  set s := Int.fract s0
  have hs0 : 0 ≤ s := Int.fract_nonneg s0
  have hs1 : s < 1 := Int.fract_lt_one s0
  refine Set.mem_iUnion₂.2 ⟨⌊4 * s⌋₊, Finset.mem_range.2 ?_, s, ⟨?_, ?_⟩, ?_⟩
  · have := Nat.floor_lt (by linarith : 0 ≤ 4 * s) |>.2 (show 4 * s < ((4 : ℕ) : ℝ) by push_cast; linarith)
    exact this
  · have := Nat.floor_le (by linarith : 0 ≤ 4 * s); linarith
  · have := Nat.lt_floor_add_one (4 * s); linarith
  · intro k _
    have := hx k
    rwa [← AddCircle.coe_fract s0] at this

/-- Missing a window point forces missing a grid point by the shrunk arcs. -/
lemma window_subset_grid (ℓ : ℕ → ℝ) (M : ℕ) (c η : ℝ) (hη : 0 < η) (m : ℕ)
    (hm : 1 / 4 ≤ m * η) :
    {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} ⊆
      {ω | ∃ j ≤ m, Missed (shrink ℓ (2 * η)) M ω ((c + j * η : ℝ) : UnitAddCircle)} := by
  rintro ω ⟨s, hs, hmiss⟩
  obtain ⟨j, hj, hd⟩ := exists_grid hη hm hs
  exact ⟨j, hj, missed_shrink hη.le ((dist_coe_le _ _).trans hd) hmiss⟩

lemma shrink_nonneg (ℓ : ℕ → ℝ) (s : ℝ) (k : ℕ) : 0 ≤ shrink ℓ s k := le_max_right _ _

lemma shrink_le {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    shrink ℓ s k ≤ ℓ k := max_le (by linarith) (h0 k)

lemma E_shrink (ℓ : ℕ → ℝ) (M : ℕ) {s t : ℝ} (ht : 0 ≤ t) :
    E (shrink ℓ s) M t = E ℓ M (t + s) := by
  unfold E shrink
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases le_total (ℓ k - s) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left h]; congr 1; ring

/-- Window bound in terms of the energy: with `η = 1/(4m)`,
`P(window not covered) · (I_M - e^{E_M(0)}/(2m)) ≤ e^{5 Λ_M}/2`. -/
lemma window_bound {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4) (M m : ℕ)
    (hm : 0 < m) (c : ℝ) :
    PP {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} *
        ENNReal.ofReal (I ℓ M - Real.exp (E ℓ M 0) / (2 * m)) ≤
      ENNReal.ofReal (Real.exp (5 * Lam ℓ M) / 2) := by
  set η : ℝ := 1 / (4 * m) with hηdef
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hη : 0 < η := by positivity
  have hmη : (m : ℝ) * η = 1 / 4 := by rw [hηdef]; field_simp
  set r := shrink ℓ (2 * η)
  have hr0 : ∀ k, 0 ≤ r k := shrink_nonneg _ _
  have hr1 : ∀ k, r k ≤ 1 / 4 := fun k => (shrink_le h0 (by positivity) k).trans (h1 k)
  have hcore := window_core hr0 hr1 M c η hη m hmη.le
  set Pr : ℝ := ∏ k ∈ Finset.range M, (1 - r k)
  have hPr : 0 < Pr := Finset.prod_pos fun k _ => by linarith [hr1 k]
  set A : ℝ := Pr ^ 2 * Real.exp (-(5 * Lam ℓ M))
  have hA : 0 < A := by positivity
  have hLam : Lam r M ≤ Lam ℓ M := Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (hr0 k) (shrink_le h0 (by positivity) k) 2
  -- lower bound on `∫ Q`
  have hQ : A * (I ℓ M - Real.exp (E ℓ M 0) / (2 * m)) ≤ ∫ t in (0 : ℝ)..1 / 4, Qf r M t := by
    have step1 : ∫ t in (0 : ℝ)..1 / 4, A * Real.exp (E ℓ M (t + 2 * η)) ≤
        ∫ t in (0 : ℝ)..1 / 4, Qf r M t := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_E ℓ M).comp (continuous_id.add continuous_const)).rexp.const_mul A
          |>.intervalIntegrable _ _) ((continuous_Qf r M).intervalIntegrable _ _) fun t ht => ?_
      have := prod_q_lower hr0 hr1 M ht.1
      rw [E_shrink ℓ M ht.1] at this
      refine le_trans ?_ this
      rw [show E ℓ M (t + 2 * η) - 5 * Lam r M = E ℓ M (t + 2 * η) + -(5 * Lam r M) by ring,
        Real.exp_add]
      simp only [A]
      have : Real.exp (-(5 * Lam ℓ M)) ≤ Real.exp (-(5 * Lam r M)) := by
        gcongr
      have hE := Real.exp_pos (E ℓ M (t + 2 * η))
      calc Pr ^ 2 * Real.exp (-(5 * Lam ℓ M)) * Real.exp (E ℓ M (t + 2 * η))
          ≤ Pr ^ 2 * Real.exp (-(5 * Lam r M)) * Real.exp (E ℓ M (t + 2 * η)) := by gcongr
        _ = _ := by ring
    have step2 : I ℓ M - Real.exp (E ℓ M 0) / (2 * m) ≤
        ∫ t in (0 : ℝ)..1 / 4, Real.exp (E ℓ M (t + 2 * η)) := by
      rw [intervalIntegral.integral_comp_add_right (fun t => Real.exp (E ℓ M t)), zero_add]
      have hi := intervalIntegrable_expE ℓ M
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * η))
        (hi (2 * η) (1 / 4 + 2 * η))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4))
        (hi (1 / 4) (1 / 4 + 2 * η))
      have hpos : 0 ≤ ∫ t in (1 / 4 : ℝ)..1 / 4 + 2 * η, Real.exp (E ℓ M t) :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => (Real.exp_pos _).le
      have hsmall : ∫ t in (0 : ℝ)..2 * η, Real.exp (E ℓ M t) ≤ 2 * η * Real.exp (E ℓ M 0) := by
        have := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * η) (hi 0 (2 * η))
          (intervalIntegrable_const (c := Real.exp (E ℓ M 0))) fun t ht =>
            Real.exp_le_exp.2 (E_anti ℓ M ht.1)
        simpa using this
      have h2η : 2 * η * Real.exp (E ℓ M 0) = Real.exp (E ℓ M 0) / (2 * m) := by
        rw [hηdef]; field_simp; ring
      unfold I
      linarith
    calc A * (I ℓ M - Real.exp (E ℓ M 0) / (2 * m))
        ≤ A * ∫ t in (0 : ℝ)..1 / 4, Real.exp (E ℓ M (t + 2 * η)) := by gcongr
      _ = ∫ t in (0 : ℝ)..1 / 4, A * Real.exp (E ℓ M (t + 2 * η)) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ _ := step1
  have hW := measure_mono (μ := PP) (window_subset_grid ℓ M c η hη m hmη.ge)
  have key : PP {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} *
      ENNReal.ofReal (I ℓ M - Real.exp (E ℓ M 0) / (2 * m)) * ENNReal.ofReal A ≤
      ENNReal.ofReal (Real.exp (5 * Lam ℓ M) / 2) * ENNReal.ofReal A := by
    calc _ = PP {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} *
          ENNReal.ofReal (A * (I ℓ M - Real.exp (E ℓ M 0) / (2 * m))) := by
          rw [ENNReal.ofReal_mul hA.le]; ring
      _ ≤ PP {ω | ∃ j ≤ m, Missed r M ω ((c + j * η : ℝ) : UnitAddCircle)} *
          ENNReal.ofReal (∫ t in (0 : ℝ)..1 / 4, Qf r M t) := by
          gcongr
      _ ≤ ENNReal.ofReal (1 / 2 * Pr ^ 2) := hcore
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [A]
          rw [show Real.exp (5 * Lam ℓ M) / 2 * (Pr ^ 2 * Real.exp (-(5 * Lam ℓ M))) =
            1 / 2 * Pr ^ 2 * (Real.exp (5 * Lam ℓ M) * Real.exp (-(5 * Lam ℓ M))) by ring,
            ← Real.exp_add]
          simp
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 key

lemma measure_eq_one_of_compl_le {S : Set (ℕ → UnitAddCircle)}
    (h : ∀ ε : NNReal, 0 < ε → PP Sᶜ ≤ ε) : PP S = 1 := by
  have h0 : PP Sᶜ = 0 :=
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => by simpa using h ε hε) (zero_le)
  refine le_antisymm prob_le_one ?_
  have := measure_union_le (μ := PP) S Sᶜ
  rwa [Set.union_compl_self, measure_univ, h0, add_zero] at this

theorem cover_of_energy {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4)
    (hsq : Summable fun k => ℓ k ^ 2) (hI : Tendsto (I ℓ) atTop atTop) : PP (Cov ℓ) = 1 := by
  refine measure_eq_one_of_compl_le fun ε hε => ?_
  have hεR : (0 : ℝ) < ε := hε
  set Λ := ∑' k, ℓ k ^ 2
  have hLam : ∀ M, Lam ℓ M ≤ Λ := fun M =>
    hsq.sum_le_tsum _ fun k _ => sq_nonneg _
  set B : ℝ := 8 * Real.exp (5 * Λ) / ε
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hI (1 + B)).exists
  set m : ℕ := ⌈Real.exp (E ℓ M 0) / 2⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsmall : Real.exp (E ℓ M 0) / (2 * m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Nat.le_ceil (Real.exp (E ℓ M 0) / 2)
    have : (m : ℝ) = ⌈Real.exp (E ℓ M 0) / 2⌉₊ + 1 := by simp [m]
    linarith
  have hB : 0 < B := by positivity
  have hwin : ∀ c : ℝ, PP {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} ≤
      ENNReal.ofReal (ε / 4) := by
    intro c
    have hw := window_bound h0 h1 M m hm c
    have hX : ENNReal.ofReal B ≤ ENNReal.ofReal (I ℓ M - Real.exp (E ℓ M 0) / (2 * m)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hexp : Real.exp (5 * Lam ℓ M) / 2 ≤ ε / 4 * B := by
      simp only [B]
      rw [show (ε : ℝ) / 4 * (8 * Real.exp (5 * Λ) / ε) = 2 * Real.exp (5 * Λ) by
        field_simp; ring]
      have := Real.exp_le_exp.2 (by linarith [hLam M] : 5 * Lam ℓ M ≤ 5 * Λ)
      linarith [Real.exp_pos (5 * Λ)]
    have : PP {ω | ∃ s ∈ Icc c (c + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} *
        ENNReal.ofReal B ≤ ENNReal.ofReal (ε / 4) * ENNReal.ofReal B := by
      calc _ ≤ _ := mul_le_mul_right hX _
        _ ≤ _ := hw
        _ ≤ ENNReal.ofReal (ε / 4 * B) := ENNReal.ofReal_le_ofReal hexp
        _ = _ := ENNReal.ofReal_mul (by positivity)
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hB).ne' ENNReal.ofReal_ne_top).1 this
  calc PP (Cov ℓ)ᶜ ≤ ∑ j ∈ Finset.range 4,
        PP {ω | ∃ s ∈ Icc ((j : ℝ) / 4) ((j : ℝ) / 4 + 1 / 4), Missed ℓ M ω (s : UnitAddCircle)} :=
        (measure_mono (compl_cov_subset ℓ M)).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.range 4, ENNReal.ofReal (ε / 4) := Finset.sum_le_sum fun j _ => hwin _
    _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by norm_num)]
        rw [show ((4 : ℕ) : ℝ) * (ε / 4) = ε by push_cast; ring]
        exact ENNReal.ofReal_coe_nnreal

theorem cover_crude {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1)
    (h : ∀ ε > 0, ∃ t, 0 < t ∧ t ≤ 1 / 8 ∧ ∃ M, Real.exp (-E ℓ M t) ≤ ε * t) :
    PP (Cov ℓ) = 1 := by
  refine measure_eq_one_of_compl_le fun ε hε => ?_
  have hεR : (0 : ℝ) < ε := hε
  obtain ⟨t, ht0, ht1, M, hM⟩ := h (ε / 3) (by positivity)
  set η := t / 2
  have hη : 0 < η := by positivity
  set m : ℕ := ⌈2 / t⌉₊
  have hm1 : (1 : ℝ) ≤ m * η := by
    have := Nat.le_ceil (2 / t)
    simp only [η]
    rw [div_le_iff₀ ht0] at this
    linarith
  have hmle : (m : ℝ) ≤ 2 / t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set r := shrink ℓ (2 * η)
  have hr0 : ∀ k, 0 ≤ r k := shrink_nonneg _ _
  have hr1 : ∀ k, r k ≤ 1 := fun k => (shrink_le h0 (by positivity) k).trans (h1 k)
  have hsub : (Cov ℓ)ᶜ ⊆ ⋃ j ∈ Finset.range (m + 1),
      {ω | Missed r M ω (((0 : ℝ) + j * η : ℝ) : UnitAddCircle)} := by
    intro ω hω
    simp only [Cov, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hω
    obtain ⟨x, hx⟩ := hω
    obtain ⟨s0, rfl⟩ : ∃ s : ℝ, (s : UnitAddCircle) = x := QuotientAddGroup.mk_surjective x
    have hs : Int.fract s0 ∈ Icc (0 : ℝ) (0 + 1) :=
      ⟨Int.fract_nonneg s0, by linarith [Int.fract_lt_one s0]⟩
    obtain ⟨j, hj, hd⟩ := exists_grid hη (by linarith) hs
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    refine missed_shrink hη.le ((dist_coe_le _ _).trans hd) fun k _ => ?_
    have := hx k
    rwa [← AddCircle.coe_fract s0] at this
  have hpt : ∀ x : UnitAddCircle, PP {ω | Missed r M ω x} ≤ ENNReal.ofReal (ε / 3 * t) := by
    intro x
    rw [PP_missed hr0 hr1]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hM)
    have h2η : 2 * η = t := by simp only [η]; ring
    have hE : E ℓ M t = ∑ k ∈ Finset.range M, r k := by
      simp only [r, h2η, E, shrink]
    rw [hE, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun k _ => by linarith [hr1 k]) fun k _ => by
      linarith [Real.add_one_le_exp (-r k)]
  calc PP (Cov ℓ)ᶜ ≤ ∑ j ∈ Finset.range (m + 1),
        PP {ω | Missed r M ω (((0 : ℝ) + j * η : ℝ) : UnitAddCircle)} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (ε / 3 * t) :=
        Finset.sum_le_sum fun j _ => hpt _
    _ = ENNReal.ofReal ((m + 1) * (ε / 3 * t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast; rfl
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((m : ℝ) + 1) * t ≤ 3 := by
          have := mul_le_mul_of_nonneg_right hmle ht0.le
          rw [add_mul, div_mul_cancel₀ _ ht0.ne', one_mul] at this
          nlinarith
        nlinarith
    _ = ε := ENNReal.ofReal_coe_nnreal

end Shepp526
