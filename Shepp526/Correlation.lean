module

public import Shepp526.Basic

@[expose] public section

/-!
# Peeling off the first arc, and the correlation inequality

`PP` is the image of `lam ⊗ PP` under `(z, ω) ↦ cons z ω`, so a measurable event splits as
`PP S = ∫⁻ z, PP {ω | cons z ω ∈ S} ∂lam`. Induction on the number of arcs with this split gives
the correlation inequality `correlation`: given that `x` is missed, also asking `y` to be missed
can only help the points of `G` to be covered, provided an arc that misses `x` and contains `y`
contains no point of `G`.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

/-- Prepend a centre to a sequence of centres. -/
def cons (z : UnitAddCircle) (ω : ℕ → UnitAddCircle) : ℕ → UnitAddCircle :=
  fun n => Nat.casesOn n z ω

@[simp] lemma cons_zero (z : UnitAddCircle) (ω : ℕ → UnitAddCircle) : cons z ω 0 = z := rfl
@[simp] lemma cons_succ (z : UnitAddCircle) (ω : ℕ → UnitAddCircle) (k : ℕ) :
    cons z ω (k + 1) = ω k := rfl

lemma measurable_cons : Measurable fun p : UnitAddCircle × (ℕ → UnitAddCircle) => cons p.1 p.2 := by
  refine Measurable.of_eval fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma map_cons : (lam.prod PP).map (fun p => cons p.1 p.2) = PP := by
  have range_box : ∀ (K : ℕ) (T : ℕ → Set UnitAddCircle), (∀ i, MeasurableSet (T i)) →
      (lam.prod PP).map (fun p => cons p.1 p.2) (Set.pi (↑(Finset.range (K + 1))) T) =
        ∏ i ∈ Finset.range (K + 1), lam (T i) := by
    intro K T hT
    rw [Measure.map_apply measurable_cons
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hT i)]
    have hpre : (fun p : UnitAddCircle × (ℕ → UnitAddCircle) => cons p.1 p.2) ⁻¹'
        Set.pi (↑(Finset.range (K + 1))) T =
        T 0 ×ˢ Set.pi (↑(Finset.range K)) fun k => T (k + 1) := by
      ext ⟨z, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h
        exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => exact h0
        | succ k => exact h k (by omega)
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => hT (k + 1)),
      Finset.prod_range_succ' _ K, mul_comm]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range s
  have hsub : s ⊆ Finset.range (K + 1) := hK.trans (Finset.range_subset_range.2 (by omega))
  classical
  let T : ℕ → Set UnitAddCircle := fun i => if i ∈ s then t i else Set.univ
  have hT : ∀ i, MeasurableSet (T i) := fun i => by
    dsimp only [T]; split_ifs with h
    · exact ht i
    · exact MeasurableSet.univ
  have hbox : Set.pi (↑s) t = Set.pi (↑(Finset.range (K + 1))) T := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, T]
    constructor
    · intro h i _
      split_ifs with his
      · exact h i his
      · exact Set.mem_univ _
    · intro h i hi
      simpa [hi] using h i (hsub hi)
  rw [hbox, range_box K T hT, Finset.prod_congr rfl fun i _ =>
    show lam (T i) = if i ∈ s then lam (t i) else 1 by
      dsimp only [T]; split_ifs <;> simp,
    Finset.prod_ite_mem, Finset.inter_eq_right.2 hsub]

/-- Fubini over the first centre. -/
lemma PP_eq_lintegral {S : Set (ℕ → UnitAddCircle)} (hS : MeasurableSet S) :
    PP S = ∫⁻ z, PP {ω | cons z ω ∈ S} ∂lam := by
  conv_lhs => rw [← map_cons]
  rw [Measure.map_apply measurable_cons hS, Measure.prod_apply (measurable_cons hS)]
  rfl

lemma missed_succ {r : ℕ → ℝ} {M : ℕ} {z : UnitAddCircle} {ω : ℕ → UnitAddCircle}
    {x : UnitAddCircle} :
    Missed r (M + 1) (cons z ω) x ↔ x ∉ ball z (r 0 / 2) ∧ Missed (fun k => r (k + 1)) M ω x := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => exact h k (by omega)

/-- `G` is covered at stage `M`. -/
def CovSet (r : ℕ → ℝ) (M : ℕ) (U : Finset UnitAddCircle) : Set (ℕ → UnitAddCircle) :=
  {ω | ∀ g ∈ U, ¬ Missed r M ω g}

lemma measurableSet_covSet (r : ℕ → ℝ) (M : ℕ) (U : Finset UnitAddCircle) :
    MeasurableSet (CovSet r M U) := by
  have : CovSet r M U = ⋂ g ∈ U, {ω | Missed r M ω g}ᶜ := by
    ext ω; simp [CovSet]
  rw [this]
  exact Finset.measurableSet_biInter _ fun g _ => (measurableSet_missed r M g).compl

/-- Correlation inequality, for every `U ⊆ G` simultaneously. -/
theorem correlation_aux (G : Finset UnitAddCircle) (x y : UnitAddCircle) :
    ∀ (M : ℕ) (r : ℕ → ℝ),
      (∀ k < M, ∀ z, x ∉ ball z (r k / 2) → y ∈ ball z (r k / 2) → ∀ g ∈ G, g ∉ ball z (r k / 2)) →
      ∀ U ⊆ G,
      PP (CovSet r M U ∩ {ω | Missed r M ω x}) * PP {ω | Missed r M ω x ∧ Missed r M ω y} ≤
        PP (CovSet r M U ∩ {ω | Missed r M ω x ∧ Missed r M ω y}) * PP {ω | Missed r M ω x} := by
  intro M
  induction M with
  | zero =>
    intro r _ U _
    have h0 : ∀ ω x, Missed r 0 ω x := fun ω x k hk => absurd hk (Nat.not_lt_zero k)
    simp [h0]
  | succ M ih =>
    intro r hH U hU
    classical
    set r' : ℕ → ℝ := fun k => r (k + 1)
    have hH' : ∀ k < M, ∀ z, x ∉ ball z (r' k / 2) → y ∈ ball z (r' k / 2) →
        ∀ g ∈ G, g ∉ ball z (r' k / 2) := fun k hk => hH (k + 1) (by omega)
    set X : Set UnitAddCircle := {z | x ∉ ball z (r 0 / 2)}
    set Y : Set UnitAddCircle := {z | y ∉ ball z (r 0 / 2)}
    have hXm : MeasurableSet X := by
      have : X = (ball x (r 0 / 2))ᶜ := by ext z; simp [X, dist_comm]
      rw [this]; exact measurableSet_ball.compl
    have hYm : MeasurableSet Y := by
      have : Y = (ball y (r 0 / 2))ᶜ := by ext z; simp [Y, dist_comm]
      rw [this]; exact measurableSet_ball.compl
    -- the part of `U` left uncovered by the first arc
    let Uz : UnitAddCircle → Finset UnitAddCircle := fun z => U.filter (· ∉ ball z (r 0 / 2))
    have hUz : ∀ z, Uz z ⊆ G := fun z => (Finset.filter_subset _ _).trans hU
    let c : Finset UnitAddCircle → ℝ≥0∞ := fun V => PP (CovSet r' M V ∩ {ω | Missed r' M ω x})
    let d : Finset UnitAddCircle → ℝ≥0∞ :=
      fun V => PP (CovSet r' M V ∩ {ω | Missed r' M ω x ∧ Missed r' M ω y})
    let p : ℝ≥0∞ := PP {ω | Missed r' M ω x}
    let qq : ℝ≥0∞ := PP {ω | Missed r' M ω x ∧ Missed r' M ω y}
    have mx : ∀ (s : ℕ → ℝ) (N : ℕ) (u : UnitAddCircle), MeasurableSet {ω | Missed s N ω u} :=
      measurableSet_missed
    have mxy : ∀ (s : ℕ → ℝ) (N : ℕ) (u v : UnitAddCircle),
        MeasurableSet {ω | Missed s N ω u ∧ Missed s N ω v} :=
      fun s N u v => (mx s N u).inter (mx s N v)
    have hcov_cons : ∀ z ω, cons z ω ∈ CovSet r (M + 1) U ↔ ω ∈ CovSet r' M (Uz z) := by
      intro z ω
      simp only [CovSet, Set.mem_ofPred_eq, missed_succ, Uz, Finset.mem_filter]
      exact ⟨fun h g hg h' => h g hg.1 ⟨hg.2, h'⟩, fun h g hg h' => h g ⟨hg, h'.1⟩ h'.2⟩
    -- the four splits
    have hc : PP (CovSet r (M + 1) U ∩ {ω | Missed r (M + 1) ω x}) = ∫⁻ z in X, c (Uz z) ∂lam := by
      rw [PP_eq_lintegral ((measurableSet_covSet _ _ _).inter (mx _ _ _)),
        ← lintegral_indicator hXm]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ X
      · rw [indicator_of_mem hz]
        congr 1; ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hcov_cons, missed_succ]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz, h.2⟩⟩
      · rw [indicator_of_notMem hz]
        convert measure_empty (μ := PP)
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, missed_succ, Set.mem_empty_iff_false,
          iff_false]
        exact fun h => hz h.2.1
    have hd : PP (CovSet r (M + 1) U ∩ {ω | Missed r (M + 1) ω x ∧ Missed r (M + 1) ω y}) =
        ∫⁻ z in X ∩ Y, d (Uz z) ∂lam := by
      rw [PP_eq_lintegral ((measurableSet_covSet _ _ _).inter (mxy _ _ _ _)),
        ← lintegral_indicator (hXm.inter hYm)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ X ∩ Y
      · rw [indicator_of_mem hz]
        congr 1; ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hcov_cons, missed_succ]
        exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.2.2⟩, fun h => ⟨h.1, ⟨hz.1, h.2.1⟩, ⟨hz.2, h.2.2⟩⟩⟩
      · rw [indicator_of_notMem hz]
        convert measure_empty (μ := PP)
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, missed_succ, Set.mem_empty_iff_false,
          iff_false]
        exact fun h => hz ⟨h.2.1.1, h.2.2.1⟩
    have hp : PP {ω | Missed r (M + 1) ω x} = lam X * p := by
      rw [PP_eq_lintegral (mx _ _ _), mul_comm, ← setLIntegral_const, ← lintegral_indicator hXm]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ X
      · rw [indicator_of_mem hz]
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, missed_succ]
        exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      · rw [indicator_of_notMem hz]
        convert measure_empty (μ := PP)
        ext ω
        simp only [Set.mem_ofPred_eq, missed_succ, Set.mem_empty_iff_false, iff_false]
        exact fun h => hz h.1
    have hq : PP {ω | Missed r (M + 1) ω x ∧ Missed r (M + 1) ω y} = lam (X ∩ Y) * qq := by
      rw [PP_eq_lintegral (mxy _ _ _ _), mul_comm, ← setLIntegral_const,
        ← lintegral_indicator (hXm.inter hYm)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ X ∩ Y
      · rw [indicator_of_mem hz]
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, missed_succ]
        exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hz.1, h.1⟩, ⟨hz.2, h.2⟩⟩⟩
      · rw [indicator_of_notMem hz]
        convert measure_empty (μ := PP)
        ext ω
        simp only [Set.mem_ofPred_eq, missed_succ, Set.mem_empty_iff_false, iff_false]
        exact fun h => hz ⟨h.1.1, h.2.1⟩
    rw [hc, hd, hp, hq]
    -- facts used in the chain
    have hIH : ∀ z, c (Uz z) * qq ≤ d (Uz z) * p := fun z => ih r' hH' (Uz z) (hUz z)
    have hanti : ∀ z, d U ≤ d (Uz z) := fun z => measure_mono fun ω hω =>
      ⟨fun g hg => hω.1 g (Finset.mem_filter.1 hg).1, hω.2⟩
    have hH0 : ∀ z ∈ X \ Y, Uz z = U := by
      intro z hz
      refine Finset.filter_true_of_mem fun g hg => ?_
      have hy : y ∈ ball z (r 0 / 2) := by simpa [Y] using hz.2
      exact hH 0 (by omega) z hz.1 hy g (hU hg)
    have hqq : qq ≠ ⊤ := measure_ne_top _ _
    have hsplit : X = (X ∩ Y) ∪ (X \ Y) := (Set.inter_union_diff X Y).symm
    have hdisj : Disjoint (X ∩ Y) (X \ Y) := Set.disjoint_sdiff_inter.symm
    set D := ∫⁻ z in X ∩ Y, d (Uz z) ∂lam
    have h1 : (∫⁻ z in X, c (Uz z) ∂lam) * qq ≤ p * (D + lam (X \ Y) * d U) := by
      rw [← lintegral_mul_const' _ _ hqq]
      calc ∫⁻ z in X, c (Uz z) * qq ∂lam ≤ ∫⁻ z in X, p * d (Uz z) ∂lam :=
            lintegral_mono fun z => (hIH z).trans_eq (mul_comm _ _)
        _ = p * ∫⁻ z in X, d (Uz z) ∂lam := lintegral_const_mul' _ _ (measure_ne_top _ _)
        _ = p * (D + lam (X \ Y) * d U) := by
            congr 1
            rw [hsplit, lintegral_union (hXm.diff hYm) hdisj, ← hsplit]
            congr 1
            rw [setLIntegral_congr_fun (hXm.diff hYm) (fun z hz => by rw [hH0 z hz]),
              setLIntegral_const, mul_comm]
    have h2 : lam (X ∩ Y) * d U ≤ D := by
      rw [mul_comm, ← setLIntegral_const]
      exact lintegral_mono fun z => hanti z
    have hX : lam X = lam (X ∩ Y) + lam (X \ Y) := by
      rw [← measure_union hdisj (hXm.diff hYm), ← hsplit]
    calc (∫⁻ z in X, c (Uz z) ∂lam) * (lam (X ∩ Y) * qq)
        = lam (X ∩ Y) * ((∫⁻ z in X, c (Uz z) ∂lam) * qq) := by ring
      _ ≤ lam (X ∩ Y) * (p * (D + lam (X \ Y) * d U)) := by gcongr
      _ = p * (lam (X ∩ Y) * D + lam (X \ Y) * (lam (X ∩ Y) * d U)) := by ring
      _ ≤ p * (lam (X ∩ Y) * D + lam (X \ Y) * D) := by gcongr
      _ = D * (lam X * p) := by rw [hX]; ring

end Shepp526
