module

public import Mathlib

@[expose] public section

/-!
# Shepp's covering theorem: definitions and circle geometry

Arcs on `UnitAddCircle` are open balls `ball z (ℓ / 2)` (length `ℓ`). Centres are i.i.d. uniform
under `PP = infinitePi lam`.
-/

open MeasureTheory Metric Set Filter

namespace Shepp526

/-- Haar probability measure on the circle. -/
noncomputable abbrev lam : Measure UnitAddCircle := AddCircle.haarAddCircle

/-- Law of the sequence of arc centres. -/
noncomputable abbrev PP : Measure (ℕ → UnitAddCircle) := Measure.infinitePi fun _ : ℕ => lam

/-- The arcs of lengths `ℓ` cover the circle. -/
def Cov (ℓ : ℕ → ℝ) : Set (ℕ → UnitAddCircle) :=
  {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ ball (ω n) (ℓ n / 2)}

/-- `x` lies in none of the arcs `k < M`. -/
def Missed (ℓ : ℕ → ℝ) (M : ℕ) (ω : ℕ → UnitAddCircle) (x : UnitAddCircle) : Prop :=
  ∀ k < M, x ∉ ball (ω k) (ℓ k / 2)

/-- Overlap exponent at stage `M`: `∑_{k<M} (ℓ k - t)⁺`. -/
noncomputable def E (ℓ : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range M, max (ℓ k - t) 0

/-- Stage-`M` energy `∫₀^{1/4} exp (E ℓ M t) dt`. -/
noncomputable def I (ℓ : ℕ → ℝ) (M : ℕ) : ℝ := ∫ t in (0 : ℝ)..1 / 4, Real.exp (E ℓ M t)

/-- Single-arc two-point miss probability `1 - ℓ - min t ℓ`. -/
noncomputable def q (ℓ t : ℝ) : ℝ := 1 - ℓ - min t ℓ

/-- Shrunk lengths `(ℓ k - s)⁺`. -/
noncomputable def shrink (ℓ : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℝ := max (ℓ k - s) 0

/-! ### Geometry -/

lemma coe_sub_int (x : ℝ) (n : ℤ) : ((x - n : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub]; simp

lemma norm_coe_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 2) : ‖(v : UnitAddCircle)‖ = |v| :=
  (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by simpa using h)

lemma dist_coe (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = ‖((x - y : ℝ) : UnitAddCircle)‖ := by
  rw [dist_eq_norm, AddCircle.coe_sub]

lemma dist_coe_le (a b : ℝ) : dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_coe, UnitAddCircle.norm_eq]
  simpa using round_le (a - b) 0

lemma norm_coe_lt_iff {v r : ℝ} (hr : r ≤ 1 / 2) (hv : |v| < 1 - r) :
    ‖(v : UnitAddCircle)‖ < r ↔ |v| < r := by
  rcases le_or_gt r 0 with hr0 | hr0
  · exact ⟨fun h => absurd h (not_lt.2 ((norm_nonneg _).trans' hr0)),
      fun h => absurd h (not_lt.2 ((abs_nonneg _).trans' hr0))⟩
  rcases le_or_gt |v| (1 / 2) with h | h
  · rw [norm_coe_of_abs_le h]
  · have hfalse : ¬ |v| < r := by linarith
    simp only [hfalse, iff_false, not_lt]
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h hv
      have : ((v - (1 : ℤ) : ℝ) : UnitAddCircle) = v := coe_sub_int v 1
      rw [← this, norm_coe_of_abs_le (by push_cast; rw [abs_le]; constructor <;> linarith)]
      push_cast; rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg hv0] at h hv
      have : ((v - (-1 : ℤ) : ℝ) : UnitAddCircle) = v := coe_sub_int v (-1)
      rw [← this, norm_coe_of_abs_le (by push_cast; rw [abs_le]; constructor <;> linarith)]
      push_cast; rw [abs_of_pos (by linarith)]; linarith

/-- A real lift `ζ` of `z` with `|ζ - a| ≤ 1/2`. -/
lemma exists_lift_near (z : UnitAddCircle) (a : ℝ) :
    ∃ ζ : ℝ, (ζ : UnitAddCircle) = z ∧ |ζ - a| ≤ 1 / 2 := by
  obtain ⟨ζ0, rfl⟩ : ∃ s : ℝ, (s : UnitAddCircle) = z := QuotientAddGroup.mk_surjective z
  refine ⟨ζ0 - round (ζ0 - a), coe_sub_int _ _, ?_⟩
  have := abs_sub_round (ζ0 - a)
  rwa [show ζ0 - round (ζ0 - a) - a = ζ0 - a - round (ζ0 - a) by ring]

lemma lam_eq_volume : lam = (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

lemma lam_ball (x : UnitAddCircle) {r : ℝ} (hr : r ≤ 1 / 2) :
    lam (ball x r) = ENNReal.ofReal (2 * r) := by
  rw [lam_eq_volume, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    min_eq_right (by linarith)]

/-- An arc of radius `≤ 1/8` meets a real segment of length `≤ 1/2` in an interval. -/
lemma mem_ball_of_between {r : ℝ} (hr : r ≤ 1 / 8) (z : UnitAddCircle) {u v w : ℝ}
    (huv : u ≤ v) (hvw : v ≤ w) (hspan : w - u ≤ 1 / 2)
    (hu : (u : UnitAddCircle) ∈ ball z r) (hw : (w : UnitAddCircle) ∈ ball z r) :
    (v : UnitAddCircle) ∈ ball z r := by
  obtain ⟨ζ, rfl, hζ⟩ := exists_lift_near z u
  rw [mem_ball, dist_coe] at hu hw ⊢
  have hu' : |u - ζ| < r := by
    rwa [norm_coe_of_abs_le (by rwa [abs_sub_comm])] at hu
  have hw' : |w - ζ| < r := by
    rwa [norm_coe_lt_iff (by linarith) (by rw [abs_lt] at hu' ⊢; constructor <;> linarith)] at hw
  refine lt_of_le_of_lt ?_ (show |v - ζ| < r by
    rw [abs_lt] at hu' hw' ⊢; constructor <;> linarith)
  rw [UnitAddCircle.norm_eq]; simpa using round_le (v - ζ) 0

lemma measurableSet_not_mem_ball (x : UnitAddCircle) (r : ℝ) :
    MeasurableSet {z : UnitAddCircle | x ∉ ball z r} := by
  have : {z : UnitAddCircle | x ∉ ball z r} = (ball x r)ᶜ := by ext z; simp [dist_comm]
  rw [this]; exact measurableSet_ball.compl

lemma not_mem_ball_set (x : UnitAddCircle) (r : ℝ) :
    {z : UnitAddCircle | x ∉ ball z r} = (ball x r)ᶜ := by ext z; simp [dist_comm]

/-- Two arcs of radius `r ≤ 1/8` at distance `t ∈ [0, 1/4]` meet in the arc of radius `r - t/2`
around the midpoint. -/
lemma ball_inter_ball {r t : ℝ} (hr : r ≤ 1 / 8) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) (x : ℝ) :
    ball (x : UnitAddCircle) r ∩ ball ((x + t : ℝ) : UnitAddCircle) r =
      ball ((x + t / 2 : ℝ) : UnitAddCircle) (r - t / 2) := by
  ext z
  obtain ⟨ζ, rfl, hζ⟩ := exists_lift_near z (x + t / 2)
  simp only [Set.mem_inter_iff, mem_ball, dist_coe]
  rw [abs_le] at hζ
  rw [norm_coe_lt_iff (by linarith) (by rw [abs_lt]; constructor <;> linarith),
    norm_coe_lt_iff (by linarith) (by rw [abs_lt]; constructor <;> linarith),
    norm_coe_lt_iff (by linarith) (by rw [abs_lt]; constructor <;> linarith)]
  simp only [abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two-point miss probability of one arc. -/
lemma lam_two_miss {ℓ t : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 4) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4)
    (x : ℝ) :
    lam {z | (x : UnitAddCircle) ∉ ball z (ℓ / 2) ∧ ((x + t : ℝ) : UnitAddCircle) ∉ ball z (ℓ / 2)}
      = ENNReal.ofReal (q ℓ t) := by
  set B1 := ball (x : UnitAddCircle) (ℓ / 2)
  set B2 := ball ((x + t : ℝ) : UnitAddCircle) (ℓ / 2)
  have hset : {z | (x : UnitAddCircle) ∉ ball z (ℓ / 2) ∧
      ((x + t : ℝ) : UnitAddCircle) ∉ ball z (ℓ / 2)} = (B1 ∪ B2)ᶜ := by
    ext z; simp [B1, B2, dist_comm]
  have hB1 : lam B1 = ENNReal.ofReal ℓ := by rw [lam_ball _ (by linarith)]; ring_nf
  have hB2 : lam B2 = ENNReal.ofReal ℓ := by rw [lam_ball _ (by linarith)]; ring_nf
  have hI : lam (B1 ∩ B2) = ENNReal.ofReal (ℓ - t) := by
    rw [ball_inter_ball (by linarith) ht0 ht, lam_ball _ (by linarith)]; ring_nf
  have hU := measure_union_add_inter (μ := lam) B1 (show MeasurableSet B2 from measurableSet_ball)
  rw [hB1, hB2, hI] at hU
  have hmin : 0 ≤ ℓ + min t ℓ := by have := le_min ht0 hℓ0; linarith
  have hU' : lam (B1 ∪ B2) = ENNReal.ofReal (ℓ + min t ℓ) := by
    have e : ENNReal.ofReal ℓ + ENNReal.ofReal ℓ =
        ENNReal.ofReal (ℓ + min t ℓ) + ENNReal.ofReal (ℓ - t) := by
      rw [← ENNReal.ofReal_add hℓ0 hℓ0]
      rcases le_total t ℓ with h | h
      · rw [min_eq_left h, ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (by linarith : ℓ - t ≤ 0), add_zero]
    rw [e] at hU
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hU
  rw [hset, prob_compl_eq_one_sub (measurableSet_ball.union measurableSet_ball), hU',
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hmin]
  unfold q; ring_nf

lemma lam_miss {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1) (x : UnitAddCircle) :
    lam {z | x ∉ ball z (ℓ / 2)} = ENNReal.ofReal (1 - ℓ) := by
  rw [not_mem_ball_set, prob_compl_eq_one_sub measurableSet_ball, lam_ball _ (by linarith),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  ring_nf

/-! ### Boxes under `PP` -/

lemma PP_box (M : ℕ) (B : ℕ → Set UnitAddCircle) (hB : ∀ k, MeasurableSet (B k)) :
    PP {ω | ∀ k < M, ω k ∈ B k} = ∏ k ∈ Finset.range M, lam (B k) := by
  have : {ω : ℕ → UnitAddCircle | ∀ k < M, ω k ∈ B k} = Set.pi (↑(Finset.range M)) B := by
    ext ω; simp
  rw [this, Measure.infinitePi_pi _ fun k _ => hB k]

lemma PP_missed {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1) (M : ℕ) (x : UnitAddCircle) :
    PP {ω | Missed ℓ M ω x} = ENNReal.ofReal (∏ k ∈ Finset.range M, (1 - ℓ k)) := by
  have := PP_box M (fun k => {z | x ∉ ball z (ℓ k / 2)}) fun k => measurableSet_not_mem_ball _ _
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => by linarith [h1 k]]
  rw [Finset.prod_congr rfl fun k _ => (lam_miss (h0 k) (h1 k) x).symm]
  exact this

lemma PP_missed_two {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h1 : ∀ k, ℓ k ≤ 1 / 4) (M : ℕ) (x : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    PP {ω | Missed ℓ M ω x ∧ Missed ℓ M ω ((x + t : ℝ))} =
      ENNReal.ofReal (∏ k ∈ Finset.range M, q (ℓ k) t) := by
  have := PP_box M (fun k => {z | (x : UnitAddCircle) ∉ ball z (ℓ k / 2) ∧
      ((x + t : ℝ) : UnitAddCircle) ∉ ball z (ℓ k / 2)})
    fun k => (measurableSet_not_mem_ball _ _).inter (measurableSet_not_mem_ball _ _)
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => by
    unfold q; linarith [h1 k, min_le_right t (ℓ k)]]
  rw [Finset.prod_congr rfl fun k _ => (lam_two_miss (h0 k) (h1 k) ht0 ht x).symm, ← this]
  congr 1; ext ω
  simp only [Missed, Set.mem_ofPred_eq]
  exact ⟨fun h k hk => ⟨h.1 k hk, h.2 k hk⟩,
    fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩⟩

/-! ### Measurability -/

lemma isClosed_missed (ℓ : ℕ → ℝ) (M : ℕ) :
    IsClosed {p : (ℕ → UnitAddCircle) × UnitAddCircle | Missed ℓ M p.1 p.2} := by
  have : {p : (ℕ → UnitAddCircle) × UnitAddCircle | Missed ℓ M p.1 p.2} =
      ⋂ k ∈ Finset.range M, {p | ℓ k / 2 ≤ dist p.2 (p.1 k)} := by
    ext p; simp [Missed]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_le continuous_const (by fun_prop)

lemma measurableSet_missed (ℓ : ℕ → ℝ) (M : ℕ) (x : UnitAddCircle) :
    MeasurableSet {ω : ℕ → UnitAddCircle | Missed ℓ M ω x} :=
  ((isClosed_missed ℓ M).preimage (Continuous.prodMk_left x)).measurableSet

lemma measurableSet_missed_real (ℓ : ℕ → ℝ) (M : ℕ) :
    MeasurableSet {p : (ℕ → UnitAddCircle) × ℝ | Missed ℓ M p.1 (p.2 : UnitAddCircle)} := by
  have hc : Continuous fun p : (ℕ → UnitAddCircle) × ℝ => (p.1, (p.2 : UnitAddCircle)) :=
    continuous_fst.prodMk (AddCircle.continuous_mk' 1 |>.comp continuous_snd)
  exact ((isClosed_missed ℓ M).preimage hc).measurableSet

/-- Shrinking: if `x` is within `η` of `g` and `x` is missed by the arcs `ℓ`, then `g` is missed
by the arcs shrunk by `2η`. -/
lemma missed_shrink {ℓ : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) {M : ℕ} {ω : ℕ → UnitAddCircle}
    {x g : UnitAddCircle} (hxg : dist x g ≤ η) (hx : Missed ℓ M ω x) :
    Missed (shrink ℓ (2 * η)) M ω g := by
  intro k hk hg
  rw [mem_ball] at hg
  apply hx k hk
  rw [mem_ball]
  have hpos : 0 < shrink ℓ (2 * η) k := by
    have := dist_nonneg (x := g) (y := ω k); linarith
  have : shrink ℓ (2 * η) k = ℓ k - 2 * η := by
    unfold shrink at hpos ⊢; exact max_eq_left (by by_contra h; rw [max_eq_right (by linarith)] at hpos; linarith)
  calc dist x (ω k) ≤ dist x g + dist g (ω k) := dist_triangle _ _ _
    _ < η + (ℓ k - 2 * η) / 2 := by rw [← this]; linarith
    _ = ℓ k / 2 := by ring

end Shepp526
