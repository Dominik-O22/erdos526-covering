module

public import Shepp526.Energy

@[expose] public section

/-!
# Energy versus the Shepp series for nonincreasing lengths
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Shepp526

/-- Summand of the Shepp series: `exp (ℓ 0 + ⋯ + ℓ n) / (n + 1)²`. -/
noncomputable def sheppTerm (ℓ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (∑ k ∈ Finset.range (n + 1), ℓ k) / ((n : ℝ) + 1) ^ 2

lemma sheppTerm_nonneg (ℓ : ℕ → ℝ) (n : ℕ) : 0 ≤ sheppTerm ℓ n := by
  unfold sheppTerm; positivity

/-- Divergent Shepp series forces infinite energy: on `[1/(n+5), 1/(n+4))` the first `n + 4`
arcs alone give the integrand at least `exp (ℓ 0 + ⋯ + ℓ (n+3) - 1)`. -/
lemma energy_top_of_not_summable {ℓ : ℕ → ℝ}
    (h : ¬ Summable (sheppTerm ℓ)) : Energy ℓ = ⊤ := by
  let J : ℕ → Set ℝ := fun n => Ico (1 / ((n : ℝ) + 5)) (1 / ((n : ℝ) + 4))
  let c : ℝ := Real.exp (-1) / 2
  have hJ : ∀ n, J n ⊆ Ioo 0 (1 / 4) := fun n t ht => by
    obtain ⟨h1, h2⟩ := ht
    refine ⟨lt_of_lt_of_le (by positivity) h1, h2.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hdisj : Pairwise (Function.onFun Disjoint J) := by
    have key : ∀ i j : ℕ, i < j → Disjoint (J i) (J j) := fun i j hij =>
      Set.disjoint_left.2 fun t h1 h2 => by
        have : (1 : ℝ) / ((j : ℝ) + 4) ≤ 1 / ((i : ℝ) + 5) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
            linarith)
        linarith [h1.1, h2.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hpiece : ∀ n, ENNReal.ofReal (sheppTerm ℓ (n + 3) * c) ≤
      ∫⁻ t in J n, EReal.exp ((∑' k, ENNReal.ofReal (ℓ k - t) : ℝ≥0∞) : EReal) := by
    intro n
    set S := ∑ k ∈ Finset.range (n + 4), ℓ k
    have hlow : ∀ t ∈ J n, ENNReal.ofReal (Real.exp (S - 1)) ≤
        EReal.exp ((∑' k, ENNReal.ofReal (ℓ k - t) : ℝ≥0∞) : EReal) := by
      intro t ht
      have h := eexp_tsum ℓ t
      simp only [eexp] at h
      rw [h]
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (le_iSup (fun M => ENNReal.ofReal (Real.exp (E ℓ M t))) (n + 4))
      have hE : S - (n + 4 : ℕ) * t ≤ E ℓ (n + 4) t := by
        have : S - (n + 4 : ℕ) * t = ∑ k ∈ Finset.range (n + 4), (ℓ k - t) := by
          rw [Finset.sum_sub_distrib]; simp [S]
        rw [this, E]
        exact Finset.sum_le_sum fun k _ => le_max_left _ _
      have ht' : ((n + 4 : ℕ) : ℝ) * t ≤ 1 := by
        have := ht.2
        push_cast
        rw [lt_div_iff₀ (by positivity)] at this
        linarith
      linarith
    calc ENNReal.ofReal (sheppTerm ℓ (n + 3) * c)
        ≤ ENNReal.ofReal (Real.exp (S - 1)) * volume (J n) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [sheppTerm, c, S, Real.exp_sub]
          have hn : (0 : ℝ) ≤ n := n.cast_nonneg
          rw [show n + 3 + 1 = n + 4 from rfl, Real.exp_neg]
          have hX := Real.exp_pos (∑ k ∈ Finset.range (n + 4), ℓ k)
          have he := Real.exp_pos 1
          generalize Real.exp (∑ k ∈ Finset.range (n + 4), ℓ k) = X at *
          generalize Real.exp 1 = e at *
          push_cast
          have key : X / e * (1 / (n + 4) - 1 / (n + 5)) - X / ((n : ℝ) + 3 + 1) ^ 2 * (e⁻¹ / 2) =
              X / e * ((n + 3) / (2 * (n + 4) ^ 2 * (n + 5))) := by
            field_simp; ring
          have : 0 ≤ X / e * ((n + 3) / (2 * (n + 4) ^ 2 * (n + 5))) := by positivity
          linarith
      _ = ∫⁻ t in J n, ENNReal.ofReal (Real.exp (S - 1)) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono (measurable_eexp.comp (Measurable.tsum fun k =>
            ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id))) hlow
  have hsum : ∀ N, ∑ n ∈ Finset.range N, ENNReal.ofReal (sheppTerm ℓ (n + 3) * c) ≤ Energy ℓ := by
    intro N
    calc _ ≤ ∑ n ∈ Finset.range N,
          ∫⁻ t in J n, EReal.exp ((∑' k, ENNReal.ofReal (ℓ k - t) : ℝ≥0∞) : EReal) :=
          Finset.sum_le_sum fun n _ => hpiece n
      _ = ∫⁻ t in ⋃ n ∈ Finset.range N, J n,
          EReal.exp ((∑' k, ENNReal.ofReal (ℓ k - t) : ℝ≥0∞) : EReal) :=
          (lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun n _ => measurableSet_Ico) _).symm
      _ ≤ Energy ℓ := lintegral_mono_set (Set.iUnion₂_subset fun n _ => hJ n)
  have htop : ∑' n, ENNReal.ofReal (sheppTerm ℓ (n + 3) * c) = ⊤ := by
    by_contra hne
    apply h
    have hs := ENNReal.summable_toReal hne
    simp only [ENNReal.toReal_ofReal (mul_nonneg (sheppTerm_nonneg ℓ _) (by positivity : 0 ≤ c))] at hs
    exact (summable_nat_add_iff 3).1 ((hs.div_const c).congr fun n => by
      field_simp [show c ≠ 0 by positivity])
  exact top_le_iff.1 (htop ▸ ENNReal.tsum_le_of_sum_range_le hsum)

/-- `T n = ℓ 0 + ⋯ + ℓ (n-1) - n ℓ n`: the exponent `∑ (ℓ k - t)⁺` at `t = ℓ n`. -/
noncomputable def Tt (ℓ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ℓ k - n * ℓ n

lemma Tt_mono {ℓ : ℕ → ℝ} (hanti : Antitone ℓ) : Monotone (Tt ℓ) :=
  monotone_nat_of_le_succ fun n => by
    have := hanti n.le_succ
    simp only [Tt, Finset.sum_range_succ]
    push_cast
    nlinarith [n.cast_nonneg (α := ℝ)]

lemma Tt_le {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (n : ℕ) : Tt ℓ n ≤ ∑ k ∈ Finset.range n, ℓ k := by
  simp only [Tt]; nlinarith [n.cast_nonneg (α := ℝ), h0 n]

lemma sum_mono_range {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.range m, ℓ k ≤ ∑ k ∈ Finset.range n, ℓ k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun k _ _ => h0 k

/-- `∫_{[a,b)} exp (c - m t) dt = (exp (c - m a) - exp (c - m b)) / m`. -/
lemma lintegral_exp_Ico {a b c m : ℝ} (hm : 0 < m) (hab : a ≤ b) :
    ∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (c - m * t)) =
      ENNReal.ofReal ((Real.exp (c - m * a) - Real.exp (c - m * b)) / m) := by
  have hcont : Continuous fun t => Real.exp (c - m * t) := by fun_prop
  have hint : ∫ t in a..b, Real.exp (c - m * t) =
      (Real.exp (c - m * a) - Real.exp (c - m * b)) / m := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (c - m * t) / m)
      (fun t _ => ?_) (hcont.intervalIntegrable _ _)]
    · ring
    · have h1 : HasDerivAt (fun t => c - m * t) (-m) t := by
        simpa using ((hasDerivAt_id t).const_mul m).const_sub c
      convert h1.exp.neg.div_const m using 1
      field_simp
  rw [← hint, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
  · exact (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
  · exact Eventually.of_forall fun t => (Real.exp_pos _).le

/-- Piece `n` of the integrand: on `[ℓ (n+1), ℓ n)` exactly the arcs `0, …, n` are longer than `t`. -/
noncomputable def piece (ℓ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (Ico (ℓ (n + 1)) (ℓ n)).indicator
    (fun t => ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (n + 1), ℓ k - ((n : ℝ) + 1) * t))) t

lemma lintegral_piece {ℓ : ℕ → ℝ} (hanti : Antitone ℓ) (n : ℕ) :
    ∫⁻ t, piece ℓ n t =
      ENNReal.ofReal ((Real.exp (Tt ℓ (n + 1)) - Real.exp (Tt ℓ n)) / ((n : ℝ) + 1)) := by
  unfold piece
  rw [lintegral_indicator measurableSet_Ico,
    lintegral_exp_Ico (by positivity) (hanti n.le_succ)]
  congr 4
  · simp only [Tt]; push_cast; ring
  · simp only [Tt, Finset.sum_range_succ]; ring

lemma exists_le_of_summable {ℓ : ℕ → ℝ} (h : Summable (sheppTerm ℓ)) {t : ℝ} (ht : 0 < t) :
    ∃ m, ℓ m ≤ t := by
  by_contra hc
  push Not at hc
  have hlow : ∀ n, t ^ 3 / 6 ≤ sheppTerm ℓ n := by
    intro n
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have hS : ((n : ℝ) + 1) * t ≤ ∑ k ∈ Finset.range (n + 1), ℓ k := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (n + 1)) => (hc k).le
      simpa [mul_comm] using this
    have hexp := (Real.pow_div_factorial_le_exp _ (by positivity) 3).trans
      (Real.exp_le_exp.2 hS)
    rw [sheppTerm, le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial] at hexp
    nlinarith [pow_pos ht 3, mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ t ^ 3 * (n + 1) ^ 2)]
  have := (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < t ^ 3 / 6))).exists
  obtain ⟨n, hn⟩ := this
  linarith [hlow n]

lemma eexp_le_pieces {ℓ : ℕ → ℝ} (hanti : Antitone ℓ) {t : ℝ} (hex : ∃ m, ℓ m ≤ t) :
    EReal.exp ((∑' k, ENNReal.ofReal (ℓ k - t) : ℝ≥0∞) : EReal) ≤ 1 + ∑' n, piece ℓ n t := by
  classical
  set m := Nat.find hex
  have hm : ℓ m ≤ t := Nat.find_spec hex
  have hlt : ∀ k < m, t < ℓ k := fun k hk => lt_of_not_ge (Nat.find_min hex hk)
  have hsum : ∑' k, ENNReal.ofReal (ℓ k - t) = ENNReal.ofReal (E ℓ m t) := by
    rw [tsum_eq_sum (s := Finset.range m) fun k hk => ENNReal.ofReal_eq_zero.2 ?_, ofReal_E]
    simp only [Finset.mem_range, not_lt] at hk
    linarith [hanti hk]
  have hE : E ℓ m t = ∑ k ∈ Finset.range m, ℓ k - m * t := by
    have : ∑ k ∈ Finset.range m, ℓ k - m * t = ∑ k ∈ Finset.range m, (ℓ k - t) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this, E]
    exact Finset.sum_congr rfl fun k hk => max_eq_left (by linarith [hlt k (Finset.mem_range.1 hk)])
  have h := eexp_ofReal (E_nonneg ℓ m t)
  simp only [eexp] at h
  rw [hsum, h]
  rcases hm0 : m with _ | n
  · rw [hm0] at hE; simp [hE]
  · rw [hm0] at hE hm hlt
    refine le_trans ?_ (le_add_left (ENNReal.le_tsum n))
    rw [piece, indicator_of_mem (show t ∈ Ico (ℓ (n + 1)) (ℓ n) from ⟨hm, hlt n n.lt_succ_self⟩), hE]
    push_cast; rfl

/-- Abel summation of the pieces, with the boundary term kept. -/
lemma pieces_sum_le {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (Real.exp (Tt ℓ (n + 1)) - Real.exp (Tt ℓ n)) / ((n : ℝ) + 1) ≤
      Real.exp (Tt ℓ (N + 1)) / ((N : ℝ) + 1) + 2 * ∑ n ∈ Finset.range (N + 1), sheppTerm ℓ n := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, div_one]
    linarith [Real.exp_pos (Tt ℓ 0), sheppTerm_nonneg ℓ 0]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (sheppTerm ℓ)]
    have hx : Real.exp (Tt ℓ (N + 1)) ≤ Real.exp (∑ k ∈ Finset.range (N + 2), ℓ k) :=
      Real.exp_le_exp.2 ((Tt_le h0 _).trans (sum_mono_range h0 (by omega)))
    have key : Real.exp (Tt ℓ (N + 1)) / ((N : ℝ) + 1) - Real.exp (Tt ℓ (N + 1)) / ((N : ℝ) + 1 + 1) ≤
        2 * sheppTerm ℓ (N + 1) := by
      rw [sheppTerm]
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      have hpos := Real.exp_pos (Tt ℓ (N + 1))
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
      push_cast
      rw [show N + 1 + 1 = N + 2 from rfl, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (N + 1) * (N + 2) * (N + 1)),
        mul_nonneg hN (mul_nonneg hN hpos.le), mul_nonneg hN hpos.le]
    push_cast at ih ⊢
    have := sub_div (Real.exp (Tt ℓ (N + 1 + 1))) (Real.exp (Tt ℓ (N + 1))) ((N : ℝ) + 1 + 1)
    linarith

/-- The boundary term `exp (T (N+1)) / (N+1)` is at most four times a block of the series. -/
lemma boundary_le {ℓ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (h : Summable (sheppTerm ℓ)) (N : ℕ) :
    Real.exp (Tt ℓ (N + 1)) / ((N : ℝ) + 1) ≤ 4 * ∑' n, sheppTerm ℓ n := by
  set x := Real.exp (Tt ℓ (N + 1))
  have hblock := Finset.card_nsmul_le_sum (Finset.Ico N (2 * N + 1)) (sheppTerm ℓ)
    (x / (2 * (N : ℝ) + 2) ^ 2) fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
      rw [sheppTerm]
      have hj2 : (j : ℝ) + 1 ≤ 2 * N + 2 := by
        have : (j : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : j ≤ 2 * N)
        linarith
      exact div_le_div₀ (by positivity)
        (Real.exp_le_exp.2 ((Tt_le h0 _).trans (sum_mono_range h0 (by omega))))
        (by positivity) (by gcongr)
  rw [Nat.card_Ico, nsmul_eq_mul, show 2 * N + 1 - N = N + 1 by omega] at hblock
  have htsum := h.sum_le_tsum (Finset.Ico N (2 * N + 1)) fun i _ => sheppTerm_nonneg ℓ i
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have : x / ((N : ℝ) + 1) = 4 * (((N + 1 : ℕ) : ℝ) * (x / (2 * (N : ℝ) + 2) ^ 2)) := by
    push_cast; field_simp; ring
  rw [this]
  linarith

/-- Convergent Shepp series for nonincreasing lengths forces finite energy. -/
lemma energy_ne_top_of_summable {ℓ : ℕ → ℝ} (hanti : Antitone ℓ) (h0 : ∀ k, 0 ≤ ℓ k)
    (h : Summable (sheppTerm ℓ)) : Energy ℓ ≠ ⊤ := by
  set p : ℕ → ℝ := fun n => (Real.exp (Tt ℓ (n + 1)) - Real.exp (Tt ℓ n)) / ((n : ℝ) + 1)
  have hp : ∀ n, 0 ≤ p n := fun n =>
    div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (Tt_mono hanti n.le_succ))) (by positivity)
  have hsig : 0 ≤ ∑' n, sheppTerm ℓ n := tsum_nonneg (sheppTerm_nonneg ℓ)
  have hbound : ∀ N, ∑ n ∈ Finset.range N, p n ≤ 6 * ∑' n, sheppTerm ℓ n := by
    rintro (_ | N)
    · simpa using by positivity
    · have := h.sum_le_tsum (Finset.range (N + 1)) fun i _ => sheppTerm_nonneg ℓ i
      linarith [pieces_sum_le h0 N, boundary_le h0 h N]
  have hmeas : ∀ n, Measurable (piece ℓ n) := fun n =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ico
  have hle : Energy ℓ ≤ volume (Ioo (0 : ℝ) (1 / 4)) + ∑' n, ENNReal.ofReal (p n) := by
    calc Energy ℓ ≤ ∫⁻ t in Ioo (0 : ℝ) (1 / 4), 1 + ∑' n, piece ℓ n t :=
          setLIntegral_mono (measurable_const.add (Measurable.tsum hmeas))
            fun t ht => eexp_le_pieces hanti (exists_le_of_summable h ht.1)
      _ = volume (Ioo (0 : ℝ) (1 / 4)) + ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ∑' n, piece ℓ n t := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ ≤ volume (Ioo (0 : ℝ) (1 / 4)) + ∫⁻ t, ∑' n, piece ℓ n t := by
          exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
      _ = _ := by
          rw [lintegral_tsum fun n => (hmeas n).aemeasurable]
          simp only [lintegral_piece hanti, p]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ?_⟩) hle
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 6 * ∑' n, sheppTerm ℓ n))
    (ENNReal.tsum_le_of_sum_range_le fun N => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hp n]
  exact ENNReal.ofReal_le_ofReal (hbound N)

/-- The energy only sees the positive lengths, in any order. -/
lemma energy_reindex {a b : ℕ → ℝ} (e : ℕ ≃ {n : ℕ // 0 < a n}) (hbe : ∀ k, b k = a (e k)) :
    Energy a = Energy b := by
  unfold Energy
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have : ∑' n, ENNReal.ofReal (a n - t) = ∑' k, ENNReal.ofReal (b k - t) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n | 0 < a n})]
    · simp only [hbe]
      exact (e.tsum_eq (fun x : {n // 0 < a n} => ENNReal.ofReal (a x - t))).symm
    · intro n hn
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_lt] at hc
      exact hn (ENNReal.ofReal_eq_zero.2 (by linarith [ht.1]))
  rw [this]

theorem shepp_of_energy {a b : ℕ → ℝ} (ha₁ : ∀ n, a n < 1) (hb : Antitone b)
    (e : ℕ ≃ {n : ℕ // 0 < a n}) (hbe : ∀ k : ℕ, b k = a (e k)) :
    PP (Cov a) = 1 ↔ ¬ Summable (sheppTerm b) := by
  have hb0 : ∀ k, 0 ≤ b k := fun k => (hbe k).symm ▸ (e k).2.le
  rw [energy_theorem ha₁, energy_reindex e hbe]
  exact ⟨fun h hs => energy_ne_top_of_summable hb hb0 hs h, fun h => energy_top_of_not_summable h⟩

end Shepp526
