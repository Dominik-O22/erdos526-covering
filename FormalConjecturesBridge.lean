module

public import Solution
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The compared theorems imply two Formal Conjectures statements of Erdős problem 526

`FormalConjecturesBridge.PR7076.erdos_526` is the statement of google-deepmind/formal-conjectures#7076 at commit cd455ae147eb, and
`FormalConjecturesBridge.PR6323.erdos_526` is the one of #6323 at commit 8b47dae57ae0. The definitions in the two namespaces are copied from
those branches (Apache-2.0, copyright The Formal Conjectures Authors).

This file is not one of the files compared with `Challenge.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace FormalConjecturesBridge

/-- Antitone, nonnegative and not summable forces every term to be positive. -/
theorem all_pos {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n) (hdiv : ¬ Summable a) (n : ℕ) : 0 < a n := by
  by_contra h
  refine hdiv (summable_of_ne_finset_zero (s := Finset.range n) fun m hm => ?_)
  exact le_antisymm ((ha (by simpa using hm)).trans (not_lt.1 h)) (h0 m)

/-- The series criterion for lengths that are already nonincreasing, in the form both statements use. -/
theorem core (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n < 1) (hdiv : ¬ Summable a) :
    Measure.infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} = 1 ↔
      ¬ Summable (fun n : ℕ => Real.exp (∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have := Shepp.cover_iff_not_summable (a := a) (b := a) h1 ha
    (Equiv.subtypeUnivEquiv (all_pos ha h0 hdiv)).symm fun _ => rfl
  simpa only [Nat.cast_add, Nat.cast_one] using this

namespace PR7076

noncomputable def sampleMeasure : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi fun _ : ℕ ↦ AddCircle.haarAddCircle

def arc (z : UnitAddCircle) (ℓ : ℝ) : Set UnitAddCircle :=
  Metric.ball z (ℓ / 2)

def onceCoverageEvent (a : ℕ → ℝ) : Set (ℕ → UnitAddCircle) :=
  {ω | ∀ x : UnitAddCircle, ∃ n, x ∈ arc (ω n) (a n)}

def SheppCondition (a : ℕ → ℝ) : Prop :=
  ¬ Summable (fun n : ℕ ↦ Real.exp (∑ k ∈ Finset.range (n + 1), a k) /
    ((n + 1 : ℕ) : ℝ) ^ 2)

theorem erdos_526 (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n)
    (h1 : ∀ n, a n < 1) (_hlim : Tendsto a atTop (𝓝 0)) (hdiv : ¬ Summable a) :
    sampleMeasure (onceCoverageEvent a) = 1 ↔ SheppCondition a :=
  core a ha h0 h1 hdiv

end PR7076

namespace PR6323

/-- Copy of `ProbabilityTheory.IsIIDWithLaw` from the branch. -/
structure IsIIDWithLaw {ι Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Y : ι → Ω → X) (μ : Measure Ω) (ν : Measure X) : Prop where
  measurable i : Measurable (Y i)
  iIndepFun : iIndepFun Y μ
  map_eq i : Measure.map (Y i) μ = ν

def arc (z : UnitAddCircle) (ℓ : ℝ) : Set UnitAddCircle := Metric.ball z (ℓ / 2)

def SheppCondition (a : ℕ → ℝ) : Prop :=
  ¬ Summable fun n : ℕ ↦ Real.exp (∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ) ^ 2

theorem erdos_526 (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n)
    (hlt : ∀ n, a n < 1)
    (_hlim : Tendsto a atTop (nhds 0)) (hdiv : ¬ Summable a) :
    (∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      (X : ℕ → Ω → UnitAddCircle), IsIIDWithLaw X volume AddCircle.haarAddCircle →
        ∀ᵐ ω, ∀ x : UnitAddCircle, ∃ n, x ∈ arc (X n ω) (a n)) ↔
      SheppCondition a := by
  have hopen := Shepp.isOpen_cover a
  refine Iff.trans ?_ (core a ha h0 hlt hdiv)
  constructor
  · intro h
    let P : Measure (ℕ → UnitAddCircle) := Measure.infinitePi fun _ => AddCircle.haarAddCircle
    let : MeasureSpace (ℕ → UnitAddCircle) := ⟨P⟩
    have : IsProbabilityMeasure (volume : Measure (ℕ → UnitAddCircle)) :=
      inferInstanceAs (IsProbabilityMeasure P)
    have hX : IsIIDWithLaw (fun n (ω : ℕ → UnitAddCircle) => ω n) volume AddCircle.haarAddCircle :=
      ⟨measurable_pi_apply,
        iIndepFun_infinitePi (P := fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
          (X := fun _ x => x) fun _ => measurable_id,
        fun i => Measure.infinitePi_map_eval _ i⟩
    have hae := h (ℕ → UnitAddCircle) _ hX
    exact (prob_compl_eq_zero_iff hopen.measurableSet).1 (ae_iff.1 hae)
  · intro h Ω _ _ X hX
    have hm : Measurable fun ω n => X n ω := Measurable.of_eval hX.measurable
    have hlaw : Measure.map (fun ω n => X n ω) volume =
        Measure.infinitePi fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hX.measurable).1 hX.iIndepFun]
      simp_rw [hX.map_eq]
    have hpre : volume ((fun ω n => X n ω) ⁻¹'
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)}) = 1 := by
      rw [← Measure.map_apply hm hopen.measurableSet, hlaw]; exact h
    exact ae_iff.2 ((prob_compl_eq_zero_iff (hm hopen.measurableSet)).2 hpre)

end PR6323

end FormalConjecturesBridge
