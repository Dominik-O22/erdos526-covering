module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

public section

/-!
# Covering the circle with random arcs (Dvoretzky's problem, Erdős problem 526)

The circle is `ℝ / ℤ`, of circumference 1. Arc number `n` is the open ball of radius `a n / 2` around a point `ω n`, so its length is
`a n` when `0 ≤ a n ≤ 1`. The centres `ω 0, ω 1, ...` are independent and uniform: their joint law is the product of the Haar
probability measures, `Measure.infinitePi (fun _ => AddCircle.haarAddCircle)`. The arcs *cover* the circle if every point lies in at
least one of them. The question, posed by Dvoretzky and listed as Erdős problem 526, is which lengths make the arcs cover the circle
with probability 1. L. A. Shepp answered it in 1972.

The two criteria assume `a n < 1`. A bound of this kind is necessary, since an arc longer than the circle covers it alone, whatever the
other lengths are. An arc of length exactly 1 misses a single point; that case is not treated.

* `Shepp.isOpen_cover`: the covering configurations form an open set, so "this set has measure 1" means "almost surely".
* `Shepp.cover_iff_integral_eq_top`: the criterion as an integral, for any lengths below 1. No ordering, limit or sign condition.
* `Shepp.exists_antitone_rearrangement`: under the hypotheses of the problem, the positive lengths can be listed in nonincreasing order.
* `Shepp.cover_iff_not_summable`: Shepp's series criterion, for the lengths listed in that order.
-/

open MeasureTheory Filter

namespace Shepp

/-- The set of centre sequences for which the arcs of lengths `a n` cover every point of the circle is open. -/
theorem isOpen_cover (a : ℕ → ℝ) :
    IsOpen {ω : ℕ → UnitAddCircle | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} := by
  sorry

/-- **Integral form of Shepp's theorem.** For lengths `a n < 1`, random arcs of lengths `a n` with independent uniform centres cover the
circle almost surely if and only if `∫ t in (0, 1/4), exp (∑ n, max (a n - t) 0) = ∞`. The sum and the integral take values in
`[0, ∞]`. The upper limit `1/4` is a convenient fixed number. -/
theorem cover_iff_integral_eq_top {a : ℕ → ℝ} (ha : ∀ n, a n < 1) :
    Measure.infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} = 1 ↔
      ∫⁻ t in Set.Ioo (0 : ℝ) (1 / 4), EReal.exp ((∑' n, ENNReal.ofReal (a n - t) : ENNReal) : EReal) = ⊤ := by
  sorry

/-- Under the hypotheses of Erdős problem 526 (`a n ≥ 0`, `a n → 0`, `∑ a n = ∞`) there is a nonincreasing sequence `b` that lists the
positive terms of `a`, each exactly once: `e` is a bijection from `ℕ` onto the indices with `0 < a n`, and `b k = a (e k)`. -/
theorem exists_antitone_rearrangement {a : ℕ → ℝ} (ha₀ : ∀ n, 0 ≤ a n) (halim : Tendsto a atTop (nhds 0)) (hdiv : ¬ Summable a) :
    ∃ b : ℕ → ℝ, Antitone b ∧ ∃ e : ℕ ≃ {n : ℕ // 0 < a n}, ∀ k : ℕ, b k = a (e k) := by
  sorry

/-- **Shepp's theorem** (Erdős problem 526). Let `a n < 1`, and let `b` list the positive terms of `a` in nonincreasing order. Random
arcs of lengths `a n` with independent uniform centres cover the circle almost surely if and only if the series
`∑ n, exp (b 0 + ⋯ + b n) / (n + 1)²` diverges. The problem's further hypotheses `a n ≥ 0`, `a n → 0` and `∑ a n = ∞` are not needed
once such a `b` is given; `Shepp.exists_antitone_rearrangement` shows that under them it exists. Such a `b` exists only if infinitely
many lengths are positive. With finitely many, the integral in `Shepp.cover_iff_integral_eq_top` is finite, so the arcs do not cover
almost surely. -/
theorem cover_iff_not_summable {a b : ℕ → ℝ} (ha : ∀ n, a n < 1) (hb : Antitone b) (e : ℕ ≃ {n : ℕ // 0 < a n})
    (hbe : ∀ k : ℕ, b k = a (e k)) :
    Measure.infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} = 1 ↔
      ¬ Summable (fun n : ℕ => Real.exp (∑ k ∈ Finset.range (n + 1), b k) / ((n : ℝ) + 1) ^ 2) := by
  sorry

end Shepp
