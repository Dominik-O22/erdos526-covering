module

public import Shepp526.Series
public import Shepp526.Rearrangement

public section

/-!
# Proofs of the statements in `Challenge.lean`
-/

open MeasureTheory Filter

namespace Shepp

theorem isOpen_cover (a : ℕ → ℝ) :
    IsOpen {ω : ℕ → UnitAddCircle | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} := by
  have hC : IsClosed {p : UnitAddCircle × (ℕ → UnitAddCircle) | ∀ n : ℕ, a n / 2 ≤ dist p.1 (p.2 n)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop)
  rw [← isClosed_compl_iff]
  convert isClosedMap_snd_of_compactSpace _ hC
  ext ω
  simp [Metric.mem_ball]

theorem cover_iff_integral_eq_top {a : ℕ → ℝ} (ha : ∀ n, a n < 1) :
    Measure.infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} = 1 ↔
      ∫⁻ t in Set.Ioo (0 : ℝ) (1 / 4), EReal.exp ((∑' n, ENNReal.ofReal (a n - t) : ENNReal) : EReal) = ⊤ := by
  exact Shepp526.energy_theorem ha

theorem exists_antitone_rearrangement {a : ℕ → ℝ} (ha₀ : ∀ n, 0 ≤ a n) (halim : Tendsto a atTop (nhds 0)) (hdiv : ¬ Summable a) :
    ∃ b : ℕ → ℝ, Antitone b ∧ ∃ e : ℕ ≃ {n : ℕ // 0 < a n}, ∀ k : ℕ, b k = a (e k) := by
  exact Shepp526.exists_antitone_rearrangement ha₀ halim hdiv

theorem cover_iff_not_summable {a b : ℕ → ℝ} (ha : ∀ n, a n < 1) (hb : Antitone b) (e : ℕ ≃ {n : ℕ // 0 < a n})
    (hbe : ∀ k : ℕ, b k = a (e k)) :
    Measure.infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        {ω | ∀ x : UnitAddCircle, ∃ n : ℕ, x ∈ Metric.ball (ω n) (a n / 2)} = 1 ↔
      ¬ Summable (fun n : ℕ => Real.exp (∑ k ∈ Finset.range (n + 1), b k) / ((n : ℝ) + 1) ^ 2) := by
  exact Shepp526.shepp_of_energy ha hb e hbe

end Shepp
