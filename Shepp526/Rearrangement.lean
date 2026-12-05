module

public import Mathlib

@[expose] public section

open Filter

namespace Shepp526

/-- The decreasing rearrangement exists. Order the positive indices by `a` decreasing, ties by
index; each index has finitely many predecessors (`a → 0`), so the rank `ρ` is a strictly
monotone injection into `ℕ`. Its range is infinite (`a` is not summable, so it has infinitely
many positive terms), so `Nat.Subtype.orderIsoOfNat` enumerates it in increasing order. -/
theorem exists_antitone_rearrangement {a : ℕ → ℝ} (ha₀ : ∀ n, 0 ≤ a n)
    (halim : Tendsto a atTop (nhds 0)) (hdiv : ¬ Summable a) :
    ∃ b : ℕ → ℝ, Antitone b ∧ ∃ e : ℕ ≃ {n : ℕ // 0 < a n}, ∀ k : ℕ, b k = a (e k) := by
  classical
  let r : ℕ → ℕ → Prop := fun i j => a j < a i ∨ (a i = a j ∧ i < j)
  have hfin : ∀ j : {n : ℕ // 0 < a n}, {i : ℕ | r i j}.Finite := by
    intro j
    have hev : ∀ᶠ i in atTop, a i < a j := (tendsto_order.1 halim).2 _ j.2
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine (Set.finite_lt_nat N).subset fun i hi => ?_
    by_contra h
    have := hN i (not_lt.1 h)
    rcases hi with hi | ⟨hi, -⟩ <;> linarith
  let ρ : {n : ℕ // 0 < a n} → ℕ := fun j => (hfin j).toFinset.card
  have htrans : ∀ i j k, r i j → r j k → r i k := by
    intro i j k hij hjk
    rcases hij with h | ⟨h, h'⟩ <;> rcases hjk with g | ⟨g, g'⟩
    · exact Or.inl (g.trans h)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, h'.trans g'⟩
  have hirr : ∀ i, ¬ r i i := fun i h => by rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  have hρ : ∀ i j : {n : ℕ // 0 < a n}, r i j → ρ i < ρ j := by
    intro i j hij
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro k hk
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk ⊢
      exact htrans _ _ _ hk hij
    · simpa using hij
    · simpa using hirr i
  have htri : ∀ i j : {n : ℕ // 0 < a n}, i ≠ j → r i j ∨ r j i := by
    intro i j hij
    have hij' : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
    rcases lt_trichotomy (a i) (a j) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_gt_of_ne hij' with g | g
      · exact Or.inl (Or.inr ⟨h, g⟩)
      · exact Or.inr (Or.inr ⟨h.symm, g⟩)
    · exact Or.inl (Or.inl h)
  have hinj : Function.Injective ρ := by
    intro i j h
    by_contra hij
    rcases htri i j hij with g | g
    · exact (hρ _ _ g).ne h
    · exact (hρ _ _ g).ne h.symm
  have hinf : Infinite {n : ℕ // 0 < a n} := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    apply hdiv
    refine summable_of_hasFiniteSupport ((Set.finite_coe_iff.1 h).subset fun n hn => ?_)
    exact lt_of_le_of_ne (ha₀ n) (Ne.symm hn)
  have : Infinite (Set.range ρ) := (Set.infinite_range_of_injective hinj).to_subtype
  let iso := Nat.Subtype.orderIsoOfNat (Set.range ρ)
  let eR := Equiv.ofInjective ρ hinj
  let e : ℕ ≃ {n : ℕ // 0 < a n} := iso.toEquiv.trans eR.symm
  have hρe : ∀ k, ρ (e k) = (iso k : ℕ) := fun k => by
    simp only [e, Equiv.trans_apply]
    exact congrArg Subtype.val (eR.apply_symm_apply (iso.toEquiv k))
  refine ⟨fun k => a (e k), fun k k' hkk' => ?_, e, fun k => rfl⟩
  rcases hkk'.lt_or_eq with h | h
  · have hlt : ρ (e k) < ρ (e k') := by
      rw [hρe, hρe]; exact iso.strictMono h
    by_contra hc
    exact absurd (hρ _ _ (Or.inl (not_le.1 hc))) (by omega)
  · rw [h]

end Shepp526
