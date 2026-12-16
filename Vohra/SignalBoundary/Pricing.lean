module

public import Vohra.SignalBoundary.Auction

@[expose] public section

/-! Section 4.5, pages 76–77. When both coefficient pairs align, each
bidder faces a price depending only on the rival, and is indifferent at
efficiency ties. Without interior cuts, compare actual switches at ties. -/

namespace Vohra.SignalBoundary
open IC.Interdependent Function Set
noncomputable section

variable {D S : Type} [Fintype D] {a : Weights D} {x : S → D → ℝ} {w : (Bool → S) → Bool}

def charge (w : (Bool → S) → Bool) (price : Bool → S → ℝ) (i : Bool) (r : Bool → S) : ℝ :=
  if w r = i then price i (r (!i)) else 0

/-- Charging only the winner a price based on the rival is ex-post truthful if every
winner values the object at least at that price and every loser at most at it. -/
theorem posted_price {v : Marginal Bool S} {price : Bool → S → ℝ}
    (h : ∀ i r, (w r = i → price i (r (!i)) ≤ v i r) ∧ (w r ≠ i → v i r ≤ price i (r (!i)))) :
    EPIC (utility v) (award w) (charge w price) := by
  intro i r t s
  have cmp := h i (update r i t)
  by_cases win : w (update r i t) = i <;> by_cases report : w (update r i s) = i <;>
    simp [conditional, utility, charge, award, win, report] at cmp ⊢ <;> exact cmp

def criticalPrice (a : Weights D) (x : S → D → ℝ) (c : Bool → ℝ) (i : Bool) (y : S) : ℝ :=
  a i (!i) ⬝ᵥ x y + c i * score a x (!i) y

/-- If each own-value vector is a nonnegative multiple of its advantage vector,
charging the winner the value at the cutoff works for every efficient tie rule. -/
theorem aligned_prices (hw : Highest (value a x) w) {c : Bool → ℝ}
    (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, a i i = c i • advantage a i) :
    EPIC (utility (value a x)) (award w) (charge w (criticalPrice a x c)) := by
  apply posted_price
  intro i r
  have cmp := efficient_scores hw i r (r i)
  rw [update_eq_self] at cmp
  unfold criticalPrice value
  rw [ha i, smul_dotProduct, smul_eq_mul, add_comm (a i (!i) ⬝ᵥ x (r (!i)))]
  exact ⟨fun win => add_le_add_left (mul_le_mul_of_nonneg_left (cmp.1 win) (hc i)) _,
    fun lose => add_le_add_left (mul_le_mul_of_nonneg_left (cmp.2 lose) (hc i)) _⟩

/-- A switch involving a tied report must give the object to a report with
weakly higher own value, holding the rival fixed. -/
def TieOrdered (a : Weights D) (x : S → D → ℝ) (w : (Bool → S) → Bool) : Prop :=
  ∀ i r s t, w (update r i s) = i → w (update r i t) ≠ i →
    (score a x i s = score a x (!i) (r (!i)) ∨ score a x i t = score a x (!i) (r (!i))) →
      a i i ⬝ᵥ x t ≤ a i i ⬝ᵥ x s

variable [Nonempty S]

/-- With an interior cut for each bidder, every efficient selection admits ex-post
truthful charges exactly when both own-value vectors align with their advantage vectors. -/
theorem epic_iff_aligned (hw : Highest (value a x) w) (cuts : ∀ i, Boundary a x i) :
    (∃ p, EPIC (utility (value a x)) (award w) p) ↔
      ∀ i, Aligned (a i i) (advantage a i) := by
  refine ⟨fun ep i => necessary hw ep (cuts i), ?_⟩
  intro h
  unfold Aligned at h
  choose c hc ha using h
  exact ⟨_, aligned_prices hw hc ha⟩

/-- On any nonempty signal set an efficient rule is ex-post implementable if both
strict sides can coexist only for aligned bidders and switches involving ties respect own value. -/
theorem sufficient (hw : Highest (value a x) w)
    (active : ∀ i, Crosses a x i → Aligned (a i i) (advantage a i))
    (ties : TieOrdered a x w) : ∃ p, EPIC (utility (value a x)) (award w) p := by
  apply epic_iff_switches.mpr
  intro i r s t win lose
  rcases ((efficient_scores hw i r s).1 win).eq_or_lt with e | hi
  · exact ties i r s t win lose (.inl e.symm)
  rcases ((efficient_scores hw i r t).2 lose).eq_or_lt with e | lo
  · exact ties i r s t win lose (.inr e)
  exact all_pairs_iff.mpr (active i ⟨r (!i), s, t, lo, hi⟩) _ _ (lo.trans hi).le

/-- For convex signals with nonempty interior, efficient ex-post implementation is
equivalent to alignment for each bidder who can switch strictly and correct ordering
of all switches involving a tie. -/
theorem convex_epic_iff (hw : Highest (value a x) w)
    (conv : Convex ℝ (range x)) (rich : (interior (range x)).Nonempty) :
    (∃ p, EPIC (utility (value a x)) (award w) p) ↔
    (∀ i, Crosses a x i → Aligned (a i i) (advantage a i)) ∧ TieOrdered a x w := by
  exact ⟨fun ep => ⟨fun _ h => necessary hw ep ((boundary_iff_crosses conv rich).mpr h),
    fun i r s t win lose _ => epic_iff_switches.mp ep i r s t win lose⟩,
    fun ⟨h, ties⟩ => sufficient hw h ties⟩

end
end Vohra.SignalBoundary
