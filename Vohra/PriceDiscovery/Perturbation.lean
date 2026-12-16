module

public import Vohra.PriceDiscovery.Page107
public import Vohra.PriceDiscovery.Page108
public import Vohra.PriceDiscovery.Repair

@[expose] public section

/-! The demand argument on pages 107–108 for the original menus.
At a nonnegative empty-bundle price and sufficiently low price of a,
the empty bundle loses strictly. The other comparisons cancel ε. -/

namespace Vohra.PriceDiscovery
open Three Efficiency.TwoGoods
noncomputable section

private theorem nonempty_test {u p : Bundle → ℝ} {x : Bundle}
    (h : u noneB - p noneB < u left - p left) :
    Demand u p x ↔ x ≠ noneB ∧ ∀ y, y ≠ noneB → u y - p y ≤ u x - p x := by
  constructor
  · intro hx
    refine ⟨?_,fun y _ => hx y⟩
    rintro rfl
    exact h.not_ge (hx left)
  · rintro ⟨_,hx⟩ y
    by_cases hy : y = noneB
    · subst y
      exact h.le.trans (hx left (by decide))
    exact hx y hy

variable {ε ε' : ℝ} {P : Auction Bidder} {D : Set (Profile Bidder)}

/-- In both printed tables, shifting bidder three's nonempty values through the stated formula
preserves every demand tie when a beats receiving nothing at both valuations. -/
theorem same_perturbation (u v : Bundle → ℝ) {a z : ℝ} (h : a < z + ε) (h' : a < z + ε')
    (p : Profile Bidder) (hn : 0 ≤ p 2 noneB) (hp : p 2 left ≤ a) (i : Bidder) (x : Bundle) :
    Demand (![u,v,menu (z + ε) (1 + ε) (z + ε)] i) (p i) x ↔
      Demand (![u,v,menu (z + ε') (1 + ε') (z + ε')] i) (p i) x := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  let f (e : ℝ) := menu (z + e) (1 + e) (z + e)
  have wins (e : ℝ) (he : a < z + e) :
      f e noneB - p 2 noneB < f e left - p 2 left := by
    norm_num [f,menu]
    linarith
  have move (y : Bundle) (hy : y ≠ noneB) : f ε' y = f ε y + (ε' - ε) := by
    rcases y with ⟨_|_,_|_⟩ <;> simp [f,menu] at hy ⊢
  change Demand (f ε) (p 2) x ↔ Demand (f ε') (p 2) x
  rw [nonempty_test (wins ε h),nonempty_test (wins ε' h')]
  constructor
  · rintro ⟨hx,hh⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [move x hx,move y hy]
    linarith [hh y hy]
  · rintro ⟨hx,hh⟩
    refine ⟨hx,fun y hy => ?_⟩
    have hh' := hh y hy
    rw [move x hx,move y hy] at hh'
    linarith

namespace Page107

/-- For three buyers with payoff equal to value minus price, zero value for nothing and values
for (a, b, both) of (2, 3, 8), (1, 5, 6) and (4+ε, 1+ε, 4+ε) at any two distinct ε in [−1/2,
1/2], nondecreasing personalized prices cannot implement VCG on both profiles if matching full
demands along one path force identical paths and buyer 3’s opening quote for nothing is
nonnegative on the first profile. -/
theorem incompatible (h : ε ∈ Set.Icc (-(1 / 2)) (1 / 2))
    (h' : ε' ∈ Set.Icc (-(1 / 2)) (1 / 2)) (hne : ε ≠ ε')
    (hP : PathOn D P) (hv : bids ε ∈ D) (hv' : bids ε' ∈ D)
    (ht : 0 ≤ P (bids ε) start 2 noneB) :
    ¬ (Implements P (bids ε) ∧ Implements P (bids ε')) := by
  refine conflict w (a := 3) (b := 4 - ε) (b' := 4 - ε') (by intro he; exact hne (by linarith))
    ?_ ?_ ?_ hP hv hv' ht
  · intro r hr
    rw [(unique h r).mp hr]
    exact ⟨rfl,(payments h).2⟩
  · intro r hr
    rw [(unique h' r).mp hr]
    exact ⟨rfl,(payments h').2.1⟩
  exact same_perturbation (menu 2 3 8) (menu 1 5 6) (a := 3) (z := 4)
    (ε := ε) (ε' := ε') (by linarith [h.1]) (by linarith [h'.1])

end Page107

namespace Page108

variable {x y : ℝ}

/-- For three buyers with payoff equal to value minus price, zero value for nothing and values
for (a, b, both) of (1, x, 1+x+y), (1, x+y, x+y) and (1+y+ε, 1+ε, 1+y+ε) with x ≥ 0, y > 0, x+y
≥ 1 and ε first zero then negative with ε ≥ −1/2 and ε > −y, nondecreasing personalized prices
cannot implement VCG on both profiles if matching full demands along one path force identical
paths and buyer 3’s opening quote for nothing is nonnegative on the first profile. -/
theorem incompatible (h : Parameters x y ε) (he : ε < 0) (hgap : 0 < y + ε)
    (hP : PathOn D P) (hv : bids x y 0 ∈ D) (hv' : bids x y ε ∈ D)
    (ht : 0 ≤ P (bids x y 0) start 2 noneB) :
    ¬ (Implements P (bids x y 0) ∧ Implements P (bids x y ε)) := by
  have h0 : Parameters x y 0 := ⟨h.1,h.2.1,h.2.2.1,by norm_num,by norm_num⟩
  have hg : 0 < y + 0 := by linarith
  refine conflict w (a := 1) (b := x + max 0 (-0)) (b' := x + max 0 (-ε)) ?_
    ?_ ?_ ?_ hP hv hv' ht
  · rw [max_eq_right (neg_nonneg.mpr he.le)]
    norm_num
    linarith
  · intro r hr
    rw [(unique h0 hg r).mp hr]
    exact ⟨rfl,(payments h0 hg.le).2⟩
  · intro r hr
    rw [(unique h hgap r).mp hr]
    exact ⟨rfl,(payments h hgap.le).2.1⟩
  exact same_perturbation (menu 1 x (1 + x + y)) (menu 1 (x + y) (x + y))
    (a := 1) (z := 1 + y) (ε := 0) (ε' := ε) (by linarith) (by linarith)

/-- For every positive premium y and nonnegative x with x+y at least one, such a negative
perturbation exists in the book's interval. -/
theorem perturbation_exists (hx : 0 ≤ x) (hy : 0 < y) (hxy : 1 ≤ x + y) :
    ∃ ε : ℝ, Parameters x y ε ∧ ε < 0 ∧ 0 < y + ε := by
  have hm : 0 < min y 1 := lt_min hy zero_lt_one
  refine ⟨-(min y 1) / 2,⟨hx,hy,hxy,?_,?_⟩,?_,?_⟩ <;>
    linarith [min_le_left y 1,min_le_right y 1]

end Page108
end
end Vohra.PriceDiscovery
