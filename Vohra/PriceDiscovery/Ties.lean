module

public import Vohra.PriceDiscovery.Definition
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

/-! Section 5.6. Give all bundles the same net payoff by subtracting
the buyer's VCG utility from their valuation, plus a common clock offset.
Equation 5.6 tests a rival profile at these very prices. -/

namespace Vohra.PriceDiscovery
open Efficiency.TwoGoods Efficiency.Packages Finset
noncomputable section

variable {I : Type}

def shift (v : Profile I) (d : I → ℝ) : Profile I := fun i x => v i x + d i

variable [DecidableEq I] [Fintype I]

def ties (c : Time → ℝ) : Auction I :=
  fun v t i x => v i x - marginal bundle v i + c t

/-- Adding a bidder-specific constant to each bundle value changes coalition welfare by the sum
of those constants over the coalition. -/
theorem shift_value (v : Profile I) (d : I → ℝ) (S : Finset I) :
    value bundle (shift v d) S = value bundle v S + ∑ i ∈ S, d i := by
  obtain ⟨r,hr⟩ := attains bundle (shift v d) S
  obtain ⟨s,hs⟩ := attains bundle v S
  have hl := assignment_le bundle (shift v d) S s
  have hu := assignment_le bundle v S r
  simp only [shift, sum_add_distrib] at hr hl
  linarith

/-- The change in each buyer’s marginal contribution under these shifts is exactly that buyer’s
own constant. -/
theorem shift_marginal (v : Profile I) (d : I → ℝ) (i : I) :
    marginal bundle (shift v d) i = marginal bundle v i + d i := by
  rw [marginal, marginal, shift_value, shift_value]
  linarith [sum_erase_add univ d (mem_univ i)]

variable {v v' : Profile I} {c : Time → ℝ}

/-- At each time and for each two-good bidder all four bundles are demanded, because the posted
prices differ from the buyer's values by a common amount. -/
theorem all_demanded (c : Time → ℝ) (v : Profile I) (t : Time) (i : I) (x : Bundle) :
    Demand (v i) (ties c v t i) x := by
  intro y
  unfold ties
  linarith

/-- At these personalized prices, two profiles give identical demand correspondences along the
first path precisely when each bidder's values differ by a constant across bundles. -/
theorem same_iff_shift :
    sameReports (ties c) v v' ↔ ∃ d, v' = shift v d := by
  constructor
  · intro h
    let d (i : I) := v' i noneB - v i noneB
    refine ⟨d, ?_⟩
    funext i x
    have hh (y : Bundle) := (h finish i y).mp (all_demanded c v finish i y)
    have h1 := hh x noneB
    have h2 := hh noneB x
    unfold shift d
    unfold ties at h1 h2
    linarith
  · rintro ⟨d,rfl⟩ t i x
    refine iff_of_true (all_demanded c v t i x) ?_
    intro y
    unfold shift ties
    linarith

/-- When receiving nothing is worth zero, matching all demands on the first path forces the two
original valuation profiles to be identical. -/
theorem normalized_identical (h : sameReports (ties c) v v')
    (hv : ∀ i, v i noneB = 0) (hv' : ∀ i, v' i noneB = 0) : v' = v := by
  obtain ⟨d,rfl⟩ := same_iff_shift.mp h
  have hz (i : I) : d i = 0 := by simpa [shift,hv i] using hv' i
  funext i x
  simp [shift,hz]

/-- Every nondecreasing common offset yields a nondecreasing path satisfying exactly the
full-path observation test in Equation 5.6, even for unnormalized real valuations. -/
theorem path_on (D : Set (Profile I)) (hc : Monotone c) : PathOn D (ties c) := by
  refine ⟨fun _ _ _ _ _ _ h => add_le_add_right (hc h) _, ?_⟩
  intro v _ v' _ h
  obtain ⟨d,rfl⟩ := same_iff_shift.mp h
  funext t i x
  rw [ties, ties, shift_marginal, shift]
  ring

/-- Any assignment maximizing total posted charges on this path is efficient for the original
values. -/
theorem efficient_of_posted {r : Allocation I} (h : EfficientAt (ties c v finish) r) :
    EfficientAt v r := by
  intro s
  have he := h s
  simp only [ties, sum_add_distrib, sum_sub_distrib] at he
  linarith

/-- With the common offset zero at the end, choosing a seller-revenue maximizer from the final
prices alone allocates efficiently, gives each bidder a demanded bundle and charges exactly its
VCG price for every real profile. -/
theorem ties_implement (hc : c finish = 0) (v : Profile I) :
    PostedVCG (ties c) v (sellerChoice (ties c v finish)) := by
  have h := efficient_of_posted (sellerChoice_efficient (ties c v finish))
  refine ⟨h, fun i => ⟨all_demanded _ _ _ _ _,?_⟩⟩
  rw [efficient_charge h, ties, hc, add_zero]

/-- Under the printed rules, a constant path of real personalized bundle prices implements the
VCG outcome simultaneously for all two-good profiles of any finite bidder set. -/
theorem constant_path :
    ∃ P : Auction I, PathOn Set.univ P ∧ (∀ v t, P v t = P v finish) ∧
      ∀ v, PostedVCG P v (sellerChoice (P v finish)) := by
  exact ⟨ties (fun _ => 0), path_on _ monotone_const, fun _ _ => rfl,
    fun v => ties_implement rfl v⟩

/-- Even requiring each bundle price to increase strictly and continuously does not repair the
printed claim when negative prices are allowed. -/
theorem increasing_path :
    ∃ P : Auction I, PathOn Set.univ P ∧
      (∀ v i x, StrictMono (fun t => P v t i x) ∧ Continuous (fun t => P v t i x)) ∧
      ∀ v, PostedVCG P v (sellerChoice (P v finish)) := by
  let c (t : Time) := t.val - 1
  have h : StrictMono c := by
    intro a b hab
    change a.val < b.val at hab
    unfold c
    linarith
  have he : c finish = 0 := sub_self _
  refine ⟨ties c,path_on _ h.monotone, fun v i x => ⟨?_,?_⟩,fun v => ties_implement he v⟩
  · intro a b hab
    exact add_lt_add_right (h hab) _
  exact continuous_const.add (continuous_subtypeVal.sub continuous_const)

/-- The negation of the claimed obstruction in 5.6.1 holds for every valid nonsubstitutes
bidder and any class of substitutes opponents, since the same auction rule works on the whole
domain. -/
theorem no_obstruction (i : I) (bad : Bundle → ℝ) :
    ¬ ∃ D : Set (Profile I),
      (∀ v ∈ D, v i = bad ∧ ∀ j, j ≠ i → Substitutes (v j)) ∧
        ∀ P : Auction I, PathOn Set.univ P → ¬ ∀ v ∈ D, Implements P v := by
  rintro ⟨D,_,fail⟩
  obtain ⟨P,hP,_,hImpl⟩ := constant_path (I := I)
  exact fail P hP (fun v _ => ⟨_,hImpl v⟩)

/-- With values for receiving nothing and the final offset both zero, the terminal price of
receiving nothing is minus the bidder’s VCG utility. -/
theorem empty_price (hv : ∀ i, v i noneB = 0) (hc : c finish = 0) (i : I) :
    ties c v finish i noneB = -marginal bundle v i := by
  simp [ties,hv,hc]

end
end Vohra.PriceDiscovery
