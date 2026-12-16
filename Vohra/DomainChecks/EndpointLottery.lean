module

public import Vohra.DomainChecks.Endpoint

@[expose] public section

/-! Page 62 assumes one coordinate per pure outcome. Use the same
one-object allocation on a line in the two-dimensional type square,
or on the whole square, by reading the coordinate for receiving the object. -/

namespace Vohra.DomainChecks.Endpoint
open IC IC.Geometry Set Module
noncomputable section

abbrev Vec := Bool → ℝ
def square : Set Vec := Icc 0 1
def axis : Set Vec := {t | t ∈ square ∧ t false = 0}
def point (x : ℝ) : Vec := fun i => if i then x else 0
def pureValue (t : Vec) : Bool → ℝ := value (t true)
def draw (t : Vec) : Vec := Pi.single (give (t true)) 1
def bill (c : ℝ) (t : Vec) : ℝ := price c (give (t true))
def lotteryTable (D : Set Vec) := restricted D (expected pureValue) draw

/-- The axis with zero value-coordinate for receiving nothing is a convex
copy of the unit interval inside the two-coordinate type square. -/
theorem embedding :
    Function.Injective point ∧ point '' interval = axis ∧ Convex ℝ axis := by
  refine ⟨?_,?_,?_⟩
  · intro s t h
    simpa [point] using congrFun h true
  · ext t
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      refine ⟨⟨?_,?_⟩,rfl⟩ <;> intro i <;> cases i <;> simp [point,hx,hy]
    · rintro ⟨⟨h0,h1⟩,ht⟩
      exact ⟨t true,⟨h0 _,h1 _⟩,by funext i; cases i <;> simp [point,ht]⟩
  · rintro s ⟨hs,h0⟩ t ⟨ht,h1⟩ a b ha hb e
    refine ⟨(convex_Icc (0 : Vec) 1) hs ht ha hb e,?_⟩
    simp [h0,h1]

private theorem on_interval {t : Vec} (ht : t ∈ square) : t true ∈ interval :=
  ⟨ht.1 _,ht.2 _⟩

private theorem point_mem {x : ℝ} (hx : x ∈ interval) : point x ∈ axis :=
  embedding.2.1 ▸ mem_image_of_mem point hx

/-- At every type and report, the expected value of the assigned lottery
equals the scalar example's payoff before charges. -/
theorem agrees (t r : Vec) :
    expected pureValue t (draw r) = value (t true) (give (r true)) := by
  simp [expected,draw,pureValue,Pi.single_apply]

/-- For one risk-neutral quasilinear buyer on any convex subset of the unit square containing both
ends of the object axis, if the object is worth 1 exactly when its coordinate is 1, only reports
with that coordinate at 1 win and all other values and losing charges are zero, every lottery has
convex expected value yet every object price in [0,1] makes truth and participation optimal with a
zero outside option. -/
theorem lottery_counterexample {D : Set Vec} (hD : Convex ℝ D)
    (sub : D ⊆ square) (hl : point 0 ∈ D) (hh : point 1 ∈ D) :
    (∀ p, IsLottery p → ConvexOn ℝ D (fun t => expected pureValue t p)) ∧
    (∀ t, IsLottery (draw t)) ∧
    (∀ i : Bool, ∃ t ∈ D, draw t = Pi.single i 1) ∧
    (∀ c ∈ interval, Honest (lotteryTable D) (fun t => bill c t.val) ∧
      IR (lotteryTable D) (fun t => bill c t.val)) ∧
    ¬ RevenueEquivalent (lotteryTable D) := by
  let proj (t : D) : interval := ⟨t.val true,on_interval (sub t.property)⟩
  have honest (c : ℝ) (hc : c ∈ interval) :
      Honest (lotteryTable D) (fun t => bill c t.val) := by
    intro t r
    simp only [lotteryTable,restricted,agrees]
    exact (price_iff c).mpr hc (proj t) (proj r)
  refine ⟨?_,fun t => certain _,?_,?_,?_⟩
  · intro p hp
    apply expected_convex hD _ hp
    intro i
    refine ⟨hD,?_⟩
    intro s hs t ht a b ha hb e
    exact (convex i).2 (on_interval (sub hs)) (on_interval (sub ht)) ha hb e
  · rintro (_|_)
    · exact ⟨point 0,hl,by norm_num [draw,give,point]⟩
    · exact ⟨point 1,hh,by norm_num [draw,give,point]⟩
  · intro c hc
    refine ⟨honest c hc,fun t => ?_⟩
    simp only [lotteryTable,restricted,agrees]
    exact (participation hc).1 (proj t)
  · intro h
    obtain ⟨c,hc⟩ := h _ _ (honest 0 low.property) (honest 1 high.property)
    have l := hc ⟨point 0,hl⟩
    have u := hc ⟨point 1,hh⟩
    norm_num [bill,point,price,give] at l u
    linarith

/-- For one risk-neutral quasilinear buyer on the unit square or its object axis, if the object is
worth 1 exactly when its coordinate is 1, only reports with that coordinate at 1 win and all other
values and losing charges are zero, both 0 and 1 are truthful voluntary object prices with a zero
outside option despite convex expected values for every lottery. -/
theorem two_coordinates :
    Convex ℝ square ∧ finrank ℝ (vectorSpan ℝ square) = 2 ∧
    (∀ p, IsLottery p → ConvexOn ℝ square (fun t => expected pureValue t p)) ∧
    (∀ t, IsLottery (draw t)) ∧
    (∀ i : Bool, ∃ t ∈ square, draw t = Pi.single i 1) ∧
    Implementable (lotteryTable square) ∧ ¬ RevenueEquivalent (lotteryTable square) ∧
    Implementable (lotteryTable axis) ∧ ¬ RevenueEquivalent (lotteryTable axis) := by
  have cv : Convex ℝ square := convex_Icc _ _
  have sub : axis ⊆ square := fun _ h => h.1
  have h0 := point_mem low.property
  have h1 := point_mem high.property
  obtain ⟨hc,hd,hi,hp,hn⟩ := lottery_counterexample cv Subset.rfl (sub h0) (sub h1)
  obtain ⟨_,_,_,hp',hn'⟩ := lottery_counterexample embedding.2.2 sub h0 h1
  exact ⟨cv,(cube_dimension Bool).trans (by decide),hc,hd,hi,
    ⟨_,(hp _ low.property).1⟩,hn,⟨_,(hp' _ low.property).1⟩,hn'⟩

end
end Vohra.DomainChecks.Endpoint
