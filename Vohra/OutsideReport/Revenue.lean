module

public import Vohra.OutsideReport.Basic

@[expose] public section

/-! Page 111. Prices from a free dummy source solve both programs whenever
the extended one is feasible, including when some gross values are signed. -/

namespace Vohra.OutsideReport
open IC Network
attribute [local instance] Network.complete
noncomputable section

variable {T : Type} {U : Table T ℝ}

/-- The infimum of walk costs from the dummy report in the extended incentive graph. -/
def prices (U : Table T ℝ) : Option T → ℝ := dist (arc (extend U 0)) none

/-- For any real interim table admitting truthful charges with a free zero-value dummy row
and column, the distances from the dummy are the highest truthful charges there and their
restriction gives the highest truthful charges leaving each type at least zero payoff. -/
theorem greatest (hf : ∃ q, q none = 0 ∧ Honest (extend U 0) q) :
    IsGreatest {q | q none = 0 ∧ Honest (extend U 0) q} (prices U) ∧
    IsGreatest {p | Honest U p ∧ IR U p} (prices U ∘ some) := by
  obtain ⟨q, _, hq⟩ := hf
  obtain ⟨h, hz, hbound⟩ := potential_bounds (connected_complete (Option T))
    ((rochet _).mp ⟨q, hq⟩) none
  have hg : IsGreatest {q | q none = 0 ∧ Honest (extend U 0) q} (prices U) := by
    refine ⟨⟨hz, honest_iff.mpr h⟩, ?_⟩
    rintro r ⟨hr, hh⟩ t
    simpa [hr, prices] using (hbound r (honest_iff.mp hh) t).2
  obtain ⟨ht, hi, hn⟩ := (extended_iff _ hg.1.1).mp hg.1.2
  refine ⟨hg, ⟨ht, hi⟩, ?_⟩
  rintro p ⟨hp, hir⟩ t
  let m := fun s => max (p s) (prices U (some s))
  have hm : Honest U m := honest_iff.mpr ((honest_iff.mp hp).max (honest_iff.mp ht))
  have hm' : IR U m := fun s => sub_nonneg.mpr
    (max_le (sub_nonneg.mp (hir s)) (sub_nonneg.mp (hi s)))
  have he := zero_iff.mpr ⟨hm, hm', fun s => le_max_of_le_right (hn s)⟩
  have hmle : withZero m ≤ prices U := hg.2 ⟨rfl, he⟩
  exact (le_max_left _ _).trans (hmle (some t))

variable [Fintype T] {w p : T → ℝ}

/-- Weighted revenue on the original reports. -/
def revenue (w p : T → ℝ) := ∑ t, w t * p t

/-- The revenues from truthful schedules guaranteeing nonnegative truthful payoffs. -/
def original (U : Table T ℝ) (w : T → ℝ) : Set ℝ :=
  {z | ∃ p, Honest U p ∧ IR U p ∧ revenue w p = z}

/-- The revenues from truthful schedules on the extended table with a free dummy of weight zero. -/
def augmented (U : Table T ℝ) (d w : T → ℝ) : Set ℝ :=
  {z | ∃ q, q none = 0 ∧ Honest (extend U d) q ∧ revenue (withZero w) q = z}

/-- With finitely many ordinary types and zero weight on the dummy, weighted revenue equals
the weighted sum of charges on the original reports for every extended schedule. -/
theorem revenue_eq (w : T → ℝ) (q : Option T → ℝ) :
    revenue (withZero w) q = revenue w (q ∘ some) := by
  simp [revenue, Fintype.sum_option, withZero]

private theorem monotone (hw : ∀ t, 0 ≤ w t) {q : T → ℝ} (h : p ≤ q) :
    revenue w p ≤ revenue w q :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-- For a finite real interim table with nonnegative weights, if truthful charges exist with
a free zero-value dummy row and column of weight zero, the distances from the dummy maximize
weighted revenue both there and under the original truthfulness and participation constraints
with a zero outside option. -/
theorem same_maximum (hw : ∀ t, 0 ≤ w t) (hf : ∃ q, q none = 0 ∧ Honest (extend U 0) q) :
    IsGreatest (original U w) (revenue w (prices U ∘ some)) ∧
    IsGreatest (augmented U 0 w) (revenue w (prices U ∘ some)) := by
  obtain ⟨he, ho⟩ := greatest hf
  constructor
  · refine ⟨⟨_, ho.1.1, ho.1.2, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, hi, rfl⟩
    exact monotone hw (ho.2 ⟨hp, hi⟩)
  · refine ⟨⟨_, he.1.1, he.1.2, revenue_eq _ _⟩, ?_⟩
    rintro _ ⟨q, hq, hh, rfl⟩
    rw [revenue_eq]
    exact monotone hw (fun i => he.2 ⟨hq, hh⟩ (some i))

/-- For any feasible finite interim table of nonnegative gross values with nonnegative type
weights, a free zero-value dummy row and column of weight zero preserves the maximum weighted
revenue over real charges making honesty optimal and truthful net payoffs nonnegative. -/
theorem preserves_maximum (hu : ∀ t r, 0 ≤ U t r) (hw : ∀ t, 0 ≤ w t)
    (hf : ∃ p, Honest U p ∧ IR U p) :
    ∃ z, IsGreatest (original U w) z ∧ IsGreatest (augmented U 0 w) z :=
  ⟨_, same_maximum hw ((OutsideReport.feasible_iff hu).mp hf)⟩

/-- On a finite table of nonnegative gross values with positive total weight, every
revenue-maximizing truthful schedule giving nonnegative net payoffs remains truthful
unchanged when a free zero-value dummy row and column are added. -/
theorem optimal_extends (hu : ∀ t r, 0 ≤ U t r) (hw : 0 < ∑ t, w t)
    (hp : Honest U p) (hir : IR U p) (best : IsGreatest (original U w) (revenue w p)) :
    Honest (extend U 0) (withZero p) := by
  obtain ⟨c, hc, h⟩ := raise hu hp hir
  obtain ⟨hh, hi, _⟩ := zero_iff.mp h
  have k : revenue w (fun t => p t + c) ≤ revenue w p := best.2 ⟨_, hh, hi, rfl⟩
  simp only [revenue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at k
  have he : c = 0 := hc.eq_or_lt.elim Eq.symm fun hpos => by
    linarith [mul_pos hw hpos]
  simpa [he] using h

end
end Vohra.OutsideReport
