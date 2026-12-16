module

public import Vohra.CutoffExistence.Reserve

@[expose] public section

/-! Section 6.3.1, equations (6.29) and (6.30). Vary the start of pooling
and use the corresponding zero of the adjusted score as the reserve. -/

namespace Vohra.BudgetLimit.CutoffExistence
open MeasureTheory Set intervalIntegral
noncomputable section

variable {F : Law} {n : ℕ} {b : ℝ}

/-- For a law on the unit interval and at least one bidder, the price formula is continuous in the two cutoffs on the unit square. -/
theorem price_continuous (F : Law) (hn : 0 < n) :
    Continuous (fun p : unit × unit => price F n p.1 p.2) := by
  have hs : ContinuousOn (fun c => ∑ j ∈ Finset.range n, F.cdf c ^ j) unit :=
    continuousOn_finsetSum _ fun j _ => (cdf_cont F).pow j
  have hp : ContinuousOn (pool F n) unit :=
    hs.div continuousOn_const fun _ _ => (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  let g := fun t => F.cdf t ^ (n - 1)
  have hg : ContinuousOn g unit := (cdf_cont F).pow _
  have hi (x : unit) : IntervalIntegrable g volume 0 x :=
    (hg.mono (Icc_subset_Icc le_rfl x.property.2)).intervalIntegrable_of_Icc x.property.1
  have hG : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, g t) unit := by
    rw [unit, ← uIcc_of_le F.le]
    exact ((hi 1).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  refine (((continuousOn_id.mul hp).domRestrict.comp continuous_snd).sub
    ((hG.domRestrict.comp continuous_snd).sub (hG.domRestrict.comp continuous_fst))).congr ?_
  intro p
  exact congrArg (p.2.val * pool F n p.2 - ·) (integral_interval_sub_left (hi p.2) (hi p.1))

/-- For n ≥ 1 independent draws from a common continuous strictly positive density on [0,1] with
strictly increasing virtual values, the top charge in (6.29) varies continuously with the pooling
cutoff when the reserve makes the adjusted score zero and the pooled chance at cutoff one is one. -/
theorem budget_continuous (h : Regular F) (hn : 0 < n) :
    Continuous (fun c : unit => price F n (reserve h c) c) :=
  (price_continuous F hn).comp ((reserve_continuous h).prodMk continuous_id)

/-- For any bidder count and a positive continuous density on [0,1] with strictly increasing
virtual values, pooling from zero with the corresponding zero-score reserve gives a top charge
of zero. -/
theorem price_zero (h : Regular F) (n : ℕ) : price F n (reserve h 0) 0 = 0 := by
  have hr : (reserve h 0 : ℝ) = 0 := le_antisymm (reserve_le h 0) (reserve h 0).property.1
  simp [price, hr]

/-- For n ≥ 1 independent draws from a common continuous strictly positive density on [0,1] with
strictly increasing virtual values, every budget from zero through the top charge at pooling cutoff
one can be met exactly by ordered cutoffs in [0,1] with zero adjusted score at the reserve. -/
theorem binding_cutoffs (h : Regular F) (hn : 0 < n) (hb : 0 ≤ b)
    (hu : b ≤ price F n (reserve h 1) 1) :
    ∃ r c, Cutoffs F n b r c ∧ price F n r c = b := by
  obtain ⟨c, he⟩ := intermediate_value_univ (0 : unit) 1 (budget_continuous h hn)
    (show b ∈ Icc (price F n (reserve h 0) 0) (price F n (reserve h 1) 1) from
      ⟨(price_zero h n).le.trans hb, hu⟩)
  exact ⟨reserve h c, c, ⟨(reserve h c).property.1, reserve_le h c, c.property.2,
    score_reserve h c, he.le, Or.inr he⟩, he⟩

/-- For n ≥ 1 independent draws from a common continuous strictly positive density on [0,1] with
strictly increasing virtual values and any nonnegative budget, there are ordered cutoffs in [0,1]
with zero adjusted score at the reserve and a top charge within budget that can fall short only when
pooling starts at one. -/
theorem exists_cutoffs {F : Law} {n : ℕ} {b : ℝ} (h : Regular F) (hn : 0 < n) (hb : 0 ≤ b) :
    ∃ r c, Cutoffs F n b r c := by
  rcases le_total (price F n (reserve h 1) 1) b with ha | hu
  · exact ⟨reserve h 1, 1, (reserve h 1).property.1, reserve_le h 1, le_rfl,
      score_reserve h 1, ha, Or.inl rfl⟩
  obtain ⟨r, c, hc, _⟩ := binding_cutoffs h hn hb hu
  exact ⟨r, c, hc⟩

end
end Vohra.BudgetLimit.CutoffExistence
