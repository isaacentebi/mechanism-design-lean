module

public import Vohra.TradeCutoff.Corner

@[expose] public section

/-! A direct welfare bound. Split a gain at one half. Monotonicity
bounds the positive parts by the trade probabilities at zero cost and
the highest value. Their integrals are limited by the two envelope
inequalities at that same pair of reports. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

variable {x p z : Rule}

def upper (x : Rule) : Rule := fun r =>
  whenFree x r.1 * lowCost r.2 + highValue r.1 * whenHighest x r.2

/-- If a measurable trade probability x admits transfers making truth weakly dominant for
both parties with nonnegative truthful payoffs and no outside subsidy at every pair, then
every value and cost pair (v,s) in [0,1]² satisfies (v − s)x(v,s) ≤ x(v,0) max(0,1/2 − s) +
x(1,s) max(0,v − 1/2). -/
theorem Statewise.bounds (h : Statewise x p z) (r : ℝ × ℝ) (hr : Box 0 1 0 1 r) :
    (r.1 - r.2) * x r ≤ upper x r := by
  have hb : x r ≤ whenHighest x r.2 :=
    (h.buyer r.2 hr.2).monotone hr.1 (right_mem_Icc.mpr U.le) hr.1.2
  have hs : x r ≤ whenFree x r.1 :=
    neg_le_neg_iff.mp ((h.seller r.1 hr.1).monotone (left_mem_Icc.mpr U.le) hr.2 hr.2.1)
  have hn := (h.prob r hr).1
  have ha : x r * (1/2 - r.2) ≤ whenFree x r.1 * lowCost r.2 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hn).trans
      (mul_le_mul_of_nonneg_right hs (le_max_left _ _))
  have hd : (r.1 - 1/2) * x r ≤ highValue r.1 * whenHighest x r.2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hn).trans
      (mul_le_mul_of_nonneg_left hb (le_max_left _ _))
  unfold upper
  linarith only [ha,hd]

/-- For independent value v and cost s uniform on [0,1], if a measurable trade probability x
admits transfers making truth weakly dominant for both parties with nonnegative truthful
payoffs and no outside subsidy at every pair, then x(v,0) max(0,1/2 − s) + x(1,s) max(0,v −
1/2) is integrable with mean at most 1/8. -/
theorem Statewise.majorant (h : Statewise x p z) :
    Integrable (upper x) joint ∧ (∫ r, upper x r ∂joint) ≤ 1 / 8 := by
  have infree : Integrable (whenFree x) U.μ :=
    (h.toFeasible.means U U).atSell 0 (left_mem_Icc.mpr U.le)
  have intop : Integrable (whenHighest x) U.μ :=
    (h.toFeasible.means U U).atBuy 1 (right_mem_Icc.mpr U.le)
  have hr := infree.mul_prod lowCost_int
  have hs := highValue_int.mul_prod intop
  refine ⟨hr.add hs,?_⟩
  unfold upper
  rw [integral_add hr hs,integral_prod_mul,integral_prod_mul,lowCost_mean,highValue_mean]
  linarith only [h.corner]

/-- For independent unit-uniform private values and costs with
quasilinear payoffs, any measurable trade lottery making truth dominant,
participation voluntary and transfers self-financing at every report
pair earns at most 1/8 in expected gains, even with separate prices. -/
theorem Statewise.bound (h : Statewise x p z) :
    surplus U U x ≤ 1 / 8 := by
  apply le_trans _ h.majorant.2
  exact integral_mono_ae (h.toFeasible.gains U U) h.majorant.1 ((ae_box U U).mono h.bounds)

/-- For independent unit-uniform private values and costs, the greatest
expected gain with dominant-strategy truth, voluntary participation and
no subsidy at any report pair is 1/8, attained by posting one half. -/
theorem posted_optimal :
    IsGreatest {w : ℝ | ∃ x p z, Statewise x p z ∧ w = surplus U U x} (1 / 8) ∧
    surplus U U (postedTrade (1/2)) = 1 / 8 := by
  have he : surplus U U (postedTrade (1/2)) = 1 / 8 := by
    rw [posted_surplus (by constructor <;> norm_num)]
    norm_num
  have hs : Statewise (postedTrade (1/2)) (postedPayment (1/2)) (postedPayment (1/2)) :=
    ⟨posted_feasible _,fun s _ => posted_buyer _ s _,fun v _ => posted_seller _ v _,
      fun r _ => ⟨(posted_IR _ r).1,le_rfl,(posted_IR _ r).2⟩⟩
  refine ⟨⟨⟨_,_,_,hs,he.symm⟩, ?_⟩,he⟩
  rintro _ ⟨_,_,_,h,rfl⟩
  exact h.bound

end
end Vohra.Bargain.UnitMarket
