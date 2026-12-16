module

public import Vohra.IrregularBudget.Cutoffs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! The adjusted reserve equation has a solution here. The failure is
therefore stronger than nonexistence of cutoffs satisfying that equation. -/

namespace Vohra.BudgetLimit.Irregular
open Set
noncomputable section

def upper : ℝ := 1 - Real.sqrt 23 / 8

private theorem upper_bounds : 1/4 < upper ∧ upper ≤ 1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)
  unfold upper
  constructor <;> nlinarith [Real.sqrt_nonneg 23]

private theorem budget_pdf : law.pdf budget = 1 := by
  norm_num [law,density,budget,max_def]

private theorem budget_cdf : law.cdf budget = 77/128 := by
  rw [cdf budget_mem]
  norm_num [budget]

private theorem quarter_cdf : law.cdf (1/4) = 5/8 := by
  rw [cdf (by norm_num [unit])]
  norm_num

variable {r c : ℝ}

private theorem negative (hr : 0 ≤ r) (hb : r ≤ budget) : law.virtual r < 0 := by
  have hr' : r ≤ 1/4 := hb.trans (by norm_num [budget])
  have mem : r ∈ unit := ⟨hr,hb.trans budget_mem.2⟩
  have hp : 0 < law.pdf r := density_positive r
  have hf : law.pdf r = 9/2 - 16*r := by
    change density r = _
    rw [density,max_eq_left (sub_nonneg.mpr hr')]
    ring
  rw [Continuous.Law.virtual,sub_neg,lt_div_iff₀ hp,hf,cdf mem,ite_eq_left hr']
  nlinarith [sq_nonneg (r - 3/16)]

private theorem reserve_iff : score law c budget = 0 ↔ eta law c = 23/128 := by
  rw [score,Continuous.Law.virtual,budget_cdf,budget_pdf]
  unfold budget
  constructor <;> intro h <;> linarith

private theorem early_eta (hb : budget ≤ c) (hc : c ≤ 1/4) :
    23/128 < eta law c := by
  have mem : c ∈ unit := ⟨budget_mem.1.trans hb,hc.trans (by norm_num)⟩
  have hm := PoolFeasible.cdf_mono law mem (show (1/4:ℝ) ∈ unit by norm_num [unit]) hc
  have hn := PoolFeasible.cdf_mono law budget_mem mem hb
  rw [quarter_cdf] at hm
  rw [budget_cdf] at hn
  have hf : law.pdf c ≤ 1 := (density_antitone hb).trans_eq budget_pdf
  have hp : 0 < c * law.pdf c + (1 - law.cdf c) :=
    add_pos_of_nonneg_of_pos (mul_nonneg mem.1 (density_positive c).le) (by linarith)
  rw [eta,lt_div_iff₀ hp]
  have hs : (3/8:ℝ)^2 ≤ (1 - law.cdf c)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith [mul_le_of_le_one_right mem.1 hf]

private theorem late_eta (hc : 1/4 < c) (hu : c ≤ 1) :
    eta law c = (1 - c)^2 / 2 := by
  have hf : law.pdf c = 1/2 := by
    change density c = _
    rw [density,max_eq_right (sub_nonpos.mpr hc.le),mul_zero,add_zero]
  have mem : c ∈ unit := ⟨by linarith,hu⟩
  rw [eta,hf,cdf mem,ite_eq_right hc.not_ge,
    show c * (1/2) + (1 - (1+c)/2) = 1/2 by ring]
  ring

theorem upper_eta : eta law upper = 23/128 := by
  rw [late_eta upper_bounds.1 upper_bounds.2]
  unfold upper
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)]

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, the only ordered cutoffs in [0,1] satisfying the adjusted reserve and budget conditions are
reserve 7/32 and pooling cutoff 1 − √23/8. -/
theorem cutoffs_iff :
    Cutoffs law 1 budget r c ↔ r = budget ∧ c = upper := by
  constructor
  · intro h
    have hprice := (top_one law h.low h.le h.high).1
    have hr : r = budget := by
      rcases h.bind with h1|hb
      · have hv := negative h.low (hprice.symm.trans_le h.affordable)
        have hz : law.virtual r = 0 := by
          simpa [score,h1,eta,cdf_one] using h.reserve
        exact (hv.ne hz).elim
      exact hprice.symm.trans hb
    subst r
    have he := reserve_iff.mp h.reserve
    have hc : 1/4 < c := lt_of_not_ge fun hn => (early_eta h.le hn).ne he.symm
    rw [late_eta hc h.high] at he
    have hu := upper_eta
    rw [late_eta upper_bounds.1 upper_bounds.2] at hu
    have ht : (1 - c)^2 = (1 - upper)^2 := by linarith
    have hs := (sq_eq_sq₀ (sub_nonneg.mpr h.high) (sub_nonneg.mpr upper_bounds.2)).mp ht
    exact ⟨rfl,by linarith⟩
  rintro ⟨rfl,rfl⟩
  have le : budget ≤ upper := (show budget ≤ 1/4 by norm_num [budget]).trans upper_bounds.1.le
  have hp := (top_one law budget_mem.1 le upper_bounds.2).1
  exact ⟨budget_mem.1,le,upper_bounds.2,reserve_iff.mpr upper_eta,hp.le,.inr hp⟩

/-- The selected upper cutoff yields a positive corrected score at 3/16, zero at the reserve 7/32 and a negative score at 1/4, so the corrected score also fails monotonicity. -/
theorem corrected_fall :
    score law upper (3/16) = 1/64 ∧ score law upper budget = 0 ∧
    score law upper (1/4) = -9/64 ∧ ¬MonotoneOn (score law upper) unit := by
  have h₁ : score law upper (3/16) = 1/64 := by
    rw [score,upper_eta,virtual_values.1]
    norm_num [law,density,max_def]
  have h₂ : score law upper (1/4) = -9/64 := by
    rw [score,upper_eta,virtual_values.2]
    norm_num [law,density]
  refine ⟨h₁,reserve_iff.mpr upper_eta,h₂,?_⟩
  intro hm
  have h := hm (show (3/16:ℝ) ∈ unit by norm_num [unit])
    (show (1/4:ℝ) ∈ unit by norm_num [unit]) (by norm_num)
  linarith

/-- For one bidder with value t drawn on [0,1] from density 1/2 + 16 max(1/4 − t, 0) and budget
7/32, the posted price in (6.30) with reserve 7/32 and pooling cutoff 1 − √23/8 satisfies both
cutoff equations and earns 357/4096 in LR, while the feasible equal lottery over thresholds 3/16 and
1/4 earns 360/4096. -/
theorem LR_gap :
    let A := chance law 1 budget upper
    Cutoffs law 1 budget budget upper ∧ LR law 1 budget budget upper A ∧
    LR law 1 budget (3/16) (1/4) lottery ∧
    objective law budget upper A = 357/4096 ∧
    objective law (3/16) (1/4) lottery = 360/4096 ∧
    objective law (3/16) (1/4) lottery - objective law budget upper A = 3/4096 := by
  intro A
  have hc : Cutoffs law 1 budget budget upper := cutoffs_iff.mpr ⟨rfl,rfl⟩
  have h : LR law 1 budget budget upper A :=
    candidate_LR_iff.mpr ⟨hc.low,hc.le,hc.high,rfl⟩
  have v : objective law budget upper A = 357/4096 := (binding_value h).2
  exact ⟨hc,h,lottery_LR,v,lottery_objective,by rw [lottery_objective,v]; norm_num⟩

end
end Vohra.BudgetLimit.Irregular
