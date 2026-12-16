module

public import Vohra.TradeCutoff.Frontier
public import Vohra.TradePosted.All

@[expose] public section

/-! A sharper comparison when both parties require dominant strategies
and the intermediary must cover payments at every pair of reports. -/

namespace Vohra.Bargain.UnitMarket
open MeasureTheory Set
noncomputable section

/-- At every type pair honesty must be optimal, neither party can lose
relative to no trade, and the buyer's payment must cover the seller's receipt. -/
structure Statewise (x p z : Rule) : Prop extends Feasible 0 1 0 1 x where
  buyer : ∀ s ∈ Icc (0:ℝ) 1, IC.HonestOn (Icc 0 1) (fun v => x (v,s)) (fun v => p (v,s))
  seller : ∀ v ∈ Icc (0:ℝ) 1, IC.HonestOn (Icc 0 1) (fun s => -x (v,s)) (fun s => -z (v,s))
  gains : ∀ r, Box 0 1 0 1 r → r.2 * x r ≤ z r ∧ z r ≤ p r ∧ p r ≤ r.1 * x r

variable {x p z : Rule}

def whenFree (x : Rule) (v : ℝ) := x (v,0)
def whenHighest (x : Rule) (s : ℝ) := x (1,s)

private theorem uniform_interval (g : ℝ → ℝ) :
    (∫ t, g t ∂U.μ) = ∫ t in (0:ℝ)..1, g t := by
  rw [U.integral_eq]
  simp [U, Vohra.Continuous.uniform]

/-- With private value and cost in [0,1], dominant truth, participation
and no subsidy at every report, the mean probability of trade at zero
cost plus that at the highest value under uniform averaging is at most one. -/
theorem Statewise.corner (h : Statewise x p z) :
    (∫ v, whenFree x v ∂U.μ) + (∫ s, whenHighest x s ∂U.μ) ≤ 1 := by
  have l := left_mem_Icc.mpr U.le
  have r := right_mem_Icc.mpr U.le
  have hb := ((IC.payment_formula ordConnected_Icc l).mp (h.buyer 0 l)).2 1 r
  have hs := ((IC.payment_formula ordConnected_Icc l).mp (h.seller 1 r)).2 1 r
  rw [intervalIntegral.integral_neg] at hs
  have h0 := (h.gains (0,0) ⟨l,l⟩).2.2
  have h1 := (h.gains (1,1) ⟨r,r⟩).1
  have hc := (h.gains (1,0) ⟨r,l⟩).2.1
  have hp := (h.prob (1,0) ⟨r,l⟩).2
  rw [uniform_interval,uniform_interval]
  unfold whenFree whenHighest
  simp only [one_mul,zero_mul,zero_sub, neg_neg] at hb hs h0 h1
  linarith

def lowCost (s : ℝ) := max 0 (1/2 - s)
def highValue (v : ℝ) := max 0 (v - 1/2)

/-- For seller cost s uniform on [0,1], the shortfall max(0, 1/2 − s) has mean 1/8. -/
theorem lowCost_mean : (∫ s, lowCost s ∂U.μ) = 1 / 8 := by
  calc
    _ = ∫ s, gap 0 1 (1/2,s) ∂U.μ := by
      apply integral_congr_ae
      filter_upwards [U.ae_mem] with s hs
      simp only [gap, lowCost, max_eq_right hs.1, min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
    _ = 1 / 8 := by rw [gap_uniform_inner (by constructor <;> norm_num)]; norm_num

/-- For seller cost s uniform on [0,1], the shortfall max(0, 1/2 − s) is integrable. -/
theorem lowCost_int : Integrable lowCost U.μ := by
  rw [U.integrable_iff]
  exact (show Continuous (fun t => U.pdf t * lowCost t) by
    simp [U,Vohra.Continuous.uniform,lowCost]; fun_prop).intervalIntegrable _ _

/-- For buyer value v uniform on [0,1], the excess max(0, v − 1/2) is integrable. -/
theorem highValue_int : Integrable highValue U.μ := by
  rw [U.integrable_iff]
  exact (show Continuous (fun t => U.pdf t * highValue t) by
    simp [U,Vohra.Continuous.uniform,highValue]; fun_prop).intervalIntegrable _ _

/-- For buyer value v uniform on [0,1], the excess max(0, v − 1/2) has mean 1/8. -/
theorem highValue_mean : (∫ v, highValue v ∂U.μ) = 1 / 8 := by
  have f : highValue = fun v => lowCost v + (v - 1/2) := by
    funext v
    unfold highValue lowCost
    simp only [max_def]
    split_ifs <;> linarith
  have hi : Integrable (fun v => v - 1/2) U.μ := by
    rw [U.integrable_iff]
    exact (show Continuous (fun t => U.pdf t * (t - 1/2)) by
      simp [U,Vohra.Continuous.uniform]; fun_prop).intervalIntegrable _ _
  rw [f, integral_add lowCost_int hi,lowCost_mean,uniform_interval,
    intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num

end
end Vohra.Bargain.UnitMarket
