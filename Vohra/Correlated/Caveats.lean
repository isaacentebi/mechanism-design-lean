module

public import Vohra.Correlated.Binary

@[expose] public section

/-! Diagnostics for pp. 130–133. These priors have full support. The
conditional transfer for a losing report matters even when nobody lies. -/

namespace Vohra.Correlated
open Finset
noncomputable section

/-- With finite states and positive belief rows, if a lower private value sometimes receives a positive chance of winning, full Bayesian extraction forces that type to lose money in some truthful state of positive probability. -/
theorem Beliefs.loss_needed {T S : Type} [Fintype S] {f : Beliefs T S}
    {v : T → ℝ} {x p : T → S → ℝ} (h : f.Extracts (linear v x) p)
    {t u : T} (lt : v t < v u) (pos : ∀ a s, 0 < f.prob a s)
    (nn : ∀ s, 0 ≤ x t s) (gets : ∃ s, 0 < x t s) :
    ∃ s, 0 < f.prob t s ∧ v t * x t s < p t s := by
  by_contra! no
  have ir (s : S) := no s (pos t s)
  have le := ((f.extracts_iff _ _).mp h t).2 u
  obtain ⟨a,ha⟩ := gets
  apply le.not_gt
  refine sum_lt_sum (fun s _ => ?_) ⟨a,mem_univ _,?_⟩
  · exact mul_le_mul_of_nonneg_left ((ir s).trans (mul_le_mul_of_nonneg_right lt.le (nn s)))
      (pos u s).le
  · exact mul_lt_mul_of_pos_left ((ir a).trans_lt (mul_lt_mul_of_pos_right lt ha)) (pos u a)

namespace Caveats
open Binary

-- Low-low, low-high and high-low each have mass 1/6. High-high has mass 1/2.
def tilted : Joint Bool Bool where
  mass t s := if t ∧ s then 1/2 else 1/6
  nonneg t s := by split <;> norm_num
  total := by norm_num [Fintype.sum_bool]
  rows t := by cases t <;> norm_num [Fintype.sum_bool]
  cols t := by cases t <;> norm_num [Fintype.sum_bool]

theorem tilted_swap : tilted.swap = tilted :=
  tilted.swap_eq (by intro t s; simp [tilted,and_comm])

theorem tilted_cone : tilted.belief.Cone := by
  rw [Beliefs.binary_iff]
  intro eq
  have bad := congrFun eq true
  norm_num [tilted,Joint.belief,Joint.marginal,Fintype.sum_bool] at bad

def x := share (1/2)
def v := value 1 2
def V := linear v x

def price (t s : Bool) : ℝ :=
  if t then (if s then 1 else 2) else (if s then 1/2 else 0)

/-- For two bidders with values 1 and 2 and joint probabilities (1,1,1,3)/6 in low-to-high order, if
the highest report wins one object with fair ties and a low report pays 0 against low and 1/2
against high, using a column of conditional probabilities instead of bidder two’s low-type row gives
mass 3/4 and an apparent expected net payoff of 1/8 instead of zero. -/
theorem wrong_column :
    tilted.swap = tilted ∧ tilted.swap.belief.prob false true = 1/2 ∧
      tilted.belief.prob true false = 1/4 ∧ (∑ t, tilted.belief.prob t false) = 3/4 ∧
      tilted.swap.belief.payoff V price false false = 0 ∧
      (∑ t, tilted.belief.prob t false * (V false false t - price false t)) = 1/8 := by
  rw [tilted_swap]
  norm_num [Beliefs.payoff,Beliefs.mean,Joint.belief,Joint.marginal,tilted,Fintype.sum_bool,
    V,linear,x,v,share,value,price]

theorem tilted_extracts : tilted.belief.Extracts V price := by
  rw [Beliefs.extracts_iff]
  intro r
  constructor
  · cases r <;> norm_num [Beliefs.mean,Joint.belief,Joint.marginal,tilted,Fintype.sum_bool,
      V,linear,x,v,share,value,price]
  · intro t
    cases t <;> cases r <;> norm_num [Beliefs.mean,Joint.belief,Joint.marginal,tilted,
      Fintype.sum_bool,V,linear,x,v,share,value,price]

/-- When two bidders maximize expected value minus payment with private values 1 and 2 and joint
probabilities (1,1,1,3)/6 in low-to-high order, awarding one object to the highest report with fair
ties and charging (0,1/2,2,1) in own-report-first order earns the full-information maximum 11/6 with
Bayesian truth and zero interim payoffs. -/
theorem tilted_optimum :
    tilted.Admissible v v x x price price ∧ tilted.belief.ZeroRent V price ∧
      tilted.revenue price price = 11/6 ∧ tilted.benchmark v v = 11/6 ∧
      ∀ a b p q, tilted.Admissible v v a b p q → tilted.revenue p q ≤ 11/6 := by
  have ok : Feasible x x := (policy (L := 1) (H := 2) (by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl).1
  have h := tilted_extracts
  have bench : tilted.benchmark v v = 11/6 := by
    norm_num [Joint.benchmark,Joint.average,best,tilted,v,value,Fintype.sum_bool,max_def]
  refine ⟨⟨ok,h.bic,h.ir,by rw [tilted_swap]; exact h.bic, by rw [tilted_swap]; exact h.ir⟩,
    h.zero,?_,bench,fun _ _ _ _ g => g.bound.trans_eq bench⟩
  rw [Joint.revenue_eq]
  norm_num [Joint.average,tilted,price,Fintype.sum_bool]

/-- When two bidders with private values 1 and 2 and joint probabilities (1,1,1,3)/6 in low-to-high
order compete for one object awarded to the highest report with fair ties, every contingent charge
making honesty optimal at zero expected value minus payment for both types charges a losing low type
at least 1/4 against a high opponent. -/
theorem losing_charge {p : Bool → Bool → ℝ} (h : tilted.belief.Extracts V p) :
    x false true = 0 ∧ 1/4 ≤ p false true := by
  obtain ⟨a,b⟩ := (Beliefs.extracts_iff _ _ _).mp h false
  specialize b true
  norm_num [Beliefs.mean,Joint.belief,Joint.marginal,tilted,Fintype.sum_bool,
    V,linear,x,v,share,value] at a b
  exact ⟨rfl,by linarith⟩

/-- When two bidders with private values 1 and 2 and joint probabilities (1,1,1,3)/6 in low-to-high
order maximize expected value minus payment, always giving one object to bidder one admits
unrestricted contingent charges with Bayesian honesty and zero interim payoffs but earns only 5/3
against the attainable 11/6. -/
theorem zero_rents_insufficient :
    let a := fun (_ _ : Bool) => (1 : ℝ)
    let b := fun (_ _ : Bool) => (0 : ℝ)
    ∃ p q, tilted.Admissible v v a b p q ∧
      tilted.belief.ZeroRent (linear v a) p ∧ tilted.swap.belief.ZeroRent (linear v b) q ∧
      tilted.revenue p q = 5/3 ∧ tilted.revenue p q < tilted.revenue price price := by
  intro a b
  have ok : Feasible a b := by intro t s; norm_num [a,b]
  obtain ⟨p,q,h,zero,zero',eq⟩ := Joint.fixed_rule tilted_cone
    (by rw [tilted_swap]; exact tilted_cone) v v ok
  have w : tilted.welfare v v a b = 5/3 := by
    rw [Joint.welfare,Joint.revenue_eq]
    norm_num [Joint.average,tilted,v,value,a,b,Fintype.sum_bool]
  refine ⟨p,q,h,zero,zero',eq.trans w,?_⟩
  rw [eq,w,tilted_optimum.2.2.1]
  norm_num

def opposite : Joint Bool Bool where
  mass t s := if t = s then 1/8 else 3/8
  nonneg t s := by split <;> norm_num
  total := by norm_num [Fintype.sum_bool]
  rows t := by cases t <;> norm_num [Fintype.sum_bool]
  cols t := by cases t <;> norm_num [Fintype.sum_bool]

/-- When two bidders with private values 1 and 2 and joint probabilities (1,3,3,1)/8 in low-to-high
order compete for one object awarded to the highest report with fair ties, unrestricted contingent
charges can make honesty optimal at zero expected value minus payment for both types only by paying
the losing low type at least 3/16 against a high opponent. -/
theorem subsidy_needed :
    opposite.belief.Cone ∧ (∃ p, opposite.belief.Extracts V p) ∧
      ∀ p, opposite.belief.Extracts V p → p false true ≤ -3/16 := by
  have cone : opposite.belief.Cone := by
    rw [Beliefs.binary_iff]
    intro eq
    have bad := congrFun eq true
    norm_num [opposite,Joint.belief,Joint.marginal,Fintype.sum_bool] at bad
  refine ⟨cone,(Beliefs.cone_iff_universal _).mp cone V, fun p h => ?_⟩
  obtain ⟨a,b⟩ := (Beliefs.extracts_iff _ _ _).mp h false
  specialize b true
  norm_num [Beliefs.mean,Joint.belief,Joint.marginal,opposite,Fintype.sum_bool,
    V,linear,x,v,share,value] at a b
  linarith

end Caveats
end
end Vohra.Correlated
