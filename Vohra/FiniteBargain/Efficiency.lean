module

public import Vohra.FiniteBargain.Criterion

@[expose] public section

/-! The lower-cost party must bear the liability at unequal costs.
Equal costs leave the assignment open, including randomization. -/

namespace Vohra.FiniteBargain
open Exchange Optimal
noncomputable section

variable {S B : Type} {c : S → ℝ} {v : B → ℝ} {x : Sheet S B}

/-- No disposal, all positive gains realized and every strict loss avoided. -/
structure Efficient (c : S → ℝ) (v : B → ℝ) (x : Sheet S B) : Prop where
  feasible : Probability x
  sell : ∀ s b, c s < v b → x s b = 1
  keep : ∀ s b, v b < c s → x s b = 0

def strictTrade (c : S → ℝ) (v : B → ℝ) (s : S) (b : B) : ℝ :=
  if c s < v b then 1 else 0

/-- For any costs and values, trading only on strict gains is efficient. -/
theorem strict_efficient (c : S → ℝ) (v : B → ℝ) : Efficient c v (strictTrade c v) := by
  refine ⟨fun s b => ?_,fun s b h => ite_eq_left h,fun s b h => ite_eq_right h.not_gt⟩
  unfold strictTrade
  split <;> simp

/-- For any costs and values, trading on ties as well as on strict gains is efficient. -/
theorem inclusive_efficient (c : S → ℝ) (v : B → ℝ) : Efficient c v (trade (-c) v) := by
  refine ⟨trade_probability _ _,fun s b h => ?_,fun s b h => ?_⟩
  · exact ite_eq_left (show 0 ≤ -c s + v b by linarith)
  exact ite_eq_right (show ¬ 0 ≤ -c s + v b by linarith)

/-- A bilateral rule without disposal is efficient exactly when it realizes the positive part of value minus cost at every report pair. -/
theorem efficient_iff_gain (hx : Probability x) :
    Efficient c v x ↔ ∀ s b, (v b - c s) * x s b = max (v b - c s) 0 := by
  constructor
  · intro h s b
    rcases lt_trichotomy (c s) (v b) with hlt | eq | hgt
    · rw [h.sell s b hlt,mul_one,max_eq_left (sub_nonneg.mpr hlt.le)]
    · simp [eq]
    rw [h.keep s b hgt,mul_zero,max_eq_right (sub_nonpos.mpr hgt.le)]
  intro h
  refine ⟨hx,fun s b hs => ?_,fun s b hs => ?_⟩
  · apply mul_left_cancel₀ (sub_pos.mpr hs).ne'
    rw [h,mul_one,max_eq_left (sub_nonneg.mpr hs.le)]
  apply mul_left_cancel₀ (sub_neg.mpr hs).ne
  rw [h,mul_zero,max_eq_right (sub_nonpos.mpr hs.le)]

variable [Fintype S] [Fintype B] (F : Law S) (G : Law B)

/-- Under independent finite full-support laws, equality of expectations under a pointwise upper bound forces equality at every pair. -/
theorem joint_eq_iff {x y : Sheet S B} (h : ∀ s b, x s b ≤ y s b) :
    F.jointMean G x = F.jointMean G y ↔ x = y := by
  rw [← F.mean_rows,← F.mean_rows,
    F.mean_eq_iff (a := G.rows x) (b := G.rows y) (fun s => G.mean_mono (h s))]
  exact ⟨fun e => funext fun s => (G.mean_eq_iff (h s)).mp (congrFun e s),fun e => by rw [e]⟩

/-- For independent full-support finite costs and values, a trade rule attains the full expected gains from trade exactly when it is efficient at every pair, with arbitrary tie decisions. -/
theorem efficient_iff_expected (hx : Probability x) :
    Efficient c v x ↔ surplus F G (-c) v (G.rows x) (F.cols x) = benchmark (-c) v F G := by
  rw [efficient_iff_gain hx,surplus_eq,benchmark]
  simp only [← add_mul,Pi.neg_apply,neg_add_eq_sub]
  have bound (s : S) (b : B) : (v b - c s) * x s b ≤ max (v b - c s) 0 := by
    rcases le_total (c s) (v b) with h|h
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr h) (hx s b).2).trans (le_max_left _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hx s b).1).trans (le_max_right _ _)
  rw [joint_eq_iff F G bound]
  exact ⟨fun h => funext fun s => funext (h s),fun e s b => congrFun (congrFun e s) b⟩

variable [LinearOrder S] [LinearOrder B]

omit [Fintype S] [Fintype B] in
/-- With distinct costs in decreasing order and distinct values in increasing order, every efficient trade rule is nondecreasing in both reports, including randomized tie decisions. -/
theorem Efficient.increasing (h : Efficient c v x) (hc : StrictAnti c) (hv : StrictMono v) :
    Increasing x := by
  constructor
  · intro b i j hij
    change x i b ≤ x j b
    rcases hij.eq_or_lt with rfl|lt
    · exact le_rfl
    by_cases keep : v b < c i
    · rw [h.keep i b keep]
      exact (h.feasible j b).1
    rw [h.sell j b ((hc lt).trans_le (le_of_not_gt keep))]
    exact (h.feasible i b).2
  intro s i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  by_cases keep : v i < c s
  · rw [h.keep s i keep]
    exact (h.feasible s j).1
  rw [h.sell s j ((le_of_not_gt keep).trans_lt (hv lt))]
  exact (h.feasible s i).2

/-- For independent finite types in strict cost and value order, any efficient bilateral rule priced by the discrete envelopes is dominant-strategy truthful, ex-post voluntary and earns its virtual surplus. -/
theorem efficient_prices (hc : StrictAnti c) (hv : StrictMono v) (h : Efficient c v x) :
    Truthful c v x x (sellerCharge c x) (buyerCharge v x) ∧
    Voluntary c v x x (sellerCharge c x) (buyerCharge v x) ∧
    revenue F G (sellerCharge c x) (buyerCharge v x) = net F G c v x := by
  obtain ⟨ht,hi,_⟩ := trade_incentives hc hv h.feasible (h.increasing hc hv)
  exact ⟨ht,hi,broker_identity F G c v x⟩

/-- For independent finite types in strict cost and value order, a fixed efficient rule permits Bayesian truth, interim participation and ex ante no subsidy exactly when its virtual surplus is nonnegative. -/
theorem efficient_funded_iff (hc : StrictAnti c) (hv : StrictMono v) (h : Efficient c v x) :
    Funded F G c v x ↔ 0 ≤ net F G c v x := by
  constructor
  · rintro ⟨_,p,q,ht,hi,hr⟩
    exact hr.trans (broker_bound F G ht hi)
  intro hr
  obtain ⟨ht,hi,e⟩ := efficient_prices F G hc hv h
  exact ⟨h.feasible,_,_,ht.bayesian F G,hi.participation F G,hr.trans e.ge⟩

/-- For independent finite types in strict cost and value order, a fixed efficient rule permits Bayesian truth, interim participation and statewise budget balance exactly when its virtual surplus is nonnegative. -/
theorem efficient_balanced_iff (hc : StrictAnti c) (hv : StrictMono v) (h : Efficient c v x) :
    Balanced F G c v x ↔ 0 ≤ net F G c v x :=
  (funded_iff_balanced F G).symm.trans (efficient_funded_iff F G hc hv h)

end
end Vohra.FiniteBargain
