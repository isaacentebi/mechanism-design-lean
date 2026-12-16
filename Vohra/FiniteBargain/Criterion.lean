module

public import Vohra.FiniteBargain.Balance

@[expose] public section

/-! Section 6.4.1 fixes a common probability of sale and purchase.
Only the interim probabilities enter incentives under independence.
This lets the broker program price the given allocation itself. -/

namespace Vohra.FiniteBargain
open Exchange Optimal
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] [LinearOrder S] [LinearOrder B]
  (F : Law S) (G : Law B) (c : S → ℝ) (v : B → ℝ) (x : Sheet S B)

/-- Expected virtual buyer value less expected virtual seller cost on the given allocation. -/
def net := virtualGain F G c v (G.rows x) (F.cols x)

/-- Under independent finite laws, the virtual surplus of a trade rule is its joint mean of trade probability times virtual buyer value less virtual seller cost. -/
theorem net_eq :
    net F G c v x = F.jointMean G
      (fun s b => (virtual F.mass (-c) s + virtual G.mass v b) * x s b) := by
  rw [net,virtualGain,surplus_eq]
  simp only [add_mul]

variable {c v x}

/-- For a fixed finite trade rule and independent full-support types ordered by falling cost and rising value, a revenue floor is attainable with Bayesian truth and interim participation exactly when both interim trade schedules are nondecreasing and virtual surplus covers the floor. -/
theorem revenue_iff (hc : StrictAnti c) (hv : StrictMono v) (hx : Probability x) (R : ℝ) :
    (∃ p q, Bayesian F G c v x x p q ∧ Participation F G c v x x p q ∧ R ≤ revenue F G p q) ↔
      Monotone (G.rows x) ∧ Monotone (F.cols x) ∧ R ≤ net F G c v x := by
  constructor
  · rintro ⟨p,q,h,hi,hr⟩
    obtain ⟨hs,hb⟩ := interim_monotone F G hc hv h
    exact ⟨hs,hb,hr.trans (broker_bound F G h hi)⟩
  rintro ⟨hs,hb,hr⟩
  have sched := (schedule_iff F G).mpr ⟨hs,hb,x,hx,rfl,rfl⟩
  obtain ⟨y,p,q,_,es,eb,h,hi,rev⟩ := (broker_program F G hc hv R).mpr ⟨sched,hr⟩
  rw [Bayesian,es,eb] at h
  rw [Participation,es,eb] at hi
  exact ⟨p,q,h,hi,rev⟩

/-- On a fixed bilateral rule with independent finite types in strict cost and value order, ex ante no subsidy under Bayesian truth and interim participation is equivalent to monotone interim trade and nonnegative virtual surplus. -/
theorem funded_iff (hc : StrictAnti c) (hv : StrictMono v) (hx : Probability x) :
    Funded F G c v x ↔ Monotone (G.rows x) ∧ Monotone (F.cols x) ∧ 0 ≤ net F G c v x :=
  (and_iff_right hx).trans (revenue_iff F G hc hv hx 0)

/-- For a fixed bilateral rule with independent finite types in strict cost and value order, monotone interim trade and nonnegative virtual surplus exactly characterize Bayesian truthful, interim-voluntary trade balanced at each report pair. -/
theorem balanced_iff (hc : StrictAnti c) (hv : StrictMono v) (hx : Probability x) :
    Balanced F G c v x ↔ Monotone (G.rows x) ∧ Monotone (F.cols x) ∧ 0 ≤ net F G c v x :=
  (funded_iff_balanced F G).symm.trans (funded_iff F G hc hv hx)

end
end Vohra.FiniteBargain
