module

public import Vohra.Exchange.Feasibility

@[expose] public section

/-! Charges p to the seller and q to the buyer are signed amounts paid to the
broker, so the seller receives -p. The seller's outside option is keeping the
good. Her utility relative to it is minus cost times surrender probability
minus p. Seller reports are ordered by increasing negative cost. -/

namespace Vohra.Exchange
open Finset Optimal IC
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] (F : Law S) (G : Law B)
  (c : S → ℝ) (v : B → ℝ) (x y p q : Sheet S B)

def Bayesian : Prop :=
  Honest (table (linear (-c)) (G.rows x)) (G.rows p) ∧
  Honest (table (linear v) (F.cols y)) (F.cols q)

def Participation : Prop :=
  IR (table (linear (-c)) (G.rows x)) (G.rows p) ∧
  IR (table (linear v) (F.cols y)) (F.cols q)

def Truthful : Prop :=
  (∀ b, Honest (table (linear (-c)) (fun s => x s b)) (fun s => p s b)) ∧
  (∀ s, Honest (table (linear v) (y s)) (q s))

def Voluntary : Prop :=
  (∀ b, IR (table (linear (-c)) (fun s => x s b)) (fun s => p s b)) ∧
  (∀ s, IR (table (linear v) (y s)) (q s))

def revenue := F.jointMean G (fun s b => p s b + q s b)

omit [Fintype S] in
theorem seller_payoff (s t : S) :
    (∑ b, G.mass b * (-p t b - c s * x t b)) =
      -c s * G.rows x t - G.rows p t := by
  simp only [Law.rows, Law.mean, mul_sub, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by ring

omit [Fintype B] in
theorem buyer_payoff (b t : B) :
    (∑ s, F.mass s * (v b * y s t - q s t)) =
      v b * F.cols y t - F.cols q t := by
  simp only [Law.cols, Law.mean, mul_sub, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- Under independent finite private costs and values with quasilinear payoffs, interim truthfulness means that each side's actual expected payoff from any report is bounded by the payoff from reporting truthfully. -/
theorem bayesian_iff :
    Bayesian F G c v x y p q ↔
    (∀ s t, (∑ b, G.mass b * (-p t b - c s * x t b)) ≤
             ∑ b, G.mass b * (-p s b - c s * x s b)) ∧
    (∀ b t, (∑ s, F.mass s * (v b * y s t - q s t)) ≤
             ∑ s, F.mass s * (v b * y s b - q s b)) := by
  simp only [Bayesian, Honest, table, linear, Pi.neg_apply, seller_payoff, buyer_payoff]

/-- With independent finite private types and quasilinear payoffs, interim participation means that each seller type weakly prefers participation to keeping the good and each buyer type weakly prefers it to staying out. -/
theorem participation_iff :
    Participation F G c v x y p q ↔
    (∀ s, 0 ≤ ∑ b, G.mass b * (-p s b - c s * x s b)) ∧
    (∀ b, 0 ≤ ∑ s, F.mass s * (v b * y s b - q s b)) := by
  simp only [Participation, IR, table, linear, Pi.neg_apply, seller_payoff, buyer_payoff]

/-- For independent finite seller and buyer types, expected revenue from any two charge rules equals
the sum of the seller’s and buyer’s expected interim charges. -/
theorem revenue_eq : revenue F G p q = F.mean (G.rows p) + G.mean (F.cols q) := by
  rw [F.mean_rows, F.mean_cols]
  simp only [revenue, Law.jointMean, mul_add, sum_add_distrib]

variable {c v x y p q}

theorem Truthful.bayesian (h : Truthful c v x y p q) : Bayesian F G c v x y p q := by
  rw [bayesian_iff]
  constructor
  · intro s t
    apply sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (G.pos b).le
    have e := h.1 b s t
    simp only [table, linear, Pi.neg_apply] at e
    linarith
  · exact fun b t => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h.2 s b t) (F.pos s).le

theorem Voluntary.participation (h : Voluntary c v x y p q) : Participation F G c v x y p q := by
  rw [participation_iff]
  constructor
  · intro s
    apply sum_nonneg
    intro b _
    apply mul_nonneg (G.pos b).le
    have e := h.1 b s
    simp only [table, linear, Pi.neg_apply] at e
    linarith
  · exact fun b => sum_nonneg fun s _ => mul_nonneg (F.pos s).le (h.2 s b)

def surplus (u : S → ℝ) (w : B → ℝ) (a : S → ℝ) (d : B → ℝ) :=
  (∑ s, F.mass s * u s * a s) + ∑ b, G.mass b * w b * d b

/-- For independent finite seller and buyer types, computing expected total score with each party’s
interim quantities gives the same result as averaging the sum of scores times quantities over
profiles. -/
theorem surplus_eq (u : S → ℝ) (w : B → ℝ) (x y : Sheet S B) :
    surplus F G u w (G.rows x) (F.cols y) =
      F.jointMean G (fun s b => u s * x s b + w b * y s b) := by
  simp only [surplus, Law.rows, Law.cols, Law.mean, Law.jointMean, mul_sum, mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring

variable [LinearOrder S] [LinearOrder B]

def virtualGain (c : S → ℝ) (v : B → ℝ) :=
  surplus F G (virtual F.mass (-c)) (virtual G.mass v)

/-- For finite reports ordered by decreasing cost and increasing value, with strict changes in both and independent full-support laws, truthful interim trade probabilities rise as costs fall and values rise. -/
theorem interim_monotone (hc : StrictAnti c) (hv : StrictMono v)
    (h : Bayesian F G c v x y p q) : Monotone (G.rows x) ∧ Monotone (F.cols y) :=
  ⟨h.1.monotone (linear_dd hc.neg), h.2.monotone (linear_dd hv)⟩

/-- With independent full-support laws on finite ordered private types, signed charges and zero outside utility, Bayesian truthfulness and interim participation bound expected broker revenue by the virtual surplus of actual surrender and receipt probabilities. -/
theorem broker_bound (h : Bayesian F G c v x y p q) (hr : Participation F G c v x y p q) :
    revenue F G p q ≤ virtualGain F G c v (G.rows x) (F.cols y) := by
  rw [revenue_eq]
  exact add_le_add (virtual_upper F.pos h.1 hr.1) (virtual_upper G.pos h.2 hr.2)

variable {a : S → ℝ} {d : B → ℝ}

/-- For one seller and one buyer with independent full-support finite private types, strictly
decreasing costs and strictly increasing values in report order and risk-neutral quasilinear
payoffs, any feasible interim trade probabilities for one object without disposal that never fall
with own report admit charges based only on each party’s report that yield Bayesian truthfulness,
interim participation relative to no trade and expected revenue equal to virtual gains from trade. -/
theorem implement_trade (hc : StrictAnti c) (hv : StrictMono v) (h : Schedule F G a d) :
    ∃ x : Sheet S B, let p : Sheet S B := fun s _ => price (-c) a s
                     let q : Sheet S B := fun _ b => price v d b
                     Probability x ∧ G.rows x = a ∧ F.cols x = d ∧
                     Bayesian F G c v x x p q ∧ Participation F G c v x x p q ∧
                     revenue F G p q = virtualGain F G c v a d := by
  obtain ⟨ha, hd, x, hx, e, k⟩ := (schedule_iff F G).mp h
  refine ⟨x, ?_⟩
  intro p q
  have ep : G.rows p = price (-c) a := funext fun _ => G.mean_const _
  have eq : F.cols q = price v d := funext fun _ => F.mean_const _
  refine ⟨hx, e, k, ?_, ?_, ?_⟩
  · rw [Bayesian, e, k, ep, eq]
    exact ⟨price_IC hc.neg ha, price_IC hv hd⟩
  · rw [Participation, e, k, ep, eq]
    exact ⟨price_IR hc.neg fun s => (h.2.2.1.1 s).1, price_IR hv fun b => (h.2.2.1.2 b).1⟩
  · rw [revenue_eq, ep, eq, Law.mean, Law.mean, virtual_identity F.pos, virtual_identity G.pos]
    rfl

/-- For one seller and one buyer with independent full-support finite private types, strictly
decreasing costs and strictly increasing values in report order and risk-neutral quasilinear
payoffs, a broker with unrestricted transfers can achieve given interim trade probabilities and a
revenue target under Bayesian truthfulness and interim participation relative to no trade exactly
when the probabilities are feasible for one object without disposal, never fall with own report
and yield expected virtual value minus expected virtual cost at least as large as the target. -/
theorem broker_program (hc : StrictAnti c) (hv : StrictMono v) (R : ℝ) :
    (∃ x p q, Probability x ∧ G.rows x = a ∧ F.cols x = d ∧
      Bayesian F G c v x x p q ∧ Participation F G c v x x p q ∧ R ≤ revenue F G p q) ↔
      Schedule F G a d ∧ R ≤ virtualGain F G c v a d := by
  constructor
  · rintro ⟨x, p, q, hx, rfl, rfl, h, hr, hR⟩
    obtain ⟨ha, hd⟩ := interim_monotone F G hc hv h
    exact ⟨(schedule_iff F G).mpr ⟨ha, hd, x, hx, rfl, rfl⟩, hR.trans (broker_bound F G h hr)⟩
  · rintro ⟨h, bound⟩
    obtain ⟨x, hx, e, k, hp, hr, eq⟩ := implement_trade F G hc hv h
    exact ⟨x, _, _, hx, e, k, hp, hr, bound.trans_eq eq.symm⟩

end
end Vohra.Exchange
