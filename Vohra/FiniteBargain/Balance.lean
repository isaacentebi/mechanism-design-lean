module

public import Vohra.Exchange.Mechanism

@[expose] public section

/-! Introduction, page 3, and section 6.4.1. The farmer sells the
service of preventing damage and the railroad buys it. If the good
changes hands with probability x, the seller gives up and the buyer
receives exactly the same probability. Signed charges are paid to the
broker, so a bilateral transfer z has charges -z and z. -/

namespace Vohra.FiniteBargain
open Exchange Finset
noncomputable section

variable {S B : Type} [Fintype S] [Fintype B] (F : Law S) (G : Law B)
  (c : S → ℝ) (v : B → ℝ) (x p q : Sheet S B)

/-- Ex ante no subsidy, Bayesian truth and interim participation for a fixed trade rule. -/
def Funded : Prop :=
  Probability x ∧ ∃ p q, Bayesian F G c v x x p q ∧
    Participation F G c v x x p q ∧ 0 ≤ revenue F G p q

/-- One signed buyer-to-seller transfer per report pair, with no broker surplus or loss. -/
def Balanced : Prop :=
  Probability x ∧ ∃ z, Bayesian F G c v x x (-z) z ∧ Participation F G c v x x (-z) z

/-- Center the buyer's interim charge and add the seller's interim receipt. -/
def transfer (s : S) (b : B) :=
  F.cols q b - G.mean (F.cols q) - G.rows p s

/-- For independent finite laws, replacing signed charges by this bilateral transfer preserves each seller's interim receipt and rebates the expected broker revenue to every buyer type. -/
theorem transfer_means :
    G.rows (-(transfer F G p q)) = G.rows p ∧
    F.cols (transfer F G p q) = fun b => F.cols q b - revenue F G p q := by
  constructor
  · funext s
    change G.mean (fun b => -(F.cols q b - G.mean (F.cols q) - G.rows p s)) = G.rows p s
    let d := G.rows p s
    let y := F.cols q
    change G.mean (fun b => -(y b - G.mean y - d)) = d
    simp only [Law.mean,mul_neg,sum_neg_distrib,mul_sub,sum_sub_distrib,
      ← sum_mul,G.total,one_mul]
    ring
  funext b
  rw [revenue_eq]
  change F.mean (fun s => F.cols q b - G.mean (F.cols q) - G.rows p s) = _
  let d := F.cols q b - G.mean (F.cols q)
  let y := G.rows p
  have he : F.mean (fun s => d - y s) = d - F.mean y := by
    simp only [Law.mean,mul_sub,sum_sub_distrib,← sum_mul,F.total,one_mul]
  rw [he]
  unfold d y
  ring

variable {c v x p q}

/-- With independent finite private types and unrestricted charges, a Bayesian truthful interim-voluntary rule earning nonnegative expected revenue stays truthful and voluntary in expectation under the bilateral transfer. -/
theorem transfer_implements (h : Bayesian F G c v x x p q)
    (hi : Participation F G c v x x p q) (hr : 0 ≤ revenue F G p q) :
    Bayesian F G c v x x (-(transfer F G p q)) (transfer F G p q) ∧
    Participation F G c v x x (-(transfer F G p q)) (transfer F G p q) := by
  obtain ⟨hs,hb⟩ := transfer_means F G p q
  rw [Bayesian,Participation,hs,hb]
  refine ⟨⟨h.1,?_⟩,hi.1,?_⟩
  · intro b t
    linarith [h.2 b t]
  intro b
  linarith [hi.2 b]

/-- Every single bilateral transfer balances the budget for every report pair and in expectation under any finite independent laws. -/
theorem transfer_balances (z : Sheet S B) :
    (∀ s b, (-z) s b + z s b = 0) ∧ revenue F G (-z) z = 0 := by
  simp [revenue,Law.jointMean]

/-- For any fixed finite bilateral allocation with independent types and unrestricted real transfers, Bayesian truth and interim participation permit ex ante no subsidy exactly when they permit exact balance at every report pair. -/
theorem funded_iff_balanced :
    Funded F G c v x ↔ Balanced F G c v x := by
  constructor
  · rintro ⟨hx,p,q,h,hi,hr⟩
    exact ⟨hx,transfer F G p q,transfer_implements F G h hi hr⟩
  rintro ⟨hx,z,h,hi⟩
  exact ⟨hx,-z,z,h,hi,(transfer_balances F G z).2.ge⟩

end
end Vohra.FiniteBargain
