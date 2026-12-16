module

public import Vohra.AnonymousTies.Bounds

@[expose] public section

/-! A price of 2 with arbitrary winning probabilities in a high tie.
Payments are expectations over the lottery at a fixed pair of reports. -/

namespace Vohra.AnonymousTies
open Optimal Border DiscreteCases
open Optimal.Reserve (value)
noncomputable section

/-- Only high reports qualify, and bidder i wins a high tie with chance d i. -/
def sell (d : Bool → ℝ) : Rule Bool Bool :=
  fun r i => if r i then (if r (!i) then d i else 1) else 0

/-- The winner pays 2 and a loser pays nothing. -/
def fee (d : Bool → ℝ) : Rule Bool Bool := fun r i => 2 * sell d r i

/-- Bidder k wins a high tie for sure. -/
def favor (k : Bool) (i : Bool) : ℝ := if i = k then 1 else 0

/-- Each bidder has a one-half chance in a high tie. -/
def splitTie (_ : Bool) : ℝ := 1/2

/-- A low report gets nothing and pays zero, while a high report wins with chance (1 + d i)/2
and pays 1 + d i in expectation against a fair rival. -/
theorem posted_interim (d : Bool → ℝ) (i : Bool) :
    fair.interim (sell d) i = vector 0 ((1 + d i)/2) ∧
    fair.interim (fee d) i = vector 0 (1 + d i) := by
  constructor <;> funext t <;> rw [interim_average] <;> cases t <;>
    norm_num [vector, fee, sell] <;> ring

/-- With two independent fair reports the sole high bidders contribute 1 in total and high ties
contribute half the sum of the two tie probabilities to expected revenue. -/
theorem posted_revenue (d : Bool → ℝ) :
    fair.expected (fee d) = 1 + (d true + d false)/2 := by
  simp only [Prior.expected_eq, fun i => (posted_interim d i).2]
  norm_num [Fintype.sum_bool, fair, half, vector]
  ring

/-- Any nonnegative high-tie chances totaling at most one give a feasible price-2 auction with
truthful participation against every rival report and hence also in expectation. -/
theorem posted_valid {d : Bool → ℝ} (hn : ∀ i, 0 ≤ d i) (hs : d true + d false ≤ 1) :
    Feasible (sell d) ∧ Dominant value (sell d) (fee d) ∧ ExPostIR value (sell d) (fee d) ∧
    BIC fair value (sell d) (fee d) ∧ InterimIR fair value (sell d) (fee d) := by
  have feasible : Feasible (sell d) := by
    constructor
    · intro r i
      unfold sell
      split_ifs <;> simp [hn]
    intro r
    cases h : r true <;> cases k : r false <;>
      norm_num [Fintype.sum_bool, sell, h, k, hs]
  have dom : Dominant value (sell d) (fee d) := by
    intro i r t s
    cases t <;> cases s <;> cases h : r (!i) <;>
      norm_num [IC.table, linear, offers, fee, sell, value, h]
    linarith [hn i]
  have ir : ExPostIR value (sell d) (fee d) := by
    intro i r t
    cases t <;> norm_num [IC.table, linear, offers, fee, sell, value]
  exact ⟨feasible, dom, ir, dom.bic fair, ir.interim fair⟩

/-- Equal high-tie probabilities make both the allocation and the charge invariant under every
permutation of the two bidder names. -/
theorem posted_anonymous {d : Bool → ℝ} (h : d true = d false) :
    Anonymous (sell d) ∧ Anonymous (fee d) := by
  have same (i j : Bool) : d i = d j := by cases i <;> cases j <;> simp [h]
  have anon : Anonymous (sell d) := by
    intro e
    funext r i
    have other : e (!(e.symm i)) = !i := by
      apply Bool.eq_not_of_ne
      intro he
      exact Bool.not_ne_self _ (e.injective (he.trans (e.apply_symm_apply i).symm))
    simp only [relabel, sell, Function.comp_apply, e.apply_symm_apply, other, same (e.symm i) i]
  refine ⟨anon, fun e => ?_⟩
  funext r i
  exact congrArg (fun z : ℝ => 2 * z) (congrFun (congrFun (anon e) r) i)

/-- Whenever a high tie is always sold at 2, the price-2 auction earns 3/2 and maximizes revenue
among all feasible Bayesian truthful lotteries with interim participation and unrestricted charges. -/
theorem posted_optimal {d : Bool → ℝ} (hn : ∀ i, 0 ≤ d i) (hs : d true + d false = 1) :
    OptimalAuction fair value (sell d) (fee d) ∧ fair.expected (fee d) = 3/2 := by
  obtain ⟨hf, dom, ir, bic, hr⟩ := posted_valid hn hs.le
  have rev : fair.expected (fee d) = 3/2 := by norm_num [posted_revenue, hs]
  obtain ⟨best, revenue⟩ := fair_optimal (d := 0) le_rfl (by norm_num)
  refine ⟨⟨hf, dom, ir, bic, hr, ?_⟩, rev⟩
  intro y z hy hz hzr
  exact (best.2.2.2.2.2 y z hy hz hzr).trans_eq (revenue.trans rev.symm)

/-- Favoring either named bidder in a high tie gives a deterministic optimum of 3/2 with unequal
interim chances and charges and with an allocation that depends on names. -/
theorem named_optimal (k : Bool) :
    Deterministic (sell (favor k)) ∧ ¬Anonymous (sell (favor k)) ∧
    ¬EqualInterim (sell (favor k)) ∧ ¬EqualInterim (fee (favor k)) ∧
    OptimalAuction fair value (sell (favor k)) (fee (favor k)) ∧
    fair.expected (fee (favor k)) = 3/2 := by
  have diff : ¬EqualInterim (sell (favor k)) := by
    intro h
    have eq := congrFun h true
    rw [(posted_interim _ _).1, (posted_interim _ _).1] at eq
    cases k <;> norm_num [vector, favor] at eq
  refine ⟨?_, fun h => diff (anonymous_interim h), diff, ?_, posted_optimal ?_ ?_⟩
  · intro r i
    unfold sell favor
    split_ifs <;> simp
  · intro h
    have eq := congrFun h true
    rw [(posted_interim _ _).2, (posted_interim _ _).2] at eq
    cases k <;> norm_num [vector, favor] at eq
  · intro i
    unfold favor
    split <;> norm_num
  · cases k <;> norm_num [favor]

/-- Selling to the sole high bidder for 2 and withholding on ties attains the deterministic
anonymous bound of 1 with truthful participation even against each fixed rival report. -/
theorem withholding_sharp :
    Deterministic (sell 0) ∧ Anonymous (sell 0) ∧ Anonymous (fee 0) ∧ Feasible (sell 0) ∧
    Dominant value (sell 0) (fee 0) ∧ ExPostIR value (sell 0) (fee 0) ∧
    BIC fair value (sell 0) (fee 0) ∧ InterimIR fair value (sell 0) (fee 0) ∧
    fair.expected (fee 0) = 1 := by
  obtain ⟨ax, ap⟩ := posted_anonymous (d := 0) rfl
  obtain ⟨hf, dom, ir, bic, hr⟩ := posted_valid (d := 0) (fun _ => le_rfl) (by norm_num)
  refine ⟨?_, ax, ap, hf, dom, ir, bic, hr, by norm_num [posted_revenue]⟩
  intro r i
  unfold sell
  split_ifs <;> simp

/-- A fair draw in a high tie makes both chances and charges anonymous and restores the full
Bayesian revenue maximum of 3/2 while making truth and participation optimal at every profile. -/
theorem split_optimal :
    Anonymous (sell splitTie) ∧ Anonymous (fee splitTie) ∧ ¬Deterministic (sell splitTie) ∧
    OptimalAuction fair value (sell splitTie) (fee splitTie) ∧ fair.expected (fee splitTie) = 3/2 := by
  obtain ⟨ax, ap⟩ := posted_anonymous (d := splitTie) rfl
  refine ⟨ax, ap, ?_, posted_optimal (by intro i; norm_num [splitTie]) (by norm_num [splitTie])⟩
  intro h
  have := h (fun _ => true) true
  norm_num [sell, splitTie] at this

/-- At every profile a fair high tie gives the average winning chance and charge obtained by
giving the two bidders priority in turn. -/
theorem split_mixture (r : Bool → Bool) (i : Bool) :
    sell splitTie r i = (sell (favor true) r i + sell (favor false) r i) / 2 ∧
    fee splitTie r i = (fee (favor true) r i + fee (favor false) r i) / 2 := by
  cases i <;> cases h : r true <;> cases k : r false <;>
    norm_num [fee, sell, splitTie, favor, h, k]

/-- Every deterministic anonymous allocation with interim participation loses at least 1/2 in
expected revenue to either named optimum, and withholding just on ties loses exactly 1/2. -/
theorem sharp_gap (k : Bool) {x p : Rule Bool Bool} (hf : Feasible x) (hd : Deterministic x)
    (ha : Anonymous x) (hr : InterimIR fair value x p) :
    fair.expected p + 1/2 ≤ fair.expected (fee (favor k)) ∧
    fair.expected (fee 0) + 1/2 = fair.expected (fee (favor k)) ∧
    fair.expected (fee splitTie) = fair.expected (fee (favor k)) := by
  rw [(named_optimal k).2.2.2.2.2, split_optimal.2.2.2.2, posted_revenue]
  norm_num
  linarith [anonymous_bound hf hd ha hr]

end
end Vohra.AnonymousTies
