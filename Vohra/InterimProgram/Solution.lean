module

public import Vohra.InterimProgram.Anonymous
public import Vohra.InterimProgram.Dummy
public import Vohra.AuctionExistence.Representative
public import Vohra.PriceTree.Interim

@[expose] public section

/-! Section 6.1. The representative bidder's program has an allocation-only
objective. Solving this program gives an actual anonymous mechanism. -/

namespace Vohra.InterimProgram
open IC Network SymmetryLaw AuctionExistence
open scoped Classical
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type} [Fintype I] [DecidableEq I] [Fintype T]
  {K : Set (I → A)} [Fintype K] {D : Lottery T} {v : T → A → ℝ}
  {x : AuctionExistence.Plan T K → ℝ}

def candidate (D : Lottery T) (v : T → A → ℝ) (x : AuctionExistence.Plan T K → ℝ) :=
  0 ≤ x ∧ (∑ a, x a) = 1 ∧ NoNegative (arc (representative D v x))

def perBidder (D : Lottery T) (v : T → A → ℝ) (x : AuctionExistence.Plan T K → ℝ) :=
  D.expect (bill (representative D v x))

/-- For finite bidders, types and feasible allocations with identical independent draws,
quasilinear private values and a uniform shuffle of bidder roles, one lottery over allocation
rules allows truthful voluntary interim prices exactly when its weights are probabilities
and the average gross table has no negative cycle. -/
theorem candidate_iff (D : Lottery T) (v : T → A → ℝ) (x : AuctionExistence.Plan T K → ℝ) :
    candidate D v x ↔ ∃ p, OAP K D v x p := by
  constructor
  · rintro ⟨hn,ht,hc⟩
    obtain ⟨hp,hi⟩ := (greatest hc).1
    exact ⟨_,hn,ht,hp,hi⟩
  · rintro ⟨p,hp⟩
    exact ⟨hp.nonneg,hp.total,(rochet _).mp ⟨p,hp.truthful⟩⟩

/-- For a fixed allocation lottery in the finite representative-bidder program with
common independent draws, private values and unrestricted payments, the highest
shortest-path bills attain the maximum expected charge under Bayesian truth and interim
participation at zero. -/
theorem price_out (h : candidate D v x) :
    OAP K D v x (bill (representative D v x)) ∧
    ∀ q, OAP K D v x q → D.expect q ≤ perBidder D v x := by
  obtain ⟨⟨hp,hi⟩,le⟩ := greatest h.2.2
  refine ⟨⟨h.1,h.2.1,hp,hi⟩,fun q hq => ?_⟩
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (le ⟨hq.truthful,hq.voluntary⟩ (D.draw s)) (D.pos s).le

/-- For nonnegative private values under identical independent finite draws, every
finite probability mixture passing the representative cycle test has a shortest-path tree
from a free zero-value dummy whose distances give the highest interim bills, and its
selected indifferences determine the whole schedule once the dummy charge is fixed. -/
theorem tree_prices (h : candidate D v x) (hv : ∀ t a, 0 ≤ v t a) :
    let U := representative D v x
    let V := OutsideReport.extend U 0
    ∃ E L, PriceTree.Tree (arc V) none E L ∧
      bill U = PriceTree.charge V none ∘ some ∧
      (∀ q : Option T → ℝ, q none = 0 →
        (q = PriceTree.charge V none ↔
          ∀ i j, E i j → V j i - q i = V j j - q j)) := by
  intro U V
  have hn : ∀ t s, 0 ≤ U t s := by
    intro t s
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (Finset.sum_nonneg (fun r _ =>
      mul_nonneg ((D.iid I).prob_pos r).le (hv _ _))) (h.1 a)
  have he := (OutsideReport.feasible_iff hn).mp ⟨_,(greatest h.2.2).1⟩
  have hc : NoNegative (arc V) := (rochet _).mp ⟨he.choose,he.choose_spec.2⟩
  obtain ⟨E,L,tree,_⟩ := PriceTree.exists_tree hc none
  exact ⟨E,L,tree,dummy_bills he,fun _ hz => tree.charges_iff hc hz⟩

variable [Nonempty I]

/-- With nonempty finite bidders and finite types, common independent draws, private
values and symmetric finite feasibility, a revenue target per bidder is attainable under
Bayesian truth and interim participation at zero exactly when some probabilities on whole
allocation rules pass one averaged cycle test and meet it at shortest-path prices. -/
theorem per_bidder_iff (hs : Symmetric K) (D : Lottery T) (v : T → A → ℝ) (b : ℝ) :
    (∃ M, Admissible K D v M ∧ b ≤ revenue D M / Fintype.card I) ↔
      ∃ x : AuctionExistence.Plan T K → ℝ, candidate D v x ∧ b ≤ perBidder D v x := by
  constructor
  · rintro ⟨M,ok,hb⟩
    obtain ⟨x,p,hp,e⟩ := (oap_iff hs D v _).mp ⟨M,ok,rfl⟩
    have hc := (candidate_iff D v x).mpr ⟨_,hp⟩
    exact ⟨x,hc,hb.trans (e.symm.le.trans ((price_out hc).2 p hp))⟩
  · rintro ⟨x,h,hb⟩
    obtain ⟨M,ok,e⟩ := (oap_iff hs D v (perBidder D v x)).mpr
      ⟨_,_,(price_out h).1,rfl⟩
    exact ⟨M,ok,hb.trans_eq e.symm⟩

/-- With nonempty finite bidders and types, common independent draws, quasilinear private
values and nonempty symmetric finite feasibility, the price-free program attains its maximum
and the resulting shortest-path bills implement an anonymous optimum against all Bayesian
truthful finite lotteries with interim participation and unrestricted real transfers. -/
theorem solved (hs : Symmetric K) (hne : K.Nonempty) (D : Lottery T) (v : T → A → ℝ) :
    ∃ (x : AuctionExistence.Plan T K → ℝ) (M : Mechanism I T A), candidate D v x ∧
      (∀ y : AuctionExistence.Plan T K → ℝ, candidate D v y → perBidder D v y ≤ perBidder D v x) ∧
      Anonymous M ∧ Best K D v M ∧
      (∀ s r i, (M.draw s r i).2 = bill (representative D v x) (r i)) ∧
      revenue D M = (Fintype.card I : ℝ) * perBidder D v x := by
  obtain ⟨x,p,_,hx,top,_⟩ := oap_optimum hs hne D v
  have hc := (candidate_iff D v x).mpr ⟨p,hx⟩
  obtain ⟨h,le⟩ := price_out hc
  obtain ⟨M,anon,hm,hprice,he⟩ := from_oap hs h
  have bound (y : AuctionExistence.Plan T K → ℝ) (hy : candidate D v y) :
      perBidder D v y ≤ perBidder D v x :=
    (top y _ (price_out hy).1).trans (le p hx)
  refine ⟨x,M,hc,bound,anon,⟨hm,?_⟩,hprice,he⟩
  intro N hn
  obtain ⟨y,hy,hb⟩ := (per_bidder_iff hs D v _).mp ⟨N,hn,le_rfl⟩
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [he, mul_comm]
  exact (div_le_iff₀ pos).mp (hb.trans (bound y hy))

end
end Vohra.InterimProgram
