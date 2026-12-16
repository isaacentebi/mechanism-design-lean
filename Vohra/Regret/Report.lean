module

public import Vohra.Regret.Decision
public import Vohra.Regret.CriticalCase
public import Vohra.Regret.MarketWitness

@[expose] public section

/-! Chapters 4 and 5. The displayed profile is the start of the cycle.
The supplied price check and the search over all prices are distinct. -/

namespace Vohra.Regret.Full
open Profiles Function
variable {m n k : ℕ} (M : Market m n k)

/-- The report on the submitted mechanism selects a most profitable
unilateral change when one exists. -/
def grade (p : Charges m n) : Report m n k :=
  ⟨worstProfile M p,refusal M p,inefficient M⟩

/-- For rational private values and charges on complete finite profiles,
the report passes exactly when truth weakly dominates, no truthful type
prefers the zero outside option and the allocation maximizes total value
among the listed outcomes at every profile. -/
theorem grade_correct (p : Charges m n) :
    (grade M p).passes = true ↔ IC.DSIC M.realValue M.give (realCharges p) ∧
      Participates M (realCharges p) ∧ Efficiency.Efficient M.realValue M.give := by
  simp [grade, Report.passes, worstProfile_iff, refusal_iff, inefficient_iff,and_assoc]

/-- Search over all prices keeping the allocation fixed. -/
def assess : Option (Fin m × Profile m n × Cycle n × ℚ) :=
  match criticalCase M with
  | none => none
  | some (i,r,a) =>
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt (r i).isLt).ne'⟩
    let c := certificate (M.input i r) a
    some (i, update r i c.start, c, a.limit)

/-- In a finite rational private-value market, no displayed cycle is
equivalent to existence of real charges making truth weakly dominant
with value less charge as payoff. -/
theorem assess_none_iff :
    assess M = none ↔ ∃ p, IC.DSIC M.realValue M.give p := by
  rw [← zero_iff,← criticalCase_none_iff]
  unfold assess
  cases criticalCase M with
  | none => simp
  | some w => obtain ⟨i,r,a⟩ := w; simp

/-- Without a cycle, reading the stored price table at zero tolerance
gives the highest truthful charges leaving each type nonnegative payoff
at every report profile of this finite rational private-value market. -/
theorem assessed_prices (h : assess M = none) :
    readPrices (store M 0) = highest M ∧
    IsGreatest {p | IC.DSIC M.realValue M.give p ∧ Participates M p}
      (realCharges (readPrices (store M 0))) := by
  have ho := obstruction_none_iff_dsic.mpr ((assess_none_iff M).mp h)
  rw [read_store,pay_zero M ho]
  exact ⟨rfl,highest_greatest ho⟩

variable {i : Fin m} {r : Profile m n} {c : Cycle n} {e : ℚ}

/-- In a finite rational private-value market, a reported cycle fixes the
other reports and forces the least possible worst gain for the whole market,
with every move earning that amount at every optimal price vector. -/
theorem assess_some (h : assess M = some (i,r,c,e)) :
    r i = c.start ∧ e = limit M ∧ Sharp (M.input i r) c e := by
  unfold assess at h
  cases hcase : criticalCase M with
  | none => simp [hcase] at h
  | some w =>
    obtain ⟨j,q,a⟩ := w
    obtain ⟨rfl,he,hp⟩ := criticalCase_some_spec M hcase
    simp only [hcase,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt (q j).isLt).ne'⟩
    rw [update_self,Market.input_update]
    exact ⟨rfl,he,sharp _ hp⟩


/-- For every rational charge schedule in a finite private-value market
whose allocation fails the cycle test, the listed cycle contains a
specific report that strictly increases the named bidder's payoff. -/
theorem assess_lie (h : assess M = some (i,r,c,e)) (p : Charges m n) :
    ∃ b, Checker.findLie (M.input i r) (Profiles.schedule p i r) c.moves = some b ∧
      b ∈ c.moves ∧
      M.value i b.1 (M.give (update r i b.1)) - p i (update r i b.1) <
      M.value i b.1 (M.give (update r i b.2)) - p i (update r i b.2) := by
  obtain ⟨b,hb,hm,hg⟩ := (assess_some M h).2.2.1.2.2.2.2 (Profiles.schedule p i r)
  exact ⟨b,hb,hm,sub_pos.mp hg⟩

/-- After a finite rational market fails the cycle test, the suggested
prices are the highest real charges keeping honest payoffs nonnegative
and all unilateral gains at most the reported bound, and one displayed
deviation attains that bound. -/
theorem assess_best (h : assess M = some (i,r,c,e)) :
    let p := readPrices (store M e)
    IsGreatest {q | Within M e q ∧ Participates M q} (realCharges p) ∧
    ∃ j q t, worstProfile M p = some (j,q,t) ∧ payoff M p j q t - payoff M p j q (q j) = e := by
  obtain ⟨_,heq,_,hp,_⟩ := assess_some M h
  subst e
  dsimp only
  constructor
  · rw [read_store]
    exact optimal M
  have he := largest_exact M
  dsimp only at he
  cases hc : worstProfile M (readPrices (store M (limit M))) with
  | none =>
    rw [hc] at he
    exact (hp.ne he).elim
  | some a =>
    obtain ⟨j,q,t⟩ := a
    rw [hc] at he
    exact ⟨j,q,t,rfl,he⟩

end Vohra.Regret.Full
