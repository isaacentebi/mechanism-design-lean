module

public import Vohra.Regret.Report

@[expose] public section

/-! The cycle-length guarantee is about the moves actually returned
by the executable's two decision functions, including the choice of
the opposing reports held fixed in the market case. -/

namespace Vohra.Certificates
open Regret Profiles Function
attribute [local instance] Network.complete
variable {n m k : ℕ} {M : Market m n k} {i : Fin m} {r : Profile m n}
  {c : Regret.Cycle n} {e : ℚ}

/-- This nonempty cycle visits each type only once before returning
and uses the fewest moves possible for its stated average gain. -/
def Shortest (U : Checker.Input n) (c : Regret.Cycle n) (e : ℚ) : Prop :=
  ∃ w : Network.Route c.start c.start, Floyd.reports w = c.moves ∧
    0 < w.length ∧ w.length ≤ n ∧ w.vertices.dropLast.Nodup ∧
    Network.cost (IC.arc (Checker.realTable U)) w = -(w.length : ℝ) * e ∧
    ∀ (j : Fin n) (d : Network.Route j j), 0 < d.length →
      Network.cost (IC.arc (Checker.realTable U)) d = -(d.length : ℝ) * e →
      w.length ≤ d.length

/-- On any finite rational table that fails the price test, the listed
cycle is simple and has the fewest moves among cycles with the displayed
average gain in value minus charge. -/
theorem single {U : Checker.Input n} {b : Result n} (h : Regret.assess U = .cycle c b) :
    Shortest U c b.limit := by
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt c.start.isLt).ne'⟩
  unfold Regret.assess at h
  cases hs : Checker.solveWithHighest U with
  | payments p q => simp [hs] at h
  | cycle j ms w =>
    simp [hs] at h
    obtain ⟨rfl,rfl⟩ := h
    exact certificate_shortest U

/-- For a failed price test on a full rational private-value market, the
listed cycle is simple and shortest among cycles with that average gain
for the selected bidder and fixed opposing reports. -/
theorem market (h : Full.assess M = some (i,r,c,e)) :
    Shortest (M.input i r) c e := by
  unfold Full.assess at h
  cases hs : Full.criticalCase M with
  | none => simp [hs] at h
  | some w =>
    obtain ⟨j,q,a⟩ := w
    obtain ⟨rfl,_,_⟩ := Full.criticalCase_some_spec M hs
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt (q j).isLt).ne'⟩
    simp only [hs,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rw [Market.input_update]
    exact certificate_shortest _

/-- For any supplied rational charges on a failed finite private-value
market, the displayed profitable move belongs to the cycle and strictly
improves the named buyer’s value less charge at its own true profile. -/
theorem lie (h : Full.assess M = some (i,r,c,e)) (p : Charges m n) :
    ∃ b, Checker.findLie (M.input i r) (Profiles.schedule p i r) c.moves = some b ∧
      b ∈ c.moves ∧
      payoff M p i (update r i b.1) ((update r i b.1) i) < payoff M p i (update r i b.1) b.2 := by
  obtain ⟨b,hb,hm,hg⟩ := Full.assess_lie M h p
  exact ⟨b,hb,hm,by simpa only [payoff,update_self,update_idem] using hg⟩

end Vohra.Certificates
