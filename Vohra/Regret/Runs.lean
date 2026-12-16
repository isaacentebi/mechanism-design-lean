module

public import Vohra.Regret.Report
public import Vohra.Regret.Six
public import Vohra.Boundary.Witness
public import Vohra.Examples
public import Vohra.BudgetLimit.Witness

@[expose] public section

/-! Exact answers for the supplied tables, evaluated inside Lean's kernel.
On success the lists are the ordinary and greatest voluntary charges.
On failure read moves, total cost, least unavoidable gain, best charges
with nonnegative truthful payoffs and one maximizing deviation. -/

namespace Vohra.Regret
open Examples IC Checker

def summary {n : ℕ} [NeZero n] (U : Input n) :
    (List ℚ × List ℚ) ⊕ (List (Floyd.Move n) × ℚ × ℚ × List ℚ × Floyd.Move n) :=
  match assess U with
  | .payments p best => .inl (List.ofFn p,List.ofFn best)
  | .cycle c r => .inr (c.moves,c.weight,r.limit,List.ofFn r.prices,worst U r.prices)

set_option maxHeartbeats 6000000

/-- On the three pure reports in Example 11, the least unavoidable gain
is 1, all three charges can equal 2 with nonnegative honest payoffs and
type x earns the full gain by reporting y. -/
theorem example11 : summary ex11 =
    .inr ([(2,0),(0,1),(1,2)],-3,1,[2,2,2],0,1) := by decide +kernel

/-- On the three printed reports in Example 5, risk-neutral additive values
less the charge give a least unavoidable gain of 1/36, attained by reporting
(0,1) at (1,0) under the highest charges leaving honest payoffs nonnegative. -/
theorem example5 : summary ex5 =
    .inr ([(2,1),(1,0),(0,2)],-1/12,1/36,[-1/36,1/12,5/18],0,2) := by decide +kernel

/-- On the six boundary reports of Example 5, risk-neutral additive values
less the charge give a least unavoidable gain of 1/18, attained by reporting
(1,1/2) at (1,0) under the charges from the full-square formula. -/
theorem example5_six : summary Square.six =
    .inr ([(5,0),(0,1),(1,2),(2,3),(3,4),(4,5)],-1/3,1/18,
      [-1/36,1/4,4/9,11/36,1/12,-1/18],0,1) := by decide +kernel

/-- In Example 9's two regions, quasilinear payoffs admit truthful prices
0 and 1/2, and the highest truthful prices consistent with a zero outside
option are 1 and 1/2. -/
theorem example9 : summary ex9 = .inl ([0,1/2],[1,1/2]) := by decide +kernel

/-- On the five representative rows in the planar counterexample to
Theorem 4.2.12, four moves force a maximum gain of at least 1 under any
real charges, attained at charges of 2 for corners and zero elsewhere. -/
theorem planes : summary Boundary.checkerTable =
    .inr ([(3,0),(0,1),(1,2),(2,3)],-4,1,[2,2,2,2,0],0,1) := by decide +kernel

/-- At the fixed rival bid of 1/2 in the continuous budget example,
charges 0, 0 and 1/4 are the highest truthful charges leaving honest
payoffs nonnegative for just the bids 0, 3/8 and 1/2. -/
theorem budget : summary BudgetLimit.Uniform.slice =
    .inl ([0,0,1/4],[0,0,1/4]) := by decide +kernel

end Vohra.Regret
