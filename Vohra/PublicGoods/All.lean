module

public import Vohra.PublicGoods.Domain
public import Vohra.PublicGoods.Network

@[expose] public section

/-! The unnumbered public goods extension on page 59 drops unrestricted
differences from Theorem 4.2.15. Its proposed replacement is weak monotonicity
under inclusion. The counterexample uses every valuation satisfying that
condition and nonnegativity. -/

namespace Vohra.PublicGoods
open Function IC Network Roberts
attribute [local instance] Network.complete

/-- The hypotheses on the rule and both failed conclusions, with B specifying
the possible empty-set values. -/
structure Counterexample (B : Set ℝ) : Prop where
  four : Fintype.card Bundle = 4
  three : Arrow.Three Bundle
  onto : Surjective (choose (B := B))
  truthful : DSIC (value (B := B)) choose charge
  not_affine : ¬ AffineMaximizer (value (B := B)) choose
  no_network : ¬ ∃ w : Bool → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ a b, BddBelow (differences (aggregate (value (B := B)) w) choose a b)) ∧
    NoNegative (outcomeArc (aggregate (value (B := B)) w) choose)

/-- For two quasilinear agents with all nonnegative private values that never fall as public goods
are added and any set of allowed empty-bundle values containing zero, a rule reaches all four
subsets of two goods and makes truth a dominant strategy, yet no nonnegative weights summing to one
support fixed bundle prices or give finite arc costs with no negative cycle. -/
theorem counterexample {B : Set ℝ} (z : 0 ∈ B) : Counterexample B :=
  ⟨four, three, onto z, truthful, not_affine z, no_weighted_network z⟩

/-- For two quasilinear agents with all nonnegative private values that never fall as either public
good is added, including any nonnegative value for neither, a rule reaches all four bundles and
makes truth a dominant strategy, yet no nonnegative weights summing to one support fixed bundle
prices or give finite arc costs with no negative cycle as proposed on page 59. -/
theorem page59 : Counterexample Set.univ := counterexample (Set.mem_univ _)

/-- For two quasilinear agents with all nonnegative private values that start at zero for neither
public good and never fall as goods are added, a rule reaches all four bundles and makes truth a
dominant strategy, yet no nonnegative weights summing to one support fixed bundle prices or give
finite arc costs with no negative cycle. -/
theorem normalized : Counterexample {0} := counterexample rfl

end Vohra.PublicGoods
