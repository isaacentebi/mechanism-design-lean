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

/-- For two quasilinear agents with all nonnegative weakly monotone values on
the four bundles, the same counterexample works for every set of allowed
empty-set values containing zero. -/
theorem counterexample {B : Set ℝ} (z : 0 ∈ B) : Counterexample B :=
  ⟨four, three, onto z, truthful, not_affine z, no_weighted_network z⟩

/-- With two quasilinear agents and all nonnegative weakly monotone
private values on all subsets of two public goods, the rule is onto and
truthful in dominant strategies yet has neither an affine representation nor
the weights required by the page 59 extension of Theorem 4.2.15. -/
theorem page59 : Counterexample Set.univ := counterexample (Set.mem_univ _)

/-- With two quasilinear agents and all nonnegative weakly monotone private
values on the four bundles normalized to zero at the empty set, the same
onto and truthful rule still fails both conclusions. -/
theorem normalized : Counterexample {0} := counterexample rfl

end Vohra.PublicGoods
