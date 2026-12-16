module

public import Vohra.Polymatroid.Greedy

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border
noncomputable section

variable {E : Type} [Fintype E] {g : Finset E → ℝ}

/-- The vectors obtained by choosing a priority order, filling in that order and stopping at some
cutoff. -/
def corners (g : Finset E → ℝ) : Set (E → ℝ) :=
  {x | ∃ (l : LinearOrder E) (d : Finset E), @Upper E l d ∧ @select E _ l g d = x}

/-- For any real set function on a finite ground set, varying the linear order and upper set
produces only finitely many distinct greedy corners. -/
theorem finite_corners (g : Finset E → ℝ) : (corners g).Finite := by
  classical
  let eval (z : E → Finset E × Finset E) (i : E) := g (z i).1 - g (z i).2
  apply (Set.finite_range eval).subset
  rintro _ ⟨l, d, _, rfl⟩
  refine ⟨fun i => if i ∈ d then (tail i, (tail i).erase i) else (∅, ∅), ?_⟩
  funext i
  simp only [eval, select, marginal]
  split <;> simp_all

private abbrev sortedOrder (c : E → ℝ) : LinearOrder E :=
  LinearOrder.lift' (fun i => toLex (c i, Fintype.equivFin E i)) (by
    intro i j eq
    exact (Fintype.equivFin E).injective (congrArg (fun z => (ofLex z).2) eq))

private theorem sorted (c : E → ℝ) :
    let _ := sortedOrder c
    Monotone c := by
  intro l i j ij
  change toLex (c i, Fintype.equivFin E i) ≤ toLex (c j, Fintype.equivFin E j) at ij
  exact (Prod.Lex.le_iff.mp ij).elim (fun h => h.le) (fun h => h.1.le)

variable [dec : DecidableEq E]

omit [Fintype E] in
private theorem change_order (h : IsRank g) (l : LinearOrder E) :
    @IsRank E l.toDecidableEq g := by
  rw [Subsingleton.elim l.toDecidableEq dec]
  exact h

/-- A priority order sorts the objective, and filling stops before nonpositive coefficients. -/
def ByScore (g : Finset E → ℝ) (c y : E → ℝ) : Prop :=
  ∃ l : LinearOrder E, @Monotone E ℝ l.toPreorder _ c ∧
    @select E _ l g (univ.filter fun i => 0 < c i) = y

omit dec in
/-- For any set function on a finite ground set, taking greedy marginals only at positive scores in
an order of nondecreasing scores produces a corner defined by an upper set. -/
theorem ByScore.corner {c y : E → ℝ} (h : ByScore g c y) : y ∈ corners g := by
  obtain ⟨l, mono, rfl⟩ := h
  refine ⟨l, _, ?_, rfl⟩
  exact fun _ hi _ ij =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 (mono ij)⟩

/-- For finitely many nonnegative quantities whose subset sums are bounded by a nondecreasing
submodular rank that is zero on the empty set, filling in decreasing order of positive coefficients
by successive rank gains and leaving all other quantities zero maximizes any linear objective. -/
theorem greedy_by_score (h : IsRank g) (c : E → ℝ) :
    ∃ y, ByScore g c y ∧ y ∈ poly g ∧
      ∀ x ∈ poly g, ∑ i, c i * x i ≤ ∑ i, c i * y i := by
  let l := sortedOrder c
  obtain ⟨_, mem, best⟩ := @sorted_greedy E _ l g (change_order h l) c (sorted c)
  exact ⟨_, ⟨l, sorted c, rfl⟩, mem, best⟩

/-- On any normalized finite polymatroid every linear objective attains its maximum at a greedy
corner. -/
theorem greedy_optimum (h : IsRank g) (c : E → ℝ) :
    ∃ y ∈ corners g, y ∈ poly g ∧
      ∀ x ∈ poly g, ∑ i, c i * x i ≤ ∑ i, c i * y i := by
  obtain ⟨y, order, rest⟩ := greedy_by_score h c
  exact ⟨y, order.corner, rest⟩

/-- For a normalized monotone rank function with diminishing returns on a finite set, every greedy
corner obtained from a linear order and an upper set is an extreme point of its polymatroid. -/
theorem corners_extreme (h : IsRank g) : corners g ⊆ (poly g).extremePoints ℝ := by
  rintro _ ⟨l, d, up, rfl⟩
  exact @select_extreme E _ l g (change_order h l) d up

/-- Every finite polymatroid with a normalized nondecreasing submodular rank is the convex hull of
its greedy vectors. -/
theorem poly_hull (h : IsRank g) : poly g = convexHull ℝ (corners g) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (fun _ hx => (corners_extreme h hx).1) (convex_poly _))
  intro x hx
  apply mem_hull_of_domination (finite_corners g)
  intro c
  obtain ⟨y, hy, _, best⟩ := greedy_optimum h c
  exact ⟨y, hy, best x hx⟩

/-- For finitely many nonnegative quantities whose subset sums are bounded by a nondecreasing
submodular rank that is zero on the empty set, filling by successive rank gains in every priority
order and stopping at any cutoff gives exactly the extreme points. -/
theorem poly_extreme (h : IsRank g) : (poly g).extremePoints ℝ = corners g := by
  refine Set.Subset.antisymm ?_ (corners_extreme h)
  conv_lhs => rw [poly_hull h]
  exact extremePoints_convexHull_subset

end
end Vohra.Polymatroid
