module

public import Vohra.Polymatroid.Hull
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {E : Type}

/-- Nonnegative vectors with a bound on the sum over every subset. -/
def poly (g : Finset E → ℝ) : Set (E → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ s, ∑ j ∈ s, x j ≤ g s}

/-- For arbitrary real bounds on finite subsets, the nonnegative vectors whose sums on each subset
respect its bound form a convex set. -/
theorem convex_poly (g : Finset E → ℝ) : Convex ℝ (poly g) := by
  intro x hx y hy a b ha hb one
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  intro s
  rw [sum_mix]
  exact weighted_bound ha hb one (hx.2 s) (hy.2 s)

variable [DecidableEq E]

/-- Normalization, monotonicity and diminishing marginal returns on finite sets. -/
structure IsRank (g : Finset E → ℝ) : Prop where
  empty : g ∅ = 0
  mono : Monotone g
  diminishing : ∀ ⦃s t : Finset E⦄, s ⊆ t → ∀ ⦃j : E⦄, j ∉ t →
    g (insert j t) - g t ≤ g (insert j s) - g s

variable [Fintype E] {f : E → ℝ} {n : ℕ}

/-- The probability of a hit divided by the bidder count, as on page 125. -/
def rank (n : ℕ) (f : E → ℝ) (s : Finset E) :=
  (1 - outside f s ^ n) / (n : ℝ)

/-- With nonnegative weights on a finite set, enlarging a subset cannot increase the total weight
outside it. -/
theorem outside_antitone (nn : ∀ i, 0 ≤ f i) : Antitone (outside f) := by
  intro s t h
  exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr h) (fun i _ _ => nn i)

/-- For any real weights on a finite set, the outside total before adding a new element minus the
outside total afterward equals that element’s weight. -/
theorem outside_insert {s : Finset E} {j : E} (h : j ∉ s) (f : E → ℝ) :
    outside f s - outside f (insert j s) = f j := by
  unfold outside
  rw [compl_insert, ← add_sum_erase _ f (mem_compl.mpr h), add_sub_cancel_right]

/-- For any type outside a set the rank gain factors into its probability and a geometric sum of the
two remaining masses per bidder. -/
theorem rank_gain {s : Finset E} {j : E} (h : j ∉ s) (n : ℕ) (f : E → ℝ) :
    rank n f (insert j s) - rank n f s =
      (∑ k ∈ range n, outside f s ^ k * outside f (insert j s) ^ (n - 1 - k)) * f j / n := by
  rw [rank, rank, ← sub_div, sub_sub_sub_cancel_left, ← geom_sum₂_mul, outside_insert h]

/-- For n independent draws from a common finite probability distribution, the probability of
drawing at least one type in a set divided by n defines a nondecreasing submodular rank that is zero
on the empty set, taking the rank to be zero throughout when n is zero. -/
theorem border_rank (nn : ∀ i, 0 ≤ f i) (total : ∑ i, f i = 1) (n : ℕ) :
    IsRank (rank n f) := by
  have pos (s : Finset E) : 0 ≤ outside f s := sum_nonneg fun i _ => nn i
  have rev := outside_antitone nn
  refine ⟨by simp [rank, outside, total], ?_, ?_⟩
  · intro s t h
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ (pos t) (rev h) n) 1) (Nat.cast_nonneg _)
  · intro s t h j hj
    rw [rank_gain hj, rank_gain (mt (@h j) hj)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (nn j)
    exact sum_le_sum fun k _ => mul_le_mul
      (pow_le_pow_left₀ (pos t) (rev h) _)
      (pow_le_pow_left₀ (pos _) (rev (insert_subset_insert j h)) _)
      (pow_nonneg (pos _) _) (pow_nonneg (pos _) _)

/-- The corrected variables are each type's winning probability times its prior mass. -/
def scaled (f a : E → ℝ) (t : E) := f t * a t

/-- With positive type masses and a positive bidder count, the per-bidder rank bounds on the scaled
vector are exactly nonnegativity and all Border inequalities. -/
theorem scaled_iff (hf : ∀ t, 0 < f t) (hn : 0 < n) (a : E → ℝ) :
    scaled f a ∈ poly (rank n f) ↔ (∀ t, 0 ≤ a t) ∧ Inequalities n f a := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change ((∀ t, 0 ≤ f t * a t) ∧ ∀ s, mass f a s ≤ (1 - outside f s ^ n) / n) ↔ _
  simp only [Inequalities, le_div_iff₀' hn', mul_nonneg_iff_of_pos_left (hf _)]

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, a one-object lottery with optional withholding delivers common nonnegative interim
chances exactly when their sum weighted by type probabilities over each type set is at most the
probability that the set appears divided by n. -/
theorem reduced_iff_poly {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Prior I E} (law : Common F f) (a : E → ℝ) :
    Reduced F (fun _ => a) ↔ scaled f a ∈ poly (rank (Fintype.card I) f) :=
  (border law).trans (scaled_iff law.positive Fintype.card_pos a).symm

end
end Vohra.Polymatroid
