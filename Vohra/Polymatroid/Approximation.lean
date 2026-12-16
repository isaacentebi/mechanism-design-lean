module

public import Vohra.Polymatroid.Interpolation
public import Vohra.Polymatroid.Piecewise
public import Vohra.Polymatroid.Separable
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace Vohra.Polymatroid
open Finset
noncomputable section

variable {E : Type} [Fintype E] [Nonempty E] {B ε : ℝ} {u : E → ℝ → ℝ}

private theorem fine_grid (hB : 0 < B) (ct : ∀ i, ContinuousOn (u i) (Set.Icc 0 B))
    (pos : 0 < ε) :
    ∃ (n : ℕ) (d : ℝ), 0 < d ∧ (∑ _ : Fin (n+1), d) = B ∧
      ∀ i, ∀ a ∈ Set.Icc 0 B, ∀ b ∈ Set.Icc 0 B, |a - b| ≤ d → u i a - ε ≤ u i b := by
  choose δ hd small using fun i =>
    Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous (ct i)) ε pos
  obtain ⟨i, _, least⟩ := exists_min_image univ δ univ_nonempty
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ i)
  have size : 0 < (n : ℝ) + 1 := by positivity
  let d := B / ((n : ℝ) + 1)
  have close : d ≤ δ i := by
    refine (div_le_iff₀ size).mpr ?_
    have e := (div_lt_iff₀ (hd i)).mp hn
    linarith [hd i]
  refine ⟨n, d, div_pos hB size, ?_, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ size.ne'
  · intro j a ha b hb dist
    have e := small j a ha b hb (by rw [Real.dist_eq]; exact dist.trans (close.trans (least _ (mem_univ _))))
    rw [Real.dist_eq, abs_le] at e
    linarith [e.2]

variable [DecidableEq E] {g : Finset E → ℝ}

/-- For a nonempty finite set of nonnegative quantities with subset sums bounded by a nondecreasing
submodular rank zero on the empty set, if each separate return is continuous and concave on [0,B]
and B > 0 covers all feasible quantities, greedily filling positive slopes on a sufficiently fine
uniform grid comes within any prescribed positive error of the maximum total return. -/
theorem continuous_greedy (hg : IsRank g) (hB : 0 < B) (bound : ∀ i, g {i} ≤ B)
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 B) (u i))
    (ct : ∀ i, ContinuousOn (u i) (Set.Icc 0 B)) (pos : 0 < ε) :
    ∃ (n : ℕ) (d : ℝ) (G : Finset (E × Fin (n+1)) → ℝ) (z : E × Fin (n+1) → ℝ),
      0 < d ∧ (∑ _ : Fin (n+1), d) = B ∧
      SegmentOpt g (fun _ _ => d) (fun i => Grid.rate d (u i)) G z ∧
      totals z ∈ poly g ∧ ∀ x ∈ poly g, totalUtility u x ≤ totalUtility u (totals z) + ε := by
  have count : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  let η := ε / (Fintype.card E : ℝ)
  obtain ⟨n, d, hd, width, small⟩ := fine_grid hB ct (show 0 < η from div_pos pos count)
  let b (_ : E) (_ : Fin (n+1)) := d
  let r (i : E) : Fin (n+1) → ℝ := Grid.rate d (u i)
  have mono (i : E) : Monotone (r i) := Grid.rate_monotone hd width (hc i)
  obtain ⟨G, z, cert, mem, win⟩ := piecewise_greedy hg (b := b) (fun _ _ => hd.le)
    mono (fun i => (bound i).trans_eq width.symm)
  refine ⟨n, d, G, z, hd, width, cert, mem, fun x hx => ?_⟩
  let piece (i : E) (t : ℝ) := curve (b i) (r i) t
  have approx (y : E → ℝ) (hy : y ∈ poly g) (i : E) :
      u i (y i) - η ≤ piece i (y i) + u i 0 ∧ piece i (y i) + u i 0 ≤ u i (y i) := by
    have hi : y i ≤ g {i} := by simpa using hy.2 {i}
    exact Grid.approximation hd width (hc i) (small i) ⟨hy.1 i, hi.trans (bound i)⟩
  have low := sum_le_sum (s := univ) (fun i _ => (approx x hx i).1)
  have high := sum_le_sum (s := univ) (fun i _ => (approx _ mem i).2)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    show Fintype.card E * η = ε from mul_div_cancel₀ _ count.ne', sum_add_distrib] at low
  rw [sum_add_distrib] at high
  have cmp : ∑ i, piece i (x i) ≤ ∑ i, piece i (totals z i) := win x hx
  unfold totalUtility
  linarith

open Filter Topology

/-- For a nonempty finite set of nonnegative quantities with subset sums bounded by a nondecreasing
submodular rank zero on the empty set, if each separate return is continuous and concave on [0,B]
and B > 0 covers all feasible quantities, some sequence of greedy solutions on uniform grids
converges to an exact maximizer of total return. -/
theorem greedy_limit (hg : IsRank g) (hB : 0 < B) (bound : ∀ i, g {i} ≤ B)
    (hc : ∀ i, ConcaveOn ℝ (Set.Icc 0 B) (u i))
    (ct : ∀ i, ContinuousOn (u i) (Set.Icc 0 B)) :
    ∃ x ∈ poly g, (∀ y ∈ poly g, totalUtility u y ≤ totalUtility u x) ∧
      ∃ a : ℕ → E → ℝ, Tendsto a atTop (𝓝 x) ∧ ∀ k, a k ∈ poly g ∧
        ∃ (n : ℕ) (d : ℝ) (G : Finset (E × Fin (n+1)) → ℝ) (z : E × Fin (n+1) → ℝ),
          0 < d ∧ (∑ _ : Fin (n+1), d) = B ∧
          SegmentOpt g (fun _ _ => d) (fun i => Grid.rate d (u i)) G z ∧ totals z = a k := by
  let err (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  choose n d G z pos wide cert mem win using fun k =>
    continuous_greedy hg hB bound hc ct (show 0 < err k by unfold err; positivity)
  have compact : IsCompact (poly g) := by
    rw [poly_hull hg]
    exact (finite_corners g).isCompact_convexHull ℝ
  let out (k : ℕ) := totals (z k)
  obtain ⟨x, hx, φ, strict, lim⟩ := compact.tendsto_subseq (x := out) mem
  refine ⟨x, hx, fun y hy => ?_, out ∘ φ, lim, fun k => ⟨mem _, n _, d _, G _, z _,
    pos _, wide _, cert _, rfl⟩⟩
  have cont : ContinuousOn (totalUtility u) (poly g) := by
    apply continuousOn_finsetSum
    intro i _
    refine (ct i).comp (continuous_apply i).continuousOn ?_
    intro v hv
    have le : v i ≤ g {i} := by simpa using hv.2 {i}
    exact ⟨hv.1 i, le.trans (bound i)⟩
  have val := (cont x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall fun k => mem (φ k)⟩)
  have vanish : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cmp := val.add (vanish.comp strict.tendsto_atTop)
  rw [add_zero] at cmp
  exact ge_of_tendsto cmp (Eventually.of_forall fun k => win (φ k) y hy)

end
end Vohra.Polymatroid
