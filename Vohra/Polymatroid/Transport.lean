module

public import Vohra.Polymatroid.Corners

@[expose] public section

namespace Vohra.Polymatroid
open Finset Border Optimal
noncomputable section

variable {W I K T : Type} [Fintype W] [Fintype I] [DecidableEq K]
    {c : W → ℝ} {key : W → I → K}

/-- Total supply of sources able to send to some member of a recipient set. -/
def coverage (key : W → I → K) (c : W → ℝ) (s : Finset K) :=
  ∑ w ∈ LP.Transport.sources key s, c w

private theorem sources_mono (key : W → I → K) :
    Monotone (LP.Transport.sources key) := by
  intro s t st w hw
  obtain ⟨i, hi⟩ := LP.Transport.sources_iff.mp hw
  exact LP.Transport.sources_iff.mpr ⟨i, st hi⟩

/-- On a finite bipartite graph with nonnegative supply at each source, the supply reaching a subset
of recipients is a normalized nondecreasing submodular rank. -/
theorem coverage_rank (key : W → I → K) (nn : 0 ≤ c) : IsRank (coverage key c) := by
  classical
  refine ⟨by simp [coverage, LP.Transport.sources], ?_, ?_⟩
  · intro s t st
    exact sum_le_sum_of_subset_of_nonneg (sources_mono key st) fun i _ _ => nn i
  · intro s t st j _
    unfold coverage
    rw [← sum_sdiff_eq_sub (sources_mono key (subset_insert j t)),
        ← sum_sdiff_eq_sub (sources_mono key (subset_insert j s))]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nn i)
    intro w hw
    obtain ⟨hit, miss⟩ := mem_sdiff.mp hw
    obtain ⟨i, hi⟩ := LP.Transport.sources_iff.mp hit
    have e := (mem_insert.mp hi).resolve_right (fun k => miss (LP.Transport.sources_iff.mpr ⟨i, k⟩))
    exact mem_sdiff.mpr ⟨LP.Transport.sources_iff.mpr ⟨i, mem_insert.mpr (.inl e)⟩,
      fun z => miss (sources_mono key st z)⟩

/-- With finite sources and recipients and nonnegative real supplies, the coverage polymatroid
consists exactly of demand vectors that can be met by a fractional matching. -/
theorem poly_iff_transport [Fintype K] (nn : 0 ≤ c) (d : K → ℝ) :
    d ∈ poly (coverage key c) ↔ LP.Transport.Feasible key c d := by
  constructor
  · intro h
    exact (LP.Transport.feasible_iff nn h.1).mpr h.2
  · intro h
    have low : 0 ≤ d := by
      obtain ⟨z, cap, rfl⟩ := h
      intro k
      refine sum_nonneg fun w _ => sum_nonneg fun i _ => ?_
      split
      · exact cap.1 _
      · exact le_rfl
    exact ⟨low, (LP.Transport.feasible_iff nn low).mp h⟩

variable [DecidableEq I] [Fintype T] [DecidableEq T] {F : Prior I T} {f : T → ℝ}

/-- For finitely many bidders drawing independently with positive probabilities on a common finite
type set, a one-object lottery with optional withholding can deliver nonnegative interim chances
exactly when each group of bidder-type pairs is promised at most the probability that some pair in
it occurs, after weighting each chance by its type probability. -/
theorem bidder_poly (F : Prior I T) (q : Target I T) :
    Reduced F q ↔ joint F q ∈ poly (coverage pair F.prob) := by
  rw [poly_iff_transport (fun r => (F.prob_pos r).le), reduced_transport]

/-- For finite independent draws from a common positive finite type distribution, the Border rank of
a type set equals the sum over profiles hitting the set of each profile’s probability divided by the
bidder count. -/
theorem rank_coverage (law : Common F f) :
    rank (Fintype.card I) f =
      coverage (fun (r : I → T) (i : I) => r i) (fun r => F.prob r / Fintype.card I) := by
  funext s
  let k := univ.filter (fun z : I × T => z.2 ∈ s)
  have e (i : I) (t : T) : (i,t) ∈ k ↔ t ∈ s := by simp [k]
  have hits : LP.Transport.sources (fun (r : I → T) (i : I) => r i) s =
      LP.Transport.sources pair k := by
    ext r
    simp [pair, k]
  have same := show ∀ i, F.mass i = f from law
  rw [coverage, hits, ← sum_div, hit_probability F k (fun _ => s) e]
  simp [rank, same]

/-- For n ≥ 1 bidders drawing independently from one finite type distribution with positive
probabilities, a one-object lottery with optional withholding can deliver common interim chances
exactly when each profile’s probability divided by n can be split among types present, leaving any
excess unused, to meet each type’s chance times its probability. -/
theorem common_transport [Nonempty I] (law : Common F f) (a : T → ℝ) :
    Reduced F (fun _ => a) ↔ LP.Transport.Feasible (fun (r : I → T) (i : I) => r i)
      (fun r => F.prob r / Fintype.card I) (scaled f a) := by
  rw [reduced_iff_poly law, rank_coverage law]
  exact poly_iff_transport (fun r => div_nonneg (F.prob_pos r).le (Nat.cast_nonneg _)) _

end
end Vohra.Polymatroid
