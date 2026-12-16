module

public import Vohra.GrovesConverse.Charges

@[expose] public section

/-! Page 80, equations (5.1) and (5.2). Restrict the network to
outcomes available at these opposing reports. No shortest path
needs to attain the infimum, and a reversed path can be expensive. -/

namespace Vohra.GrovesConverse
open Efficiency Function IC Network
attribute [local instance] Network.complete
noncomputable section

variable {I T A : Type} [DecidableEq I]

def offers (g : (I → T) → A) (i : I) (r : I → T) (t : T) := g (update r i t)

abbrev Available (g : (I → T) → A) (i : I) (r : I → T) := Set.range (offers g i r)

def weights (v : I → T → A → ℝ) (g : (I → T) → A) (i : I) (r : I → T) :=
  outcomeArc (fun t (a : Available g i r) => v i t a.val)
    (Set.rangeFactorization (offers g i r))

variable [Fintype I] {v : I → T → A → ℝ} {g : (I → T) → A}

/-- For an efficient allocation to finitely many quasilinear private-value
agents at fixed opposing reports, every type-graph arc costs at least
the fall in the other agents’ total value. -/
theorem type_arc (hg : Efficient v g) (i : I) (r : I → T) (s t : T) :
    others v i r (offers g i r s) - others v i r (offers g i r t) ≤
      arc (slice v g i r) s t := by
  have hh := hg (update r i t) (offers g i r s)
  rw [welfare_update,welfare_update] at hh
  unfold arc slice table offers
  unfold offers at hh
  linarith

/-- Under efficient allocation for finitely many quasilinear private-value
agents and unique truthful price differences at fixed opposing reports,
the type-graph distance is exactly the fall in others’ total value. -/
theorem type_distance (hg : Efficient v g) (hu : UniqueDifferences v g)
    (i : I) (r : I → T) (s t : T) :
    dist (arc (slice v g i r)) s t =
      others v i r (offers g i r s) - others v i r (offers g i r t) := by
  let p u := -others v i r (offers g i r u)
  have hp : Network.Potential (arc (slice v g i r)) p := by
    intro x y _
    unfold p
    linarith [type_arc hg i r x y]
  have h := (revenue_types ⟨p,honest_iff.mpr hp⟩).mp (hu i r) s t
  obtain ⟨hl,hh⟩ := (potential_bounds (connected_complete T) hp.noNegative s).2.2 p hp t
  unfold p at hl hh
  linarith

/-- In the outcome graph of an efficient rule for finitely many
quasilinear private-value agents, the negative of others’ total
value gives feasible vertex prices on all reached outcomes. -/
theorem potential (hg : Efficient v g) (i : I) (r : I → T) :
    Network.Potential (weights v g i r) (fun a => -others v i r a.val) := by
  refine Menu.potential (v := fun t (a : Available g i r) => v i t a.val)
    (g := Set.rangeFactorization (offers g i r)) ?_ (Set.rangeFactorization_surjective)
  intro t a
  have hh := hg (update r i t) a.val
  rw [welfare_update,welfare_update] at hh
  simpa only [Set.subtypeVal_rangeFactorization,offers,sub_neg_eq_add] using hh

/-- With finitely many quasilinear private-value agents, efficient
allocation and unique truthful price differences at fixed opposing
reports, the directed distance from an offered outcome to another
equals others’ total value at the first minus their value at the second. -/
theorem outcome_distance (hg : Efficient v g) (hu : UniqueDifferences v g)
    (i : I) (r : I → T) (a b : Available g i r) :
    dist (weights v g i r) a b = others v i r a.val - others v i r b.val := by
  let V (t : T) (x : Available g i r) := v i t x.val
  let f := Set.rangeFactorization (offers g i r)
  have hf : Surjective f := Set.rangeFactorization_surjective
  have imp : Implementable (table V f) := by
    obtain ⟨p,hp⟩ := efficient_implementable hg
    exact ⟨_,hp i r⟩
  have he : dist (weights v g i r) a b + dist (weights v g i r) b a = 0 :=
    (revenue_equivalence hf imp).mp (hu i r) a b
  have hp := potential hg i r
  obtain ⟨hl,hh⟩ := (potential_bounds (connected_complete _) hp.noNegative a).2.2 _ hp b
  linarith

/-- Under efficient allocation for finitely many quasilinear private-value
agents with unique truthful price differences at fixed opposing reports,
the increase in any dominant-strategy truthful bill equals the directed
distance from the old outcome to the new one. -/
theorem payment_distance (hg : Efficient v g) (hu : UniqueDifferences v g)
    {P : I → (I → T) → ℝ} (hp : DSIC v g P) (i : I) (r : I → T) (s t : T) :
    P i (update r i t) = P i (update r i s) +
      dist (weights v g i r) (Set.rangeFactorization (offers g i r) s)
        (Set.rangeFactorization (offers g i r) t) := by
  rw [outcome_distance hg hu]
  simp only [Set.subtypeVal_rangeFactorization,offers]
  linarith [difference hg hu hp i r s,difference hg hu hp i r t]

end
end Vohra.GrovesConverse
