module

public import Vohra.Efficiency.Groves
public import Vohra.Revelation

@[expose] public section

/-! Pages 98–99 and 109. A pure strategy can prescribe a different action
at every history. Only the resulting allocation and charges enter payoff.
In particular, no restriction to a single reported valuation is implicit. -/

namespace Vohra.Recipe
open Efficiency Function Revelation
noncomputable section

variable {I T A : Type} {S : I → Type}

/-- A strategy for each type and the outcome of every completed play,
including deviations that no fixed type would make. -/
structure Protocol (I T A : Type) (S : I → Type) where
  bid : ∀ i, T → S i
  award : Joint S → A
  bill : I → Joint S → ℝ

namespace Protocol
variable (P : Protocol I T A S) (v : I → T → A → ℝ)

def sincere (r : I → T) : Joint S := fun i => P.bid i (r i)

def choice (r : I → T) := P.award (P.sincere r)

def payoff (i : I) (r : I → T) (s : Joint S) :=
  v i (r i) (P.award s) - P.bill i s

variable [DecidableEq I]

def change (i : I) (r : I → T) (s : S i) := update (P.sincere r) i s

/-- At every type profile, with all other buyers following their sincere
strategies, no unilateral pure strategy gives a higher payoff. -/
def ExPost :=
  ∀ i r s, P.payoff v i r (P.change i r s) ≤ P.payoff v i r (P.sincere r)

/-- A single alternative type reproduces the deviator's outcome and charge. -/
def Represented (i : I) (r : I → T) (s : S i) :=
  ∃ t, P.award (P.change i r s) = P.choice (update r i t) ∧
    P.bill i (P.change i r s) = P.bill i (P.sincere (update r i t))

/-- Holding other pure strategies fixed, the resulting strategy profile
after one change is independent of that buyer's original type. -/
theorem change_update (i : I) (r : I → T) (s : S i) (t : T) :
    P.change i (update r i t) s = P.change i r s := by
  have he : P.sincere (update r i t) = P.change i r (P.bid i t) :=
    play_update (T := fun _ => T) P.bid r i t
  unfold change
  rw [he,change,update_idem]

variable [Fintype I]

/-- At every sincere type profile the choice is efficient and each
bidder pays the loss in other bidders’ maximum attainable value. -/
structure Pivotal (H : I → (I → T) → ℝ) : Prop where
  efficient : Efficient v P.choice
  level : Pivot v H
  charges : ∀ i r, P.bill i (P.sincere r) = groves v P.choice H i r

variable {P v} {H : I → (I → T) → ℝ}

namespace Pivotal
variable (h : P.Pivotal v H)
include h

/-- With finitely many quasilinear private-value buyers, a protocol giving
efficient allocations and pivot charges on all sincere profiles makes
every deviation that reproduces a single type's allocation and bill
weakly worse than sincerity against sincere opponents. -/
theorem consistent {i : I} {r : I → T} {s : S i} (hs : P.Represented i r s) :
    P.payoff v i r (P.change i r s) ≤ P.payoff v i r (P.sincere r) := by
  obtain ⟨t,ha,hp⟩ := hs
  have hh := (vcg h.efficient h.level).1 i r (r i) t
  rw [payoff,payoff,ha,hp,h.charges,h.charges]
  simpa only [IC.Honest,IC.slice,IC.table,update_eq_self,choice] using hh

/-- If every unilateral change has the same outcome and own bill as
some consistent report, efficient pivot pricing at sincere profiles
gives ex-post Nash sincerity for finitely many quasilinear private-value
buyers even when their strategies depend on the observed history. -/
theorem ex_post (cover : ∀ i r s, P.Represented i r s) : P.ExPost v :=
  fun i r s => h.consistent (cover i r s)

/-- For finitely many quasilinear private-value buyers, efficient pivot
pricing on every sincere profile yields ex-post Nash sincerity if each
unilateral strategy against sincere opponents pays no more in utility
than some fixed report by the same buyer at those opposing types. -/
theorem ex_post_of_matching_payoffs (cover : ∀ i r s, ∃ t,
    P.payoff v i r (P.change i r s) ≤ P.payoff v i r (P.sincere (update r i t))) :
    P.ExPost v := by
  intro i r s
  obtain ⟨t,ht⟩ := cover i r s
  have he : P.sincere (update r i t) = P.change i r (P.bid i t) :=
    play_update (T := fun _ => T) P.bid r i t
  rw [he] at ht
  exact ht.trans (h.consistent ⟨t,by rw [choice,he],by rw [he]⟩)

/-- With private values, quasilinear payoffs and efficient pivot pricing
on sincere profiles of finitely many buyers, the gain from any unilateral
strategy against sincere opponents equals its discount from the external
cost of its outcome minus the welfare loss it causes. -/
theorem gain (i : I) (r : I → T) (s : S i) :
    let a := P.award (P.change i r s)
    P.payoff v i r (P.change i r s) - P.payoff v i r (P.sincere r) =
      (H i r - others v i r a - P.bill i (P.change i r s)) -
        (welfare v r (P.choice r) - welfare v r a) := by
  dsimp only
  rw [payoff,payoff,h.charges]
  simp only [groves,split_welfare v i,choice]
  ring

/-- With finitely many quasilinear private-value buyers and efficient pivot
pricing on sincere profiles, sincerity is an ex-post Nash equilibrium exactly
when every unilateral discount from the external cost of the new outcome is
at most the welfare loss caused by that change. -/
theorem ex_post_iff : P.ExPost v ↔ ∀ i r s,
    let a := P.award (P.change i r s)
    H i r - others v i r a - P.bill i (P.change i r s) ≤
      welfare v r (P.choice r) - welfare v r a := by
  unfold ExPost
  refine forall_congr' fun i => forall_congr' fun r => forall_congr' fun s => ?_
  dsimp only
  rw [← sub_nonpos, h.gain, sub_nonpos]

/-- Under efficient pivot pricing on sincere profiles of finitely many
quasilinear private-value buyers, sincerity is an ex-post Nash equilibrium
if every unilateral change costs at least its outcome's external cost. -/
theorem sufficient (floor : ∀ i r s,
    H i r - others v i r (P.award (P.change i r s)) ≤ P.bill i (P.change i r s)) :
    P.ExPost v :=
  h.ex_post_iff.mpr fun i r s =>
    (sub_nonpos.mpr (floor i r s)).trans (sub_nonneg.mpr (h.efficient _ _))

/-- With finitely many quasilinear private-value buyers and efficient pivot
pricing on sincere profiles, if each attainable deviation outcome maximizes
welfare for some own type at the same opposing types, sincerity is an ex-post
Nash equilibrium exactly when every unilateral change costs at least the
external cost of its outcome. -/
theorem rich_iff (rich : ∀ i r s, ∃ t, ∀ b,
    welfare v (update r i t) b ≤ welfare v (update r i t) (P.award (P.change i r s))) :
    P.ExPost v ↔ ∀ i r s,
      H i r - others v i r (P.award (P.change i r s)) ≤ P.bill i (P.change i r s) := by
  refine ⟨?_,h.sufficient⟩
  intro hn i r s
  obtain ⟨t,ht⟩ := rich i r s
  have he := h.ex_post_iff.mp hn i (update r i t) s
  dsimp only at he
  rw [change_update,h.level.independent i r t,others_update] at he
  exact sub_nonpos.mp (he.trans (sub_nonpos.mpr (ht _)))

end Pivotal
end Protocol
end
end Vohra.Recipe
