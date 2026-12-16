module

public import Vohra.Efficiency.Groves
public import Vohra.IC.Revenue

@[expose] public section

/-! Page 80. For a fixed efficient rule, the converse to Groves
is exactly revenue equivalence with each bidder's opponents fixed.
All payments in the argument are unrestricted signed real numbers. -/

namespace Vohra.GrovesConverse
open Efficiency Function IC
noncomputable section

variable {I T A : Type} [DecidableEq I]

def UniqueDifferences (v : I → T → A → ℝ) (g : (I → T) → A) : Prop :=
  ∀ i r, RevenueEquivalent (slice v g i r)

variable [Fintype I] {v : I → T → A → ℝ} {g : (I → T) → A}
  {P : I → (I → T) → ℝ}

def IsGroves (v : I → T → A → ℝ) (g : (I → T) → A) (P : I → (I → T) → ℝ) : Prop :=
  ∃ H, Independent H ∧ P = groves v g H

/-- Under efficient allocation for finitely many quasilinear private-value
agents, if truthful charges differ only by a constant at fixed opposing
reports, the change in any truthful charge equals the fall in others’
total value when the agent changes their report. -/
theorem difference (hg : Efficient v g) (hu : UniqueDifferences v g)
    (hp : DSIC v g P) (i : I) (r : I → T) (t : T) :
    P i (update r i t) - P i r =
      others v i r (g r) - others v i r (g (update r i t)) := by
  have base : DSIC v g (groves v g (fun _ _ => 0)) :=
    groves_truthful hg (fun _ _ _ => rfl)
  obtain ⟨c,hc⟩ := hu i r _ _ (hp i r) (base i r)
  have he := hc (r i)
  have ht := hc t
  simp only [update_eq_self,groves,others_update] at he ht
  linarith

/-- With finitely many quasilinear private-value agents, an efficient
rule and unique truthful price differences for every agent at fixed
opposing reports, honesty is weakly dominant exactly for charges equal
to a term independent of own report minus others’ total value. -/
theorem dsic_iff (hg : Efficient v g) (hu : UniqueDifferences v g) :
    DSIC v g P ↔ IsGroves v g P := by
  constructor
  · intro hp
    refine ⟨fun i r => P i r + others v i r (g r),?_,?_⟩
    · intro i r t
      dsimp only
      rw [others_update]
      linarith [difference hg hu hp i r t]
    · ext i r
      simp only [groves,add_sub_cancel_right]
  · rintro ⟨H,hH,rfl⟩
    exact groves_truthful hg hH

/-- Any truthful price schedule for a single bidder facing fixed rivals
extends to dominant-strategy truthful charges for the whole efficient
rule with finitely many quasilinear private-value bidders. -/
theorem extend (hg : Efficient v g) (i : I) (r : I → T)
    {p : T → ℝ} (hp : Honest (slice v g i r) p) :
    ∃ B, DSIC v g B ∧ ∀ t, B i (update r i t) = p t := by
  classical
  let base := groves v g (fun _ _ => 0)
  have hb : DSIC v g base := groves_truthful hg (fun _ _ _ => rfl)
  let B (j : I) (q : I → T) :=
    if j = i ∧ update q i (r i) = r then p (q i) else base j q
  refine ⟨B,?_,by intro t; simp [B]⟩
  intro j q
  by_cases h : j = i
  · subst j
    by_cases hq : update q i (r i) = r
    · have hsame (t : T) : update q i t = update r i t :=
        calc
          _ = update (update q i (r i)) i t := (update_idem ..).symm
          _ = _ := congrArg (fun z => update z i t) hq
      simpa only [Honest,slice,table,B,hsame,update_idem,update_eq_self,update_self,
        and_self,ite_true] using hp
    · simpa only [Honest,B,update_idem,hq,and_false,ite_false] using hb i q
  · simpa only [Honest,B,h,false_and,ite_false] using hb j q

/-- For any efficient rule on the full product of reports of finitely
many quasilinear private-value agents, every truthful payment is Groves
exactly when truthful price differences are unique for each bidder at
every fixed profile of opposing reports. -/
theorem all_iff (hg : Efficient v g) :
    (∀ B, DSIC v g B → IsGroves v g B) ↔ UniqueDifferences v g := by
  refine ⟨?_,fun hu _ => (dsic_iff hg hu).mp⟩
  intro hall i r p q hp hq
  obtain ⟨B,hB,hp'⟩ := extend hg i r hp
  obtain ⟨D,hD,hq'⟩ := extend hg i r hq
  obtain ⟨H,hH,rfl⟩ := hall _ hB
  obtain ⟨K,hK,rfl⟩ := hall _ hD
  refine ⟨H i r - K i r, fun t => ?_⟩
  rw [← hp',← hq',groves,groves,hH i r t,hK i r t]
  ring

end
end Vohra.GrovesConverse
