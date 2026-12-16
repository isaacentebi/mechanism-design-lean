module

public import Vohra.IC.Basic

@[expose] public section

/-! Chapter 5.1. The outcome type itself describes the available choices.
Ties can be broken arbitrarily, provided the chosen outcome is a maximizer. -/

namespace Vohra.Efficiency
open Finset Function IC
noncomputable section
variable {I T A : Type} [Fintype I] [DecidableEq I]

def welfare (v : I → T → A → ℝ) (r : I → T) (a : A) :=
  ∑ j, v j (r j) a

def others (v : I → T → A → ℝ) (i : I) (r : I → T) (a : A) :=
  ∑ j ∈ univ.erase i, v j (r j) a

def Efficient (v : I → T → A → ℝ) (g : (I → T) → A) : Prop :=
  ∀ r a, welfare v r a ≤ welfare v r (g r)

/-- A fee component that does not change with the agent's own report. -/
def Independent (H : I → (I → T) → ℝ) : Prop :=
  ∀ i r t, H i (update r i t) = H i r

def groves (v : I → T → A → ℝ) (g : (I → T) → A) (H : I → (I → T) → ℝ)
    (i : I) (r : I → T) := H i r - others v i r (g r)

variable {v : I → T → A → ℝ} {g : (I → T) → A} {H : I → (I → T) → ℝ}

theorem split_welfare (v : I → T → A → ℝ) (i : I) (r : I → T) (a : A) :
    welfare v r a = v i (r i) a + others v i r a :=
  (add_sum_erase univ (fun j => v j (r j) a) (mem_univ i)).symm

theorem others_update (v : I → T → A → ℝ) (i : I) (r : I → T) (a : A) (t : T) :
    others v i (update r i t) a = others v i r a := by
  apply sum_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

theorem welfare_update (v : I → T → A → ℝ) (i : I) (r : I → T) (a : A) (t : T) :
    welfare v (update r i t) a = v i t a + others v i r a := by
  rw [split_welfare v i, update_self, others_update]

/-- (Theorem 5.1.1) For finitely many agents with real private values and payoff equal to value
minus charge, honesty is weakly dominant if the rule maximizes reported total value over fixed
outcomes and each agent pays a term independent of their own report minus the others’ reported
value for the chosen outcome. -/
theorem groves_truthful (hg : Efficient v g) (hH : Independent H) :
    DSIC v g (groves v g H) := by
  intro i r t s
  have hh := hg (update r i t) (g (update r i s))
  rw [welfare_update, welfare_update] at hh
  unfold Independent at hH
  simp only [slice, table, groves, hH, others_update]
  linarith

/-- (Theorem 5.1.1) For finitely many agents with real private values and payoff equal to value
minus charge, any rule maximizing reported total value over fixed outcomes admits unrestricted
real charges that make honesty weakly dominant. -/
theorem efficient_implementable (hg : Efficient v g) : ∃ P, DSIC v g P :=
  ⟨_, groves_truthful hg (H := fun _ _ => 0) (fun _ _ _ => rfl)⟩

/-- The pivot level is the greatest welfare the other agents could achieve. -/
def Pivot (v : I → T → A → ℝ) (H : I → (I → T) → ℝ) : Prop :=
  ∀ i r, IsGreatest (Set.range (others v i r)) (H i r)

theorem Pivot.independent (h : Pivot v H) : Independent H := by
  intro i r t
  have he : others v i (update r i t) = others v i r := funext fun a => others_update v i r a t
  have hh := h i (update r i t)
  rw [he] at hh
  exact hh.unique (h i r)

/-- (Clarke pivot, §5.1) For finitely many agents with real private values and payoff equal to
value minus charge, choosing a reported welfare maximum over fixed outcomes and charging each
agent the others’ attainable maximum minus their value at that choice makes honesty weakly
dominant, charges nonnegative and truthful payoffs equal to each agent’s contribution to maximum
welfare. -/
theorem vcg (hg : Efficient v g) (hh : Pivot v H) :
    DSIC v g (groves v g H) ∧ ∀ i r, 0 ≤ groves v g H i r ∧
      v i (r i) (g r) - groves v g H i r = welfare v r (g r) - H i r := by
  refine ⟨groves_truthful hg hh.independent, fun i r => ?_⟩
  refine ⟨sub_nonneg.mpr ((hh i r).2 ⟨g r,rfl⟩), ?_⟩
  rw [split_welfare v i]
  unfold groves
  ring

/-- (Participation, §5.1) For finitely many agents with nonnegative real private values and
payoff equal to value minus charge, truthful payoff is at least zero when the rule maximizes
reported welfare over fixed outcomes and each agent pays the others’ attained maximum welfare
minus their welfare at the chosen outcome. -/
theorem vcg_IR (hg : Efficient v g) (hh : Pivot v H) (hv : ∀ i t a, 0 ≤ v i t a) :
    ∀ i r, 0 ≤ v i (r i) (g r) - groves v g H i r := by
  intro i r
  rw [((vcg hg hh).2 i r).2]
  obtain ⟨a,ha⟩ := (hh i r).1
  have hs := hg r a
  rw [split_welfare v i r a] at hs
  linarith [hv i (r i) a]

/-- For finitely many agents with nonnegative real private values, payoff equal to value minus
charge and a finite nonempty set of outcomes, a welfare-maximizing VCG rule exists with
nonnegative charges, weakly dominant truth and truthful payoffs at least zero. -/
theorem vcg_exists [Fintype A] [Nonempty A] (v : I → T → A → ℝ)
    (hv : ∀ i t a, 0 ≤ v i t a) :
    ∃ g H, Efficient v g ∧ Pivot v H ∧ DSIC v g (groves v g H) ∧
      ∀ i r, 0 ≤ groves v g H i r ∧ 0 ≤ v i (r i) (g r) - groves v g H i r := by
  have best (f : A → ℝ) : ∃ a, ∀ b, f b ≤ f a := by
    obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
    exact ⟨a,fun b => ha b (mem_univ _)⟩
  choose pick h using best
  let g := fun r => pick (welfare v r)
  let H := fun i r => others v i r (pick (others v i r))
  have hg : Efficient v g := fun r => h _
  have hh : Pivot v H := by
    intro i r
    refine ⟨⟨_,rfl⟩, ?_⟩
    rintro _ ⟨a,rfl⟩
    exact h _ a
  exact ⟨g,H,hg,hh,(vcg hg hh).1,fun i r => ⟨((vcg hg hh).2 i r).1,vcg_IR hg hh hv i r⟩⟩

end
end Vohra.Efficiency
