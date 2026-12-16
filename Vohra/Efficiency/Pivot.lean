module

public import Vohra.Efficiency.Core

@[expose] public section

/-! The link between Groves payments and the cooperative game in §5.3. -/
namespace Vohra.Efficiency.Packages
open Finset
noncomputable section

variable {I A B T : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

def privateValue (m : A → I → B) (v : I → T → B → ℝ) (i : I) (t : T) (a : A) :=
  v i t (m a i)

def bids (v : I → T → B → ℝ) (r : I → T) (i : I) := v i (r i)

def pivotLevel (m : A → I → B) (v : I → T → B → ℝ) (i : I) (r : I → T) :=
  value m (bids v r) (univ.erase i)

/-- For finitely many buyers with real private bundle values and a finite nonempty assignment
set, the pivot level at every report profile is the greatest total reported value the other
buyers can attain. -/
theorem pivot_level (m : A → I → B) (v : I → T → B → ℝ) :
    Pivot (privateValue m v) (pivotLevel m v) := by
  intro i r
  obtain ⟨a, ha⟩ := attains m (bids v r) (univ.erase i)
  refine ⟨⟨a, ha.symm⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact assignment_le m (bids v r) _ z

def pivotCharge (m : A → I → B) (v : I → T → B → ℝ) (g : (I → T) → A) :=
  groves (privateValue m v) g (pivotLevel m v)

variable {m : A → I → B} {v : I → T → B → ℝ} {g : (I → T) → A}

omit [DecidableEq I] in
theorem efficient_eq (hg : Efficient (privateValue m v) g) (r : I → T) :
    value m (bids v r) univ = ∑ i, bids v r i (m (g r) i) := by
  obtain ⟨a, ha⟩ := attains m (bids v r) univ
  exact le_antisymm (ha.trans_le (hg r a)) (assignment_le m _ _ _)

/-- For finitely many buyers with real private bundle values, when a rule maximizes reported
welfare over a finite nonempty set of assignments and charges Clarke pivot prices, each buyer’s
value minus charge equals the welfare lost by removing them and the seller receives the
remainder. -/
theorem pivot_shares (hg : Efficient (privateValue m v) g) (r : I → T) :
    (fun i => bids v r i (m (g r) i) - pivotCharge m v g i r) = marginal m (bids v r) ∧
    ∑ i, pivotCharge m v g i r = balance m (bids v r) (marginal m (bids v r)) := by
  have e : (fun i => bids v r i (m (g r) i) - pivotCharge m v g i r) =
      marginal m (bids v r) := by
    funext i
    unfold marginal
    rw [efficient_eq hg r]
    exact ((vcg hg (pivot_level m v)).2 i r).2
  refine ⟨e, ?_⟩
  unfold balance
  rw [← e, sum_sub_distrib, efficient_eq hg r]
  ring

/-- For finitely many buyers reporting nonnegative real private bundle values over a finite
nonempty set of assignments, if groups can share their best total value with the seller and earn
zero alone, a welfare-maximizing assignment with Clarke pivot charges gives core payoffs exactly
when removing any group costs at least the sum of its members’ separate welfare losses. -/
theorem vcg_core_iff (hg : Efficient (privateValue m v) g) (r : I → T)
    (hv : ∀ i b, 0 ≤ bids v r i b) :
    Core m (bids v r) (fun i => bids v r i (m (g r) i) - pivotCharge m v g i r)
      (∑ i, pivotCharge m v g i r) ↔ ASC m (bids v r) := by
  rw [(pivot_shares hg r).1, (pivot_shares hg r).2]
  exact marginal_core_iff hv

/-- For finitely many buyers reporting nonnegative real private bundle values over a finite
nonempty set of assignments, if removing each group costs at least the sum of its members’
separate welfare losses, optimal nonnegative personalized prices can match every Clarke pivot
charge on the bundles delivered by a welfare-maximizing rule. -/
theorem vcg_prices (hg : Efficient (privateValue m v) g) (r : I → T)
    (hv : ∀ i b, 0 ≤ bids v r i b) (asc : ASC m (bids v r)) :
    ∃ p, Optimal m (bids v r) (marginal m (bids v r)) (∑ i, pivotCharge m v g i r) p ∧
      ∀ i, p i (m (g r) i) = pivotCharge m v g i r := by
  have core := (vcg_core_iff hg r hv).mpr asc
  rw [(pivot_shares hg r).1] at core
  obtain ⟨p, op⟩ := (core_iff hv).mp core
  refine ⟨p, op, fun i => ?_⟩
  have a := ((support hv op (efficient_eq hg r)).1 i).1
  have b := congrFun (pivot_shares hg r).1 i
  exact sub_right_inj.mp (a.trans b.symm)

end
end Vohra.Efficiency.Packages
