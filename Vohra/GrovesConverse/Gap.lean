module

public import Vohra.GrovesConverse.Charges

@[expose] public section

/-! Page 80. The efficient winner on a disconnected grid admits a
whole interval of truthful charges. Only the pivot charge lies in
that interval when losing is free and the rival pays zero. -/

namespace Vohra.GrovesConverse.Gap
open Efficiency Function IC
noncomputable section

/-- The first buyer has value 0 or 2 and the second always values the
good at 1. Outcome true gives the good to the first buyer. -/
def val (i t a : Bool) : ℝ :=
  if i then (if a then 0 else 1) else (if a && t then 2 else 0)

def rule (r : Bool → Bool) := r false

def bill (c : ℝ) (i : Bool) (r : Bool → Bool) : ℝ :=
  if !i && r false then c else 0

/-- Giving the first buyer the good only at value 2 always maximizes the
sum of private values when the rival values it at 1 and the low value is 0. -/
theorem efficient : Efficient val rule := by
  intro r a
  cases h : r false <;> cases a <;> norm_num [welfare,Fintype.sum_bool,rule,val,h]

/-- With private values 0 or 2 against a rival worth 1, giving the first
buyer the good on a high report makes honesty weakly dominant exactly
for charges between 0 and 2 when only a winning first buyer pays. -/
theorem truthful_iff (c : ℝ) : DSIC val rule (bill c) ↔ c ∈ Set.Icc (0:ℝ) 2 := by
  constructor
  · intro h
    have hl := h false (fun _ => false) false true
    have hu := h false (fun _ => false) true false
    simp [slice,table,val,rule,bill] at hl hu
    exact ⟨hl,hu⟩
  · intro hc i r t s
    cases i <;> cases t <;> cases s <;>
      simp [slice,table,val,rule,bill] <;> linarith [hc.1,hc.2]

private theorem other (i : Bool) (r : Bool → Bool) (a : Bool) :
    others val i r a = val (!i) (r (!i)) a := by
  rw [others, show Finset.univ.erase i = {(!i)} by cases i <;> decide,Finset.sum_singleton]

/-- With private values 0 or 2 against a rival worth 1 and only the
winning first buyer paying, the efficient rule uses Groves charges
exactly when the winner’s charge to that buyer is 1. -/
theorem groves_iff (c : ℝ) : IsGroves val rule (bill c) ↔ c = 1 := by
  constructor
  · rintro ⟨H,hH,he⟩
    let r : Bool → Bool := fun _ => false
    have hh := congrFun (congrFun he false) (update r false true)
    have hl := congrFun (congrFun he false) r
    simp [groves,other,rule,val,bill,hH false r true] at hh
    simp [groves,other,rule,val,bill,r] at hl
    unfold r at hh
    linarith
  rintro rfl
  refine ⟨fun i r => if i then (if r false then 2 else 0) else 1,?_,?_⟩
  · intro i r t
    cases i <;> simp
  · funext i r
    cases i <;> cases h : r false <;> norm_num [bill,groves,other,val,rule,h]

/-- On this two-value private grid the efficient rule admits truthful
bills outside the Groves family and therefore does not have uniquely
determined truthful price differences. -/
theorem counterexample :
    DSIC val rule (bill 0) ∧ ¬ IsGroves val rule (bill 0) ∧ ¬ UniqueDifferences val rule := by
  have ht := (truthful_iff 0).mpr (by norm_num)
  have hn : ¬ IsGroves val rule (bill 0) := by rw [groves_iff]; norm_num
  exact ⟨ht,hn,fun hu => hn ((dsic_iff efficient hu).mp ht)⟩

end
end Vohra.GrovesConverse.Gap
