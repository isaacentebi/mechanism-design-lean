module

public import Vohra.GrovesConverse.Domains
public import Vohra.GrovesConverse.Distance

@[expose] public section

/-! Page 80. The reversal of a shortest two-edge route need not
be shortest even when both sets of valuation vectors are convex.
The four outcomes have four different pairs of private values. -/

namespace Vohra.GrovesConverse.Reversal
open Efficiency Function IC Network
attribute [local instance] Network.complete
noncomputable section

inductive Outcome where
  | a | d | b | c
  deriving DecidableEq

open Outcome
abbrev D := Set.Icc (0:ℝ) 3

def own (t : D) : Outcome → ℝ
  | a => 0
  | d => 1
  | b => t
  | c => 2*t.val

def rival : Outcome → ℝ
  | a => 3
  | d => 2
  | b => 2
  | c => 0

def val (i : Bool) (t : D) := if i then rival else own t

def pick (t : D) : Outcome :=
  if t.val = 0 then a else if t.val < 1 then d else if t.val < 2 then b else c

def rule (r : Bool → D) := pick (r false)

/-- The possible valuation vectors of each of these two buyers form
a convex set, even though several reports lead to welfare ties. -/
theorem convex (i : Bool) : Convex ℝ (Set.range (val i)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ u v hu hv h
  have hm := convex_Icc (0:ℝ) 3 s.property t.property hu hv h
  refine ⟨⟨_,hm⟩,?_⟩
  ext j
  cases i <;> cases j <;> simp [val,own,rival] <;> linarith

/-- At every type pair the selected outcome maximizes the sum of
these two buyers’ private values. -/
theorem efficient : Efficient val rule := by
  intro r j
  rw [welfare,welfare,Fintype.sum_bool,Fintype.sum_bool]
  simp only [val,rule,pick,Bool.false_eq_true,ite_true,ite_false]
  split_ifs <;> cases j <;> simp [own,rival] <;> linarith

def z : D := ⟨0,by norm_num⟩
def one : D := ⟨1,by norm_num⟩
def two : D := ⟨2,by norm_num⟩
def profile : Bool → D := fun _ => z
abbrev Node := Available rule false profile
def node : D → Node := Set.rangeFactorization (offers rule false profile)
def w := weights val rule false profile

private theorem others_eq (j : Outcome) : others val false profile j = rival j := by
  rw [others, show Finset.univ.erase false = {true} by decide,Finset.sum_singleton]
  rfl

private theorem node_eq (t : D) : (node t).val = pick t := by
  simp [node,offers,rule]

private theorem menu : Menu (fun t (j : Node) => own t j.val) node
    (fun j => -rival j.val) := by
  intro t j
  have h := efficient (update profile false t) j.val
  rw [welfare_update,welfare_update,others_eq,others_eq] at h
  simpa only [val,Bool.false_eq_true,ite_false,node_eq,rule,update_self,sub_neg_eq_add] using h

private theorem lower (j k : Node) : rival j.val - rival k.val ≤ w j k := by
  have hh := potential efficient false profile
  have h := hh (i := j) (j := k) ()
  simp only [others_eq] at h
  change _ ≤ weights val rule false profile j k
  linarith

private theorem upper (s t : D) :
    w (node s) (node t) ≤ own t (node t).val - own t (node s).val :=
  csInf_le ⟨_,menu.bounds (node s) (node t)⟩ ⟨t,rfl,rfl⟩

private theorem direct : w (node one) (node z) = 0 := by
  apply le_antisymm
  · have h := upper one z
    norm_num [node_eq,pick,one,z,own] at h
    exact h
  change 0 ≤ sInf (differences (fun t (j : Node) => own t j.val) node (node one) (node z))
  refine le_csInf ?_ ?_
  · exact ⟨_,z,rfl,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  have he := congrArg Subtype.val ht
  simp only [node_eq] at he ⊢
  have h0 : t.val = 0 := by
    by_contra h
    simp [pick,z,h] at he
    split_ifs at he
  norm_num [pick,z,one,own,h0]

/-- For these two private-value buyers on a convex domain the distance
from A to C is 3 and the reverse distance is −3, while the path A–B–C
costs 3 and its reversal costs at least −2. -/
theorem reversed_path :
    dist w (node z) (node two) = 3 ∧ dist w (node two) (node z) = -3 ∧
    w (node z) (node one) + w (node one) (node two) = 3 ∧
    -2 ≤ w (node two) (node one) + w (node one) (node z) := by
  have hd (s t : D) : dist w (node s) (node t) = rival (pick s) - rival (pick t) := by
    unfold w
    rw [outcome_distance efficient (convex_unique convex),others_eq,others_eq,node_eq,node_eq]
  rw [hd,hd,direct]
  have h1 := lower (node z) (node one)
  have h2 := lower (node one) (node two)
  have h3 := lower (node two) (node one)
  have h4 := upper z one
  have h5 := upper one two
  norm_num [node_eq,pick,z,one,two,own,rival] at h1 h2 h3 h4 h5 ⊢
  constructor <;> linarith

end
end Vohra.GrovesConverse.Reversal
