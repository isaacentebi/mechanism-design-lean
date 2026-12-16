module

public import Vohra.Revelation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Chapter 2, page 21. Two privately valued axes and an indirect
mechanism with three possible actions and a fair lottery on ties. -/
namespace Vohra.FirstExample
open MeasureTheory Set Revelation
noncomputable section

abbrev Bid := ↥(Icc (0:ℝ) 1)

def uniform : Measure ℝ := volume.restrict (Icc 0 1)
def joint : Measure (ℝ × ℝ) := uniform.prod uniform

instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Icc]

/-- For two independent uniform values on [0,1] and any thresholds x and y in [0,1], the total
probability is one and the probability that the first value is at most x and the second at
most y is x times y (Example 1). -/
theorem prior (x y : Bid) :
    joint univ = 1 ∧ joint (Iic x.val ×ˢ Iic y.val) = ENNReal.ofReal (x.val * y.val) := by
  have law (t : Bid) : uniform (Iic t.val) = ENNReal.ofReal t.val := by
    have e : Iic t.val ∩ Icc (0:ℝ) 1 = Icc 0 t.val := by
      ext z
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans t.property.2⟩⟩
    rw [uniform, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero]
  exact ⟨by simp [joint], by rw [joint, Measure.prod_prod, law, law, ENNReal.ofReal_mul x.property.1]⟩

def axis (i : Bool) (x : ℝ) : Bool → ℝ := fun j => if i = j then x else 0

def utility : Values (fun _ : Bool => Bid) (Bool → ℝ) :=
  fun i t a => ∑ j : Bool, axis i t.val j * a j

/-- For either of two bidders with private value in [0,1], zero value for losing and no
payments, the linear payoff from any allocation vector is the bidder’s value times their own
share (Example 1). -/
theorem value (i : Bool) (t : Bid) (a : Bool → ℝ) :
    utility i t a = t.val * a i := by
  simp [utility, axis, ite_mul]

inductive Move
  | rock | paper | scissors

open Move

def beats : Move → Move
  | rock => paper
  | paper => scissors
  | scissors => rock

def chance : Move → Move → ℝ
  | rock, scissors | scissors, paper | paper, rock => 1
  | rock, rock | paper, paper | scissors, scissors => 1/2
  | _, _ => 0

def play (s : Bool → Move) : Bool → ℝ := fun i => chance (s i) (s (!i))

/-- When two bidders play rock, paper, scissors for one object and split ties equally, each
winning probability lies between zero and one, the two sum to one and each is one half on a
tie. -/
theorem allocation (s : Bool → Move) :
    (∀ i, play s i ∈ Icc (0:ℝ) 1) ∧ play s false + play s true = 1 ∧
    (s false = s true → play s false = 1/2 ∧ play s true = 1/2) := by
  simp only [play, Bool.not_false, Bool.not_true, Bool.forall_bool]
  cases s false <;> cases s true <;> norm_num [chance]

/-- For a risk-neutral bidder valuing a win at a positive amount at most 1 and a loss at zero,
beating a known rock, paper, scissors move gives strictly higher expected payoff than tying it
when ties split the chance equally and no money changes hands. -/
theorem better (t : Bid) (pos : 0 < t.val) (m : Move) :
    t.val * chance m m < t.val * chance (beats m) m := by
  cases m <;> norm_num [chance, beats] <;> linarith

/-- When two risk-neutral bidders play rock, paper, scissors for one object without payments,
ties are settled by a fair draw and each bidder can value a win anywhere in [0,1] and a loss
at zero, no pair of pure strategies is weakly dominant (Example 1). -/
theorem no_dominant (σ : Strategies (fun _ : Bool => Bid) (fun _ => Move)) :
    ¬ Dominant utility play σ := by
  let t : Bid := ⟨1,by simp⟩
  let m := σ false t
  intro h
  have k := h false t (fun _ => m) (beats m)
  simp [value, play, Function.update] at k
  exact (not_le_of_gt (better t (by simp [t]) m)) k

/-- In rock, paper, scissors with ties settled by a fair draw, every fixed move wins with
probability one half against an opponent choosing each of the three moves with equal
probability. -/
theorem uniform_response (m : Move) :
    (chance m rock + chance m paper + chance m scissors)/3 = 1/2 := by
  cases m <;> norm_num [chance]

end
end Vohra.FirstExample
