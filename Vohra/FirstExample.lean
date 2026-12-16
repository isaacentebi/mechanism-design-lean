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

/-- Example 1. The two independent uniform values on the unit interval
have total probability one and give the lower rectangle ending at x,y
probability x times y. -/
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

/-- With either private value axis in Example 1 the dot product gives
the bidder's value times her own winning probability. -/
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

/-- The good is always allocated, and each tie gives the two bidders
equal chances. -/
theorem allocation (s : Bool → Move) :
    (∀ i, play s i ∈ Icc (0:ℝ) 1) ∧ play s false + play s true = 1 ∧
    (s false = s true → play s false = 1/2 ∧ play s true = 1/2) := by
  simp only [play, Bool.not_false, Bool.not_true, Bool.forall_bool]
  cases s false <;> cases s true <;> norm_num [chance]

/-- Against an opponent who imitates a fixed move, a positive-value
bidder can strictly improve by playing the move that defeats it. -/
theorem better (t : Bid) (pos : 0 < t.val) (m : Move) :
    t.val * chance m m < t.val * chance (beats m) m := by
  cases m <;> norm_num [chance, beats] <;> linarith

/-- With all unit-interval private values and risk-neutral utility,
no profile of pure strategies in Example 1 is dominant. -/
theorem no_dominant (σ : Strategies (fun _ : Bool => Bid) (fun _ => Move)) :
    ¬ Dominant utility play σ := by
  let t : Bid := ⟨1,by simp⟩
  let m := σ false t
  intro h
  have k := h false t (fun _ => m) (beats m)
  simp [value, play, Function.update] at k
  exact (not_le_of_gt (better t (by simp [t]) m)) k

/-- Each action wins with probability one half against a uniformly
random independent opposing action, counting a tie as half a win. -/
theorem uniform_response (m : Move) :
    (chance m rock + chance m paper + chance m scissors)/3 = 1/2 := by
  cases m <;> norm_num [chance]

end
end Vohra.FirstExample
