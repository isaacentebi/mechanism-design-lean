module

public import Vohra.Recipe.Protocol
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A two-question example isolating the last inference of §5.7.
One bidder gets a single good, with ties going to the second bidder.
The seller asks both bidders whether they strictly want to buy at 1,
then at 2. Bidders cannot see the other answers before replying. The
final charge is 2 or 3 for the winner and zero for the other bidder.
Only the treatment of inconsistent answers differs across protocols. -/

namespace Vohra.Recipe.Clock
open Efficiency Function Protocol
noncomputable section

abbrev Answers := Bool × Bool
abbrev History := Bool → Answers
abbrev Game := Protocol Bool Bool Bool (fun _ => Answers)

def amount (t : Bool) : ℝ := if t then 3 else 2
def value (i t a : Bool) : ℝ := if i = a then amount t else 0
def level (i : Bool) (r : Bool → Bool) : ℝ := amount (r (!i))

def reply (t : Bool) : Answers := (true,t)

/-- For each possible value, the two sincere answers demand the good
exactly at the quotes strictly below that value. -/
theorem sincere_answers (t : Bool) :
    ((reply t).1 = true ↔ 1 < amount t) ∧ ((reply t).2 = true ↔ 2 < amount t) := by
  cases t <;> norm_num [reply,amount]

def unusual (s : History) (i : Bool) : Bool := s i == (false,true)

def winner (bonus : Bool) (s : History) : Bool :=
  if bonus && unusual s false then false
  else if bonus && unusual s true then true
  else if (s false).2 && !(s true).2 then false else true

def quote (bonus : Bool) (s : History) : ℝ :=
  if bonus && (unusual s false || unusual s true) then 2
  else if (s false).2 && (s true).2 then 3 else 2

def game (bonus : Bool) : Game where
  bid _ := reply
  award := winner bonus
  bill i s := if winner bonus s = i then quote bonus s else 0

/-- At every complete answer profile under either rule, the winner
pays 2 or 3 and the other bidder pays zero. -/
theorem bills (b : Bool) (s : History) :
    ((game b).bill ((game b).award s) s = 2 ∨ (game b).bill ((game b).award s) s = 3) ∧
    (game b).bill (!(game b).award s) s = 0 := by
  simp only [game,ite_true]
  constructor
  · unfold quote
    split_ifs <;> simp
  · cases winner b s <;> simp

private theorem other (i : Bool) (r : Bool → Bool) (a : Bool) :
    others value i r a = value (!i) (r (!i)) a := by
  have he : Finset.univ.erase i = {(!i)} := by cases i <;> decide
  rw [others,he,Finset.sum_singleton]

/-- At all sincere profiles of two private-value buyers with values
2 or 3, both two-question rules maximize total value and charge each
buyer the VCG externality. -/
theorem pivotal (b : Bool) : (game b).Pivotal value level := by
  constructor
  · intro r a
    cases hx : r false <;> cases hy : r true <;> cases a <;>
      norm_num [welfare,Fintype.sum_bool,choice,sincere,game,reply,winner,unusual,
        value,amount,hx,hy]
  · intro i r
    refine ⟨⟨!i,by rw [other]; simp [value,level]⟩,?_⟩
    rintro _ ⟨a,rfl⟩
    rw [other]
    simp only [value,level,amount]
    split_ifs <;> norm_num
  · intro i r
    rw [groves,other]
    cases i <;> cases hx : r false <;> cases hy : r true <;>
      norm_num [choice,sincere,game,reply,winner,unusual,quote,value,level,amount,hx,hy]

/-- Neither private-value buyer loses money by participating when both
sincerely answer the two questions, whichever rule handles inconsistent
answers and whichever of the two values each buyer has. -/
theorem participation (b i : Bool) (r : Bool → Bool) :
    0 ≤ (game b).payoff value i r ((game b).sincere r) := by
  rw [payoff,(pivotal b).charges]
  exact vcg_IR (pivotal b).efficient (pivotal b).level
    (by intro j t a; unfold value amount; split_ifs <;> norm_num) i r

/-- The two rules agree on the winner and both charges at every sincere
profile of the two bidders, each with a private value of 2 or 3. -/
theorem agree (r : Bool → Bool) :
    (game true).choice r = (game false).choice r ∧
    ∀ i, (game true).bill i ((game true).sincere r) =
      (game false).bill i ((game false).sincere r) := by
  simp [choice,sincere,game,reply,winner,unusual,quote]
  exact ⟨rfl,rfl⟩

/-- If only final answers determine the outcome and charge, reporting
sincerely is an ex-post Nash equilibrium for the two quasilinear buyers
whose values are 2 or 3, even when either may give any pair of answers. -/
theorem safe : (game false).ExPost value := by
  apply (pivotal false).ex_post
  intro i r s
  refine ⟨s.2,?_⟩
  have he (j : Bool) : ((game false).change i r s j).2 =
      ((game false).sincere (update r i s.2) j).2 := by
    by_cases h : j = i
    · subst j
      simp [change,sincere,game,reply]
    · simp [change,sincere,game,reply,h]
  have hw : winner false ((game false).change i r s) =
      winner false ((game false).sincere (update r i s.2)) := by
    simp only [winner,Bool.false_and,Bool.false_eq_true,ite_false,he]
  have hq : quote false ((game false).change i r s) =
      quote false ((game false).sincere (update r i s.2)) := by
    simp only [quote,Bool.false_and,Bool.false_eq_true,ite_false,he]
  exact ⟨hw,if_congr (iff_of_eq (congrArg (· = i) hw)) hq rfl⟩

def bothHigh : Bool → Bool := fun _ => true

/-- At values 3 and 3, giving priority to a refusal at 1 followed by
demand at 2 lets the first bidder turn a truthful loss of the auction
into a win at 2, raising value less charge from 0 to 1 with the other
bidder sincere, though neither type answers sincerely that way. -/
theorem profitable :
    let P := game true
    let h := P.change false bothHigh (false,true)
    P.choice bothHigh = true ∧ P.payoff value false bothHigh (P.sincere bothHigh) = 0 ∧
    P.award h = false ∧ P.bill false h = 2 ∧ P.payoff value false bothHigh h = 1 ∧
    ∀ t, P.bid false t ≠ (false,true) := by
  norm_num [change,payoff,choice,sincere,bothHigh,game,winner,quote,reply,unusual,value,amount]

/-- Giving priority to inconsistent answers defeats ex-post Nash sincerity
with two quasilinear buyers of values 2 or 3 despite efficient VCG results
on every sincere pair of answers. -/
theorem fails : ¬ (game true).ExPost value := by
  intro h
  have hl := h false bothHigh (false,true)
  rw [profitable.2.1,profitable.2.2.2.2.1] at hl
  norm_num at hl

end
end Vohra.Recipe.Clock
