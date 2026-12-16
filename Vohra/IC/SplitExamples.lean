module

public import Vohra.IC.Split
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Vohra.IC.SplitExamples
noncomputable section

abbrev Punctured := {x : ℝ // x ≠ 0}

def value (t : Punctured) (a : Bool) := if a then t.val else (0 : ℝ)

/-- Without a uniform margin, the sign of a nonzero real value splits a menu
into two strict preference regions even though every implementable allocation
on these types has unique quasilinear payments up to a constant. -/
theorem pointwise_gap :
    Split value 0 ∧
    ∀ g : Punctured → Bool, Implementable (table value g) → RevenueEquivalent (table value g) := by
  constructor
  · refine ⟨{true}, {false}, fun _ => 0, by simp, ?_, ?_, ?_⟩
    · intro t
      rcases lt_or_gt_of_ne t.property with h | h
      · right
        exact ⟨false, rfl, by simp [value, h]⟩
      · left
        exact ⟨true, rfl, by simp [value, h]⟩
    · exact ⟨⟨1, one_ne_zero⟩, true, rfl, by simp [value]⟩
    · exact ⟨⟨-1, by norm_num⟩, false, rfl, by simp [value]⟩
  apply all_revenue_iff.mpr
  rintro ⟨δ, pos, L, R, r, _, all, ⟨_, a, ha, _⟩, ⟨_, b, hb, _⟩⟩
  have close : ∃ t : Punctured, r true - r false - δ ≤ t.val ∧ t.val ≤ r true - r false + δ := by
    by_cases h : r true - r false = 0
    · exact ⟨⟨δ / 2, by linarith⟩, by dsimp; constructor <;> linarith⟩
    · exact ⟨⟨_, h⟩, by dsimp; constructor <;> linarith⟩
  obtain ⟨t, low, high⟩ := close
  have bound (c d : Bool) : value t c - r c ≤ value t d - r d + δ := by
    cases c <;> cases d <;> simp only [value, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  rcases all t with ⟨c, _, k⟩ | ⟨c, _, k⟩
  · exact (bound c b).not_gt (k b hb)
  · exact (bound c a).not_gt (k a ha)

def matchValue (t a : Bool) : ℝ := if t = a then 1 else 0

/-- Two types who value different outcomes at one and the other at zero can
be uniformly separated, yet the particular rule always giving the first
outcome is implementable and has unique prices up to a constant. -/
theorem fixed_rule :
    Split matchValue (1/2) ∧ Implementable (table matchValue (fun _ => true)) ∧
      RevenueEquivalent (table matchValue (fun _ => true)) := by
  refine ⟨⟨{true}, {false}, fun _ => 0, by simp, ?_, ?_, ?_⟩, ⟨fun _ => 0, fun _ _ => le_rfl⟩, ?_⟩
  · intro t
    cases t
    · exact .inr ⟨false, rfl, by norm_num [matchValue]⟩
    exact .inl ⟨true, rfl, by norm_num [matchValue]⟩
  · exact ⟨true, true, rfl, by norm_num [matchValue]⟩
  · exact ⟨false, false, rfl, by norm_num [matchValue]⟩
  intro p q hp hq
  refine ⟨p true - q true, fun t => ?_⟩
  rw [taxation hp (s := t) (t := true) rfl, taxation hq (s := t) (t := true) rfl]
  ring

end
end Vohra.IC.SplitExamples
