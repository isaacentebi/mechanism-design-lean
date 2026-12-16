module

public import Vohra.IC.CountableMenu
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Vohra.IC.SplitExamples
noncomputable section

abbrev Punctured := {x : ℝ // x ≠ 0}

def value (t : Punctured) (a : Bool) := if a then t.val else (0 : ℝ)

/-- For two outcomes worth t and zero at each nonzero real private type t, offering both free
splits preferences by the sign of t, yet every rule admitting prices that make truth maximize
value minus price has unique price differences. -/
theorem pointwise_gap :
    PointwiseSplit value ∧
    ∀ g : Punctured → Bool, Implementable (table value g) → RevenueEquivalent (table value g) := by
  constructor
  · refine ⟨{true}, {false}, fun _ => 0, by simp, ?_, ?_, ?_⟩
    · intro t
      rcases lt_or_gt_of_ne t.property with h | h
      · refine ⟨-t.val / 2, by linarith, .inr ⟨false, rfl, ?_⟩⟩
        simp [value]
        linarith
      · refine ⟨t.val / 2, by linarith, .inl ⟨true, rfl, ?_⟩⟩
        simp [value]
        linarith
    · exact ⟨⟨1, one_ne_zero⟩, 1/2, by norm_num, true, rfl, by norm_num [value]⟩
    · exact ⟨⟨-1, by norm_num⟩, 1/2, by norm_num, false, rfl, by norm_num [value]⟩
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

def three (t : Fin 3) (a : Bool) : ℝ :=
  if a then t.val else if t = 0 then 0 else 1

def assigned (t : Fin 3) : Bool := decide (t ≠ 1)

private theorem flat (p : Fin 3 → ℝ) (hp : Honest (table three assigned) p)
    (t : Fin 3) : p t = p 0 := by
  have a := hp 0 1
  have b := hp 1 0
  norm_num [table, three, assigned] at a b
  fin_cases t
  · rfl
  · change p 1 = p 0
    linarith
  · exact taxation hp (s := 2) (t := 0) rfl

/-- For private values (0,0), (1,1) and (2,1) for outcomes a and b, assigning a, b and a
respectively makes equal prices the only truthful prices under value minus price, even though a
separate menu priced at (1/2,0) splits the types by a uniform positive margin. -/
theorem fixed_rule :
    Function.Surjective assigned ∧ Split three (1/4) ∧ Implementable (table three assigned) ∧
      RevenueEquivalent (table three assigned) := by
  let r (a : Bool) : ℝ := if a then 1/2 else 0
  refine ⟨?_, ⟨{true}, {false}, r, by simp, ?_, ?_, ?_⟩, ⟨fun _ => 0, ?_⟩, ?_⟩
  · rintro (_|_)
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · intro t
    fin_cases t <;> norm_num [Wins, three, r]
  · exact ⟨2, true, rfl, by norm_num [three, r]⟩
  · exact ⟨0, false, rfl, by norm_num [three, r]⟩
  · intro t s
    fin_cases t <;> fin_cases s <;> norm_num [table, three, assigned]
  intro p q hp hq
  refine ⟨p 0 - q 0, fun t => ?_⟩
  rw [flat p hp t, flat q hq t]
  ring

end
end Vohra.IC.SplitExamples
