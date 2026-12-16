module

public import Vohra.CapacityMore.Priority
public import Vohra.CapacityMore.Interim

@[expose] public section

/-! The descending allocation is Borel measurable, including ties at
zero and ties that occur with positive probability. -/

namespace Vohra.Capacity.Priority
open MeasureTheory Set Finset
noncomputable section

variable {I X : Type} [Fintype I] [MeasurableSpace X] {w c : X → I → ℝ}

/-- Measurable scores and capacities give measurable quantities under the rule that serves nonnegative scores in descending order, giving higher capacities priority within each score. -/
theorem measurable (Q : ℝ) (hw : ∀ i, Measurable fun z => w z i)
    (hc : ∀ i, Measurable fun z => c z i) (i : I) :
    Measurable fun z => serve Q (w z) (c z) i := by
  let k := fun z => order (w z) (c z)
  have he (j : I) : MeasurableSet {z | k z j = k z i} := by
    simp only [k,order,Equiv.apply_eq_iff_eq,Prod.mk.injEq,ofPred_and]
    exact (measurableSet_eq_fun (hw j) (hw i)).inter (measurableSet_eq_fun (hc j) (hc i))
  have hl (j : I) : MeasurableSet {z | k z i < k z j} := by
    simp only [k,order,Prod.Lex.toLex_lt_toLex,ofPred_or,ofPred_and]
    exact (measurableSet_lt (hw i) (hw j)).union
      ((measurableSet_eq_fun (hw i) (hw j)).inter (measurableSet_lt (hc i) (hc j)))
  have cap (j : I) : Measurable (fun z => demand (k z j)) :=
    measurable_const.max (hc j)
  have hb : Measurable fun z => Knapsack.before demand (k z) (k z i) := by
    simp only [Knapsack.before,Knapsack.ahead, sum_filter]
    exact measurable_fun_sum _ fun j _ => Measurable.ite (hl j) (cap j) measurable_const
  have hn : Measurable fun z => ((Knapsack.tied (k z) (k z i)).card : ℝ) := by
    have eq (z : X) : ((Knapsack.tied (k z) (k z i)).card : ℝ) =
        ∑ j : I, if k z j = k z i then (1:ℝ) else 0 := by
      simp only [Knapsack.tied, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [eq]
    exact measurable_fun_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const (hw i))
    ((cap i).min ((measurable_const.max (measurable_const.fun_sub hb)).fun_div hn))
    measurable_const

end
end Vohra.Capacity.Priority
