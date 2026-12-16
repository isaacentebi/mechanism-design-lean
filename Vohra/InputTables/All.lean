module

-- Expose the standard decimal and string operations to kernel evaluation.
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.Int.Repr

public import Vohra.InputTables.Format
public import Vohra.Examples
public import Vohra.InterimProgram.Example
public import Vohra.Regret.Six
public import Vohra.Boundary.Witness
public import Vohra.BudgetLimit.Witness
public import Vohra.ProfileFour.All

@[expose] public section

/-! Lake tracks the examples directory as an input of this module.
A changed table therefore triggers new kernel checks on the next build. -/

namespace Vohra.InputTables
open Examples

/-- Example 11's three pure reports, their assigned outcomes and the typed value matrix reproduce the checked-in file exactly. -/
theorem example11 :
    short !["x", "y", "z"] !["a", "b", "c"] ex11 id =
      (include_str "../../examples/11.txt") := by decide +kernel

/-- Example 13's free exit, two positive reports and all expected values for the three chances of winning reproduce the checked-in table exactly. -/
theorem example13 :
    short !["out","1","2"] !["nothing","quarter","three-quarters"]
      InterimProgram.Example.rows id = (include_str "../../examples/13.txt") := by decide +kernel

def report5 (t : Fin 3) : String := s!"({(ex5Types t).1},{(ex5Types t).2})"

/-- For the three listed types in Example 5, labeling their assigned lotteries A, B and C reproduces every rational value and report in the file. -/
theorem example5 :
    short report5 !["A", "B", "C"] ex5 id =
      (include_str "../../examples/5.txt") := by decide +kernel

/-- The six additive types that attain the full-square bound in Example 5
and all their expected values for the six assigned lotteries reproduce the file exactly. -/
theorem example5_six :
    short Regret.Square.label !["A","B","C","D","E","F"] Regret.Square.six id =
      (include_str "../../examples/5-six.txt") := by decide +kernel

def outcome9 (i : Fin 2) : String :=
  match ex9Alloc i with
  | .a => "a"
  | .b => "b"

/-- For the two regions in Example 9, the outcome names from the allocation and all typed gross values reproduce the file exactly. -/
theorem example9 :
    short !["low", "high"] outcome9 ex9 id =
      (include_str "../../examples/9.txt") := by decide +kernel

/-- The five representative reports of the counterexample to Theorem 4.2.12 and their assigned outcomes and values reproduce the file exactly. -/
theorem boundary :
    short !["a", "b", "c", "d", "other"] !["A", "B", "C", "D", "outside"]
      Boundary.checkerTable id = (include_str "../../examples/4.2.12.txt") := by decide +kernel

open BudgetLimit.Uniform (reports tickets slice)

def budgetValue (t : Fin 3) (a : Fin 2) : ℚ := slice t (if a = 0 then 0 else 2)

def budgetGive (s : Fin 3) : Fin 2 := if tickets s = 0 then 0 else 1

/-- For the three reports against a rival bid of one half, merging the two losing columns preserves the entire gross value table of the continuous auction slice. -/
theorem budget_table : IC.table budgetValue budgetGive = slice := by
  funext t s
  revert t s
  decide +kernel

/-- The three rational reports and the loss and half-allocation values of the budget example reproduce the short file, whose charges are supplied separately. -/
theorem budget :
    short (fun t => toString (reports t)) !["lose", "half"] budgetValue budgetGive =
      (include_str "../../examples/6.30.txt") := by decide +kernel

def buyer (i : Fin 4) : String := "buyer" ++ toString i.val

def owner : Option (Fin 4) → String
  | none => "-"
  | some i => toString i.val

def placement (a : Fin 25) : String :=
  owner (ProfileFour.placement a true) ++ "+" ++ owner (ProfileFour.placement a false)

/-- The four-buyer counterexample to Lemma 5.4.6 reproduces all 25 placements, every value row, and the assigned outcome and all charges at each of the 16 profiles in the file. -/
theorem ascending :
    full buyer (fun t => toString t.val) placement ProfileFour.market ProfileFour.charges =
      (include_str "../../examples/5.4.6.txt") := by decide +kernel

end Vohra.InputTables
