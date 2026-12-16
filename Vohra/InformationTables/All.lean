module

import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.Int.Repr

public import Vohra.InformationTables.Checks
public import Vohra.InputTables.Format

@[expose] public section

/-! Exact checker inputs for Example 13, with one common allocation and three charge tables. -/

namespace Vohra.InformationTables

def file (p : Profiles.Charges 2 3) : String :=
  InputTables.full !["A","B"] !["0","1","2"] !["none","A","B","split"] market p

/-- With two bidders and three reports, the values, outcomes and base charges at all nine
profiles reproduce the checked-in base file exactly. -/
theorem base_file : file base = (include_str "../../examples/13-base.txt") := by decide +kernel

/-- With two bidders and three reports, the values, outcomes and shifted charges at all nine
profiles reproduce the checked-in shifted file exactly. -/
theorem shifted_file : file shifted = (include_str "../../examples/13-shifted.txt") := by decide +kernel

/-- With two bidders and three reports, the values, outcomes and flat charges at all nine
profiles reproduce the checked-in flat file exactly. -/
theorem flat_file : file flat = (include_str "../../examples/13-flat.txt") := by decide +kernel

end Vohra.InformationTables
