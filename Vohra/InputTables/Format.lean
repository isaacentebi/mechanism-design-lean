module

public import Vohra.Profiles.Basic

@[expose] public section

/-! Exact text for the two input formats.  Fields use single spaces and
each row ends with a newline.  The short format takes any charges through
separate command-line arguments. -/

namespace Vohra.InputTables
open Profiles
variable {m n k : ℕ}

def lines (rows : List (List String)) : String :=
  rows.foldr (fun fields rest => String.intercalate " " fields ++ "\n" ++ rest) ""

def amounts (v : Fin k → ℚ) : List String := List.ofFn fun j => toString (v j)

/-- Each row gives the true type, the outcome assigned to that report and the exact gross values in outcome order. -/
def short (report : Fin n → String) (outcome : Fin k → String)
    (value : Fin n → Fin k → ℚ) (give : Fin n → Fin k) : String :=
  lines (List.ofFn outcome :: List.ofFn fun i =>
    report i :: outcome (give i) :: amounts (value i))

/-- The full format lists every agent's type values, then the outcome and charges at every report profile in the checker's enumeration. -/
def full (agent : Fin m → String) (report : Fin n → String) (outcome : Fin k → String)
    (market : Market m n k) (p : Charges m n) : String :=
  let headers := ["agents" :: List.ofFn agent, "types" :: List.ofFn report,
    "outcomes" :: List.ofFn outcome]
  let values := (List.finRange m).flatMap fun i => List.ofFn fun t =>
    "value" :: agent i :: report t :: amounts (market.value i t)
  let rules := (profiles m n).map fun r =>
    "rule" :: (List.ofFn (report ∘ r) ++ outcome (market.give r) :: amounts (fun i => p i r))
  lines (headers ++ [[]] ++ values ++ [[]] ++ rules)

end Vohra.InputTables
