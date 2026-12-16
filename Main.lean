module

public import Vohra.Examples
public import Vohra.Voluntary.Answer
meta import Vohra.Examples
meta import Vohra.Voluntary.Answer

open Vohra IC Checker Examples

private def fmtPrices {n : ℕ} (label : Fin n → String) (p : Fin n → ℚ) : String :=
  String.intercalate ", " ((List.finRange n).map fun i => s!"{label i} pays {p i}")

private def explainLie {n : ℕ} (U : Input n) (label : Fin n → String)
    (p : Fin n → ℚ) (m : Floyd.Move n) : String :=
  let (t,s) := m
  s!"Type {label t} gets {U t t - p t} by telling the truth and {U t s - p s} by reporting {label s}. The lie gains {gain U p t s}."

private def participation {n : ℕ} (U : Input n) (label : Fin n → String) (p : Fin n → ℚ) : IO Unit :=
  match optOut U p with
  | none => IO.println "Every type gets at least zero by participating truthfully."
  | some t => IO.println s!"Type {label t} gets {U t t - p t} when truthful and gains {p t - U t t} by opting out for zero."

private def showResult {n : ℕ} (U : Input n) (label : Fin n → String)
    (prices : Option (Fin n → ℚ) := none) : IO Unit := do
  let result := solveWithHighest U
  if let some p := prices then
    IO.println s!"Given prices · {fmtPrices label p}"
    let lie := match result with
      | .cycle _ moves _ => findLie U p moves
      | .payments _ _ => audit U p
    match lie with
    | none => IO.println "Honesty is optimal at these prices. Ties count."
    | some m => IO.println (explainLie U label p m)
    participation U label p
  match result with
  | .payments p best =>
    IO.println s!"Honesty is possible · {fmtPrices label p}"
    participation U label p
    if (List.finRange n).all (fun i => best i == p i) then
      IO.println "These are also the highest truthful charges that keep every type willing to participate."
    else
      IO.println s!"Highest truthful charges with voluntary participation · {fmtPrices label best}"
  | .cycle i moves w =>
    let reports := moves.map fun m => label m.2
    IO.println "No prices can make every type honest."
    IO.println s!"Reports · {String.intercalate " → " (label i :: reports)}"
    IO.println s!"Cycle cost {w}. The gains add to {-w} at any prices."
    if prices.isNone then
      IO.println "At zero prices"
      if let some m := findLie U (fun _ => 0) moves then
        IO.println (explainLie U label (fun _ => 0) m)

private def examples : IO Unit := do
  IO.println "Example 11 · page 71 · three pure types"
  showResult ex11 (fun i => #["x","y","z"][i.val])
  IO.println "\nExample 5 · page 50 · the three types on the printed cycle"
  showResult ex5 (fun i => #["(1,0)","(0,1/2)","(0,1)"][i.val])
  IO.println "\nExample 9 · page 65 · two valuation regions"
  showResult ex9 (fun i => #["low","high"][i.val])

private def parseNumber (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [whole] => if let some z := whole.toInt? then return z
  | [a,b] =>
    if let (some num, some den) := (a.toInt?, b.toInt?) then
      if den ≠ 0 then return Rat.divInt num den
  | _ => pure ()
  throw (IO.userError s!"Expected an integer or fraction with nonzero denominator, got '{s}'.")

private def numbers (n : ℕ) (xs : List String) : IO (Fin n → ℚ) := do
  let values := (← xs.mapM parseNumber).toArray
  if h : values.size = n then
    return fun i => values[i.val]'(h.symm ▸ i.isLt)
  throw (IO.userError s!"Expected {n} numbers, got {values.size}.")

private def fileDemo (file : String) (prices : List String) : IO Unit := do
  let raw ← IO.FS.readFile file
  let lines := (raw.splitOn "\n").map fun s =>
    (s.splitToList Char.isWhitespace).filter (· != "")
  let header :: data := lines.filter (!·.isEmpty)
    | throw (IO.userError "The first line should give the outcome names.")
  let names := header.toArray
  if !decide header.Nodup then
    IO.println "Repeated outcome names refer to the first matching column."
  let rows ← data.toArray.mapM fun row => do
    let label :: allocation :: entries := row
      | throw (IO.userError "Give a type name, assigned outcome and values for all outcomes.")
    let some j := names.finIdxOf? allocation
      | throw (IO.userError s!"Unknown outcome '{allocation}'.")
    return (label, j, ← numbers names.size entries)
  let p ← if prices.isEmpty then pure none else some <$> numbers rows.size prices
  let v (i : Fin rows.size) := rows[i.val].2.2
  let g (i : Fin rows.size) := rows[i.val].2.1
  let label (i : Fin rows.size) := rows[i.val].1
  let labels := if (rows.toList.map Prod.fst).Nodup then label
    else fun i => s!"#{i.val + 1}({label i})"
  showResult (table v g) labels p

public def main (args : List String) : IO Unit :=
  match args with
  | [] => examples
  | ["--help"] => IO.println "checkIC [table.txt [price ...]]\nFirst line lists outcomes. Each row gives type, assigned outcome and one value per outcome. Use integers or fractions."
  | file :: prices => fileDemo file prices
