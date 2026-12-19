module

public import Vohra.Examples
public import Vohra.Regret.Report
import Lean.Data.Json
import Vohra.Beliefs.All
import Vohra.Forecast.Panel
meta import Vohra.Examples
meta import Vohra.Regret.Report

open Vohra IC Checker Examples

private def fmtPrices {n : ℕ} (label : Fin n → String) (p : Fin n → ℚ) : String :=
  String.intercalate ", " ((List.finRange n).map fun i => s!"{label i} pays {p i}")

private def explainLie {n : ℕ} (U : Input n) (label : Fin n → String)
    (p : Fin n → ℚ) (m : Floyd.Move n) : String :=
  let (t,s) := m
  s!"Type {label t} gets {U t t - p t} by telling the truth and {U t s - p s} by reporting {label s}. The lie gains {gain U p t s}."

private def largestGain {n : ℕ} [NeZero n] (U : Input n) (label : Fin n → String)
    (p : Fin n → ℚ) (atPrices : String) : IO Unit := do
  let (t,s) := Regret.worst U p
  IO.println s!"Largest gain at {atPrices} · {gain U p t s} · {label t} reporting {label s} (payoff {U t t - p t} → {U t s - p s})"

private def participation {n : ℕ} (U : Input n) (label : Fin n → String) (p : Fin n → ℚ) : IO Unit :=
  match optOut U p with
  | none => IO.println "Every type gets at least zero by participating truthfully."
  | some t => IO.println s!"Type {label t} gets {U t t - p t} when truthful and gains {p t - U t t} by opting out for zero."

private def showResult {n : ℕ} (U : Input n) (label : Fin n → String)
    (prices : Option (Fin n → ℚ) := none) : IO Unit := do
  let result := Regret.assess U
  if let some p := prices then
    IO.println s!"Given prices · {fmtPrices label p}"
    let lie := match result with
      | .cycle c _ => findLie U p c.moves
      | .payments _ _ => audit U p
    match lie with
    | none => IO.println "Honesty is optimal at these prices. Ties count."
    | some m =>
      let _ : NeZero n := ⟨(Nat.zero_lt_of_lt m.1.isLt).ne'⟩
      IO.println (explainLie U label p m)
      largestGain U label p "the given prices"
    participation U label p
  match result with
  | .payments p best =>
    IO.println s!"Honesty is possible · {fmtPrices label p}"
    participation U label p
    if (List.finRange n).all (fun i => best i == p i) then
      IO.println "These are also the highest truthful charges that keep every type willing to participate."
    else
      IO.println s!"Highest truthful charges with voluntary participation · {fmtPrices label best}"
  | .cycle ⟨i,moves,w⟩ best =>
    let _ : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    let reports := moves.map fun m => label m.2
    IO.println "No prices can make every type honest."
    IO.println s!"Reports · {String.intercalate " → " (label i :: reports)}"
    IO.println s!"Cycle cost {w}. The gains add to {-w} at any prices."
    if prices.isNone then
      IO.println "At zero prices"
      if let some m := findLie U (fun _ => 0) moves then
        IO.println (explainLie U label (fun _ => 0) m)
      largestGain U label (fun _ => 0) "zero prices"
    IO.println s!"Smallest possible maximum gain from lying · {best.limit}"
    IO.println s!"Highest charges at that bound with nonnegative honest payoffs · {fmtPrices label best.prices}"
    largestGain U label best.prices "these charges"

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

private def fileRows (file : String) : IO (List (List String)) := do
  let raw ← IO.FS.readFile file
  let lines := (raw.splitOn "\n").map fun s =>
    (s.splitToList Char.isWhitespace).filter (· != "")
  return lines.filter (!·.isEmpty)

private def fileDemo (file : String) (prices : List String) : IO Unit := do
  let header :: data ← fileRows file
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

namespace FullMarket
open Vohra.Profiles

private structure Names (m n k : ℕ) where
  agents : Fin m → String
  types : Fin n → String
  outcomes : Fin k → String

variable {m n k : ℕ}

private def profileText (names : Names m n k) (r : Profile m n) : String :=
  "(" ++ String.intercalate ", " (List.ofFn fun i => s!"{names.agents i}={names.types (r i)}") ++ ")"

private def describeLie (names : Names m n k) (M : Market m n k) (p : Charges m n)
    (i : Fin m) (r : Profile m n) (s : Fin n) : IO Unit := do
  let u := payoff M p i r (r i)
  let v := payoff M p i r s
  let q := Function.update r i s
  IO.println s!"At {profileText names r}, {names.agents i} gains {v - u} by reporting {names.types s} instead of {names.types (r i)}."
  IO.println s!"  Honest · {names.outcomes (M.give r)}, charge {p i r}, payoff {u}"
  IO.println s!"  Lie    · {names.outcomes (M.give q)}, charge {p i q}, payoff {v}"

private def showSchedule (names : Names m n k) (p : Charges m n) : IO Unit := do
  let rows := (profiles m n).map fun r => (r, fmtPrices names.agents (fun i => p i r))
  if let (r,s) :: tail := rows then
    if tail.all (fun e => e.2 == s) then
      IO.println s!"  All profiles · {s}"
    else
      for (r,s) in (r,s) :: tail do
        IO.println s!"  {profileText names r} · {s}"

private def showGrade (names : Names m n k) (M : Market m n k) (p : Charges m n) : IO Unit := do
  let result := Regret.Full.grade M p
  IO.println s!"{m} agents · {n ^ m} report profiles · {k} feasible outcomes"
  match result.lie with
  | none => IO.println "Honesty passes. No unilateral misreport improves payoff."
  | some (i,r,s) =>
    IO.println "Honesty fails at the supplied charges. This is the most a lie can gain."
    describeLie names M p i r s
  match result.exit with
  | none => IO.println "Participation passes. Every truthful payoff is at least zero."
  | some (i,r) =>
    let u := payoff M p i r (r i)
    IO.println s!"Participation fails. At {profileText names r}, {names.agents i} gets {u} and gains {-u} by opting out for zero."
  match result.improvement with
  | none => IO.println "Efficiency passes. Total value is maximal at every profile."
  | some (r,a) =>
    let old := M.give r
    IO.println s!"Efficiency fails. At {profileText names r}, {names.outcomes old} gives total value {total M r old}. Switching to {names.outcomes a} gives {total M r a}."
  match Regret.Full.assess M with
  | some (i,r,⟨t,moves,w⟩,e) =>
    let labels := names.types t :: (moves.map fun b => names.types b.2)
    IO.println "No charges can make this allocation truthful."
    IO.println s!"Cycle for {names.agents i} starting at {profileText names r} · {String.intercalate " → " labels}"
    IO.println s!"Cycle cost {w}. The gains add to {-w} at any prices."
    if let some (a,b) := findLie (M.input i r) (schedule p i r) moves then
      IO.println "A profitable lie on this cycle at the supplied charges"
      describeLie names M p i (Function.update r i a) b
    let best := Regret.Full.readPrices (Regret.Full.store M e)
    IO.println s!"Smallest possible maximum gain from lying · {e}"
    IO.println "Highest charges at that bound with nonnegative honest payoffs"
    showSchedule names best
    if let some (a,q,b) := Regret.worstProfile M best then
      IO.println "A lie that gains the full amount at these charges"
      describeLie names M best a q b
  | none =>
    IO.println "Highest truthful and voluntary charges for this allocation"
    let best := Regret.Full.readPrices (Regret.Full.store M 0)
    showSchedule names best
    if result.improvement.isNone then
      if (cases m n).all (fun (i,r) => best i r == pivot M i r) then
        IO.println "These are also the VCG charges."
      else
        IO.println "VCG charges for this allocation"
        showSchedule names (pivot M)
        if let some (i,r) := refusal M (pivot M) then
          IO.println s!"At {profileText names r}, {names.agents i} would prefer to opt out under VCG."

private def header (label : String) (line : List String) : IO (Array String) := do
  let key :: names := line | throw (IO.userError s!"Expected {label}.")
  unless key == label && !names.isEmpty do
    throw (IO.userError s!"Expected {label} followed by names.")
  unless names.Nodup do throw (IO.userError s!"Please distinguish repeated names in {label}.")
  return names.toArray

open Lean (Json)

private def index (size : ℕ) (s : String) : IO (Fin size) := do
  if let some j := s.toNat? then
    if h : j < size then return ⟨j,h⟩
  throw (IO.userError s!"Expected a zero-based index below {size}, got '{s}'.")

-- Each belief row starts with the agent and true type, then repeats a probability
-- and a full profile. Beliefs.expected overwrites the agent's entry with each bid.
private def beliefJson (M : Market m n k) (p : Charges m n) (row : List String) : IO Json := do
  let a :: b :: rest := row
    | throw (IO.userError "Each belief needs an agent, a type and weighted profiles.")
  let i ← index m a
  let t ← index n b
  let fields := rest.toArray
  unless fields.size % (m + 1) == 0 do
    throw (IO.userError s!"Each probability must be followed by {m} report indices.")
  let states : List (ℚ × Profile m n) ← List.ofFnM (n := fields.size / (m + 1)) fun j => do
    let start := j.val * (m + 1)
    have hend : start + (m + 1) ≤ fields.size := by
      unfold start
      rw [← Nat.succ_mul]
      exact (Nat.le_div_iff_mul_le (by omega)).mp j.isLt
    let w ← parseNumber (fields[start]'(by omega))
    if w < 0 then throw (IO.userError "Probabilities must be nonnegative.")
    let r ← Vector.ofFnM (n := m) fun l => index n (fields[start + 1 + l.val]'(by omega))
    return (w, fun l => r[l.val])
  unless (states.map Prod.fst).sum == 1 do
    throw (IO.userError "The probabilities in each belief must sum to one.")
  let payoffs := List.ofFn fun s => toString (Beliefs.expected M p i t states s)
  let best := Beliefs.best M p i t states
  return json% {payoffs: $payoffs, best: $(best.val)}

-- Use zero-based indices for positions in the market headers and exact fractional
-- strings for monetary amounts. The text and JSON reports use the same checker.
private def gradeJson (M : Market m n k) (p : Charges m n) (beliefs : List Json) : Json :=
  let ids (r : Profile m n) := List.ofFn fun i => (r i).val
  let result := Regret.Full.grade M p
  let lie := result.lie.map fun (i,r,s) =>
    json% {agent: $(i.val), profile: $(ids r), report: $(s.val)}
  let refusal := result.exit.map fun (i,r) =>
    json% {agent: $(i.val), profile: $(ids r)}
  let improvement := result.improvement.map fun (r,a) =>
    json% {profile: $(ids r), outcome: $(a.val)}
  let (cycle, limit) := match Regret.Full.assess M with
    | none => (Json.null, (0 : ℚ))
    | some (i,r,⟨t,moves,w⟩,e) =>
      let reports := t.val :: moves.map (fun (b : Floyd.Move n) => b.2.val)
      (json% {agent: $(i.val), profile: $(ids r), reports: $reports, cost: $(toString w)}, e)
  let prices := Regret.Full.readPrices (Regret.Full.store M limit)
  let repair := (profiles m n).map fun r =>
    json% {profile: $(ids r), charges: $(List.ofFn fun i => toString (prices i r))}
  json% {lie: $lie, exit: $refusal, improvement: $improvement, cycle: $cycle,
    limit: $(toString limit), repair: $repair, beliefs: $beliefs}

private inductive Output where
  | text
  | json (beliefFile : Option String)

private def run (file : String) (output : Output := .text) : IO Unit := do
  let a :: b :: c :: rows ← fileRows file
    | throw (IO.userError "Give headers for agents, types and outcomes.")
  let agents ← header "agents" a
  let types ← header "types" b
  let outcomes ← header "outcomes" c
  let names : Names agents.size types.size outcomes.size :=
    ⟨fun i => agents[i.val], fun i => types[i.val], fun i => outcomes[i.val]⟩
  let mut entries : Std.HashMap (List String) (List String) := {}
  for row in rows do
    let size ← match row with
      | "value" :: _ => pure 3
      | "rule" :: _ => pure (agents.size + 1)
      | _ => throw (IO.userError "Each row must begin with value or rule.")
    let key := row.take size
    if entries.contains key then
      throw (IO.userError s!"Duplicate row '{String.intercalate " " key}'.")
    entries := entries.insert key (row.drop size)
  let getRow (key : List String) : IO (List String) := do
    let some r := entries.get? key
      | throw (IO.userError s!"Missing row '{String.intercalate " " key}'.")
    return r
  let values ← Vector.ofFnM (n := agents.size) fun i =>
    Vector.ofFnM (n := types.size) fun t => do
      numbers outcomes.size (← getRow ["value", names.agents i, names.types t])
  let rules ← Vector.ofFnM (n := types.size ^ agents.size) fun j => do
    let r : Profile agents.size types.size := decode j
    let key := "rule" :: List.ofFn (fun i => names.types (r i))
    let option :: charges ← getRow key
      | throw (IO.userError "Give the assigned outcome and each agent's charge.")
    let some z := outcomes.finIdxOf? option
      | throw (IO.userError s!"Unknown outcome '{option}'.")
    return (z, ← numbers agents.size charges)
  if entries.size != agents.size * types.size + types.size ^ agents.size then
    throw (IO.userError "Extra row with an unrecognized agent or report.")
  let M : Market agents.size types.size outcomes.size :=
    ⟨fun i t => values[i.val][t.val], fun r => rules[(encode r).val].1⟩
  let p : Charges agents.size types.size := fun i r => rules[(encode r).val].2 i
  match output with
  | .text => showGrade names M p
  | .json beliefFile =>
    let rows ← match beliefFile with
      | none => pure []
      | some path => fileRows path
    let beliefs ← rows.mapM (beliefJson M p)
    IO.println (gradeJson M p beliefs).compress

end FullMarket

private def panelReply (row : List String) : IO Lean.Json := do
  let [p,b,c] ← row.mapM parseNumber
    | throw (IO.userError "Each row needs a belief and two peer forecasts.")
  if [p,b,c].any (fun x => x < 0 || 1 < x) then
    throw (IO.userError "Probabilities must lie between zero and one.")
  let r := Forecast.Panel.reply p b c
  let gain := Forecast.Panel.shared p b c r - Forecast.Panel.shared p b c p
  let loss := Forecast.expected .brier p p - Forecast.expected .brier p r
  return json% {belief: $(toString p), best: $(toString r),
    before: $(toString (Forecast.Panel.pool p b c)), after: $(toString (Forecast.Panel.pool r b c)),
    gain: $(toString gain), loss: $(toString loss)}

public def main (args : List String) : IO Unit :=
  match args with
  | [] => examples
  | ["--panel", file] => do
    let replies ← (← fileRows file).mapM panelReply
    IO.println (Lean.toJson replies).compress
  | "--panel" :: _ => throw (IO.userError "Usage: checkIC --panel forecasts.txt")
  | ["--profiles", file] => FullMarket.run file
  | ["--profiles-json", file] => FullMarket.run file (.json none)
  | ["--profiles-json", file, beliefs] => FullMarket.run file (.json (some beliefs))
  | "--profiles-json" :: _ => throw (IO.userError "Usage: checkIC --profiles-json market.txt [beliefs.txt]")
  | ["--help"] => IO.println (String.intercalate "\n" [
      "checkIC [table.txt [price ...]]",
      "checkIC --profiles market.txt",
      "checkIC --profiles-json market.txt [beliefs.txt]",
      "checkIC --panel forecasts.txt",
      "Each row gives a belief and two peer forecasts for the same external binary event.",
      "Use integers or fractions. In a short table the first line lists outcomes.",
      "Each row gives type, assigned outcome and one value per outcome.",
      "Each belief row gives agent and true type, then one or more groups of a",
      "probability followed by all reports. Use zero-based indices."])
  | file :: prices => fileDemo file prices
