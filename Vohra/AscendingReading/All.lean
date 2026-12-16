module

public import Vohra.Ascending.Four

@[expose] public section

/-! Theorem 5.4.5 and Lemma 5.4.6, pp. 97–99. A fixed priority and a unique
efficient split, both with and without permission to leave goods unsold. -/

namespace Vohra.AscendingReading
open Finset Ascending Efficiency.Packages
open Ascending.Four (Buyer Bundle Group)
open Items (held)
noncomputable section

/-- Each row gives the values of A (true), B (false) and AB in that order. -/
def bidsNat (honest : Bool) (i : Buyer) (b : Bundle) : ℕ :=
  let (a, c, pair) := ![(1,1,4), (1,4,5), (1,3,4), if honest then (3,1,4) else (2,1,3)] i
  if true ∈ b then (if false ∈ b then pair else a) else if false ∈ b then c else 0

def bidsAt (honest : Bool) (i : Buyer) (b : Bundle) : ℝ := bidsNat honest i b

/-- Restrict the 25 placements in Items.held to the 16 in which both goods are sold. -/
def full (a : Bool → Buyer) := held (fun g => some (a g))

def splitBoth (g : Bool) : Buyer := if g then 3 else 1

/-- Smallest groups first, with equal sizes ordered lexicographically by 0, 3, 1, 2. -/
def rank (K : Group) : ℕ :=
  16 * K.card + (if 0 ∈ K then 0 else 8) + (if 3 ∈ K then 0 else 4) +
    (if 1 ∈ K then 0 else 2) + (if 2 ∈ K then 0 else 1)

variable {A : Type} [Fintype A] [Nonempty A] (m : A → Buyer → Bundle)

def select (v : Buyer → Bundle → ℝ) : Policy Buyer Bundle :=
  fun p K => ∀ L, MinimalShortage m ∅ v p L → rank K ≤ rank L

private abbrev Table := Buyer → Bundle → ℕ
private abbrev Levels := Buyer → ℕ

private def total (v : Table) (s : Group) (a : A) := ∑ i ∈ s, v i (m a i)
private def best (v : Table) (s : Group) := univ.sup' univ_nonempty (total m v s)

private def start (h : Bool) (i : Buyer) := bidsNat h i univ
def ending : Buyer → ℕ := ![0,1,0,0]
private def cost (h : Bool) (u : Levels) (i : Buyer) (b : Bundle) := bidsNat h i b - u i
private def lower (u : Levels) (K : Group) (i : Buyer) := if i ∈ K then u i - 1 else u i

private abbrev serves (h : Bool) (u : Levels) (K : Group) :=
  ∃ a, total m (cost h u) univ a = best m (cost h u) univ ∧
    (∀ i, u i ≤ bidsNat h i (m a i) ∨ m a i = ∅) ∧
    ∀ i ∈ K, u i ≤ bidsNat h i (m a i)

/- Every earlier active group must be serviceable. This checks all one-buyer
deletions as well, since these always have a smaller rank. -/
private def checkStep (h : Bool) (u : Levels) (K : Group) : Bool :=
  decide ((∀ i ∈ K, 0 < u i) ∧ ¬serves m h u K ∧
    ∀ L : Group, rank L < rank K → (∀ i ∈ L, 0 < u i) → serves m h u L)

private def check (h : Bool) (u target : Levels) : List Group → Bool
  | [] => decide (∀ i, u i = target i)
  | K :: ks => checkStep m h u K && check h (lower u K) target ks

def rounds (h : Bool) : List Group :=
  [{0,3}, {1}, {2}, {0,3}, {1}, {2}, {0,3},
    if h then {0,3} else {0,1}, if h then {1,2} else {2}, {1,2}]

private theorem checks : ∀ h, check held h (start h) ending (rounds h) = true ∧
    check full h (start h) ending (rounds h) = true := by decide +kernel

/- The integer computation represents the actual auction. With surplus u, the
quote for b is max(value(b) − u, 0), so demand means value(b) ≥ u. -/

def posted (h : Bool) (u : Buyer → ℕ) (i : Buyer) (b : Bundle) : ℝ := ↑(bidsNat h i b - u i)

private theorem value_eq (v : Table) (s : Group) :
    value m (fun i b => (v i b : ℝ)) s = best m v s := by
  unfold value best
  rw [apply_sup'_eq_sup'_comp _ _ (Nat.cast_max (α := ℝ))]
  simp only [Function.comp_def, total, Nat.cast_sum]

variable {h : Bool} {u : Buyer → ℕ}

private theorem initial_price (h : Bool) : posted h (start h) = 0 := by
  have zero : ∀ t i b, cost t (start t) i b = 0 := by decide +kernel
  funext i b
  change (cost h (start h) i b : ℝ) = 0
  rw [zero, Nat.cast_zero]

private theorem net (h : Bool) (u : Levels) (i : Buyer) (b : Bundle) :
    bidsAt h i b - posted h u i b = (min (bidsNat h i b) (u i) : ℕ) := by
  change (bidsNat h i b : ℝ) - ↑(bidsNat h i b - u i) = _
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.cast_inj]
  omega

private theorem utility (le : u ≤ start h) (i : Buyer) : surplus (bidsAt h) (posted h u) i = u i := by
  have lo := net_le (bidsAt h) (posted h u) i univ
  rw [net, min_eq_right (show u i ≤ bidsNat h i univ from le i)] at lo
  obtain ⟨b, hb⟩ := demand_exists (bidsAt h) (posted h u) i
  unfold Demands at hb
  rw [net] at hb
  exact le_antisymm (hb.symm.trans_le (Nat.cast_le.mpr (min_le_right _ _))) lo

private theorem demands (le : u ≤ start h) (i : Buyer) (b : Bundle) :
    Demands (bidsAt h) (posted h u) i b ↔ u i ≤ bidsNat h i b := by
  rw [Demands, net, utility le, Nat.cast_inj, min_eq_right_iff]

private theorem supply (h : Bool) (u : Levels) (a : A) :
    Supplies m (posted h u) a ↔ total m (cost h u) univ a = best m (cost h u) univ := by
  change ((∑ i, (cost h u i (m a i) : ℝ)) = value m (fun i b => (cost h u i b : ℝ)) univ) ↔ _
  rw [value_eq, ← Nat.cast_sum, Nat.cast_inj]
  rfl

private theorem canServe (le : u ≤ start h) (K : Group) :
    CanServe m ∅ (bidsAt h) (posted h u) K ↔ serves m h u K := by
  simp only [CanServe, Compatible, supply, subset_iff, mem_served, demands le, serves, and_assoc]

private theorem adjust_eq (le : u ≤ start h) {K : Group} (act : ∀ i ∈ K, 0 < u i) :
    adjust (bidsAt h) (posted h u) K = posted h (lower u K) := by
  funext i b
  simp only [adjusted, increment, mem_demand, demands le]
  by_cases hi : i ∈ K
  · have := act i hi
    simp only [posted, lower, hi, ite_true]
    split <;> norm_cast <;> omega
  simp [posted, lower, hi]

private theorem selected {K : Group} (le : u ≤ start h) (ok : checkStep m h u K = true) :
    MinimalShortage m ∅ (bidsAt h) (posted h u) K ∧ select m (bidsAt h) (posted h u) K ∧
    adjust (bidsAt h) (posted h u) K = posted h (lower u K) := by
  simp only [checkStep, decide_eq_true_eq] at ok
  obtain ⟨act, bad, early⟩ := ok
  have active_iff (i : Buyer) : i ∈ active (bidsAt h) (posted h u) ↔ 0 < u i := by
    rw [mem_active, utility le, Nat.cast_pos]
  have earlier (L : Group) (lt : rank L < rank K) (sub : L ⊆ active (bidsAt h) (posted h u)) :=
    (canServe m le L).mpr (early L lt fun i hi => (active_iff i).mp (sub hi))
  have sub : K ⊆ active (bidsAt h) (posted h u) := fun i hi => (active_iff i).mpr (act i hi)
  have smaller : ∀ L : Group, ∀ i ∈ L, rank (L.erase i) < rank L := by decide +kernel
  have short : MinimalShortage m ∅ (bidsAt h) (posted h u) K :=
    ⟨sub, mt (canServe m le K).mp bad, fun i hi =>
      earlier _ (smaller _ i hi) ((erase_subset _ _).trans sub)⟩
  exact ⟨short, fun L hl => le_of_not_gt fun lt => hl.short (earlier _ lt hl.active),
    adjust_eq le act⟩

private theorem path {ks : List Group} {target : Buyer → ℕ} (le : u ≤ start h)
    (test : check m h u target ks = true) :
    Path m ∅ (bidsAt h) (select m (bidsAt h)) (posted h u) ks.length (posted h target) := by
  induction ks generalizing u with
  | nil =>
    simp only [check, decide_eq_true_eq] at test
    rw [funext test]
    exact .refl
  | cons K ks ih =>
    rw [check, Bool.and_eq_true] at test
    obtain ⟨short, first, changed⟩ := selected m le test.1
    have next : lower u K ≤ start h := by
      intro i
      simp only [lower]
      split
      · exact (Nat.sub_le _ _).trans (le i)
      exact le i
    have one := Path.refl.step short first
    rw [changed] at one
    rw [List.length_cons, Nat.add_comm]
    exact one.trans (ih next test.2)

/-- In both four-buyer profiles values are normalized nonnegative integers that rise strictly
with inclusion, so at zero prices everyone is active and demands only the pair of goods. -/
theorem initial_demand (h : Bool) :
    Market held ∅ (bidsAt h) ∧ (∀ i, StrictMono (bidsAt h i)) ∧
    active (bidsAt h) 0 = univ ∧ (∀ i, demand (bidsAt h) 0 i = {univ}) := by
  have strict : ∀ t i, ∀ b c : Bundle, b < c → bidsNat t i b < bidsNat t i c := by decide +kernel
  have pos : ∀ t i, 0 < start t i := by decide +kernel
  have only : ∀ t i b, start t i ≤ bidsNat t i b ↔ b = univ := by decide +kernel
  refine ⟨⟨⟨fun _ _ => Nat.cast_nonneg _, fun i => by simp [bidsAt, bidsNat]⟩,
    fun i b => ⟨bidsNat h i b, by simp [bidsAt]⟩, discard_goods⟩,
    fun i b c lt => Nat.cast_lt.mpr (strict h i b c lt), ?_, ?_⟩
  · ext i
    rw [← initial_price h, mem_active, utility le_rfl, Nat.cast_pos]
    exact iff_of_true (pos h i) (mem_univ i)
  · intro i
    ext b
    rw [← initial_price h, mem_demand, demands le_rfl, mem_singleton]
    exact only h i b

private def losses (h : Bool) : Levels := ![0,1,0,if h then 2 else 1]

private abbrev benchmark (h : Bool) :=
  (∀ i, losses h i + best m (bidsNat h) (univ.erase i) = best m (bidsNat h) univ) ∧
  (∀ s : Group, (∑ i ∈ univ \ s, losses h i) + best m (bidsNat h) s ≤ best m (bidsNat h) univ)

private theorem benchmarks : ∀ h, benchmark held h ∧ benchmark full h := by decide +kernel

private theorem substitutes (ok : benchmark m h) :
    ASC m (bidsAt h) ∧ (∀ i, marginal m (bidsAt h) i = losses h i) := by
  have worth (s : Group) : value m (bidsAt h) s = best m (bidsNat h) s := value_eq m _ _
  have eq (i : Buyer) : marginal m (bidsAt h) i = losses h i := by
    rw [marginal, worth, worth, sub_eq_iff_eq_add', ← Nat.cast_add, Nat.cast_inj, add_comm]
    exact (ok.1 i).symm
  refine ⟨fun s => ?_, eq⟩
  simp only [eq, worth, le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]
  exact ok.2 s

/-- At either report, allowing goods to go unsold or requiring both to sell, each group's
removal costs at least the sum of its members' individual welfare losses as in (5.4). -/
theorem both_asc (h : Bool) : ASC held (bidsAt h) ∧ ASC full (bidsAt h) :=
  ⟨(substitutes held (benchmarks h).1).1, (substitutes full (benchmarks h).2).1⟩

/-- Although the honest four-buyer market satisfies (5.4), buyer 3 adds two units of value
when joining last and nothing when joining buyer 0 alone. -/
theorem smaller_coalition :
    let v := bidsAt true
    ASC held v ∧ marginal held v 3 = 2 ∧ value held v {0,3} - value held v {0} = 0 ∧
    ¬LastContribution held v 3 := by
  have loss : marginal held (bidsAt true) 3 = 2 := by
    rw [(substitutes held (benchmarks true).1).2]
    norm_num [losses]
  have adds : value held (bidsAt true) {0,3} - value held (bidsAt true) {0} = 0 := by
    rw [sub_eq_zero]
    change value held (fun i b => (bidsNat true i b : ℝ)) _ =
      value held (fun i b => (bidsNat true i b : ℝ)) _
    rw [value_eq, value_eq, Nat.cast_inj]
    decide +kernel
  refine ⟨(both_asc true).1, loss, adds, fun low => ?_⟩
  have le := low {0} (by decide +kernel)
  rw [loss, show insert (3 : Buyer) {0} = ({0,3} : Group) by decide +kernel, adds] at le
  norm_num at le

def beforeLast : Buyer → ℕ := ![0,2,1,0]

/-- In the honest four-buyer run after nine raises, exactly buyers 1 and 2 earn more than
their contributions and face the last raise, yet a compatible seller optimum serves buyers
0, 1 and 3 while buyer 3 earns zero against a contribution of two. -/
theorem last_raise :
    let v := bidsAt true
    let p := posted true beforeLast
    Path held ∅ v (select held v) 0 9 p ∧
    MinimalShortage held ∅ v p {1,2} ∧ select held v p {1,2} ∧
    adjust v p {1,2} = posted true ending ∧
    (∀ i, marginal held v i < surplus v p i ↔ i ∈ ({1,2} : Group)) ∧
    Compatible held ∅ v p Four.split ∧ served held v p Four.split = {0,1,3} ∧
    surplus v p 3 = 0 ∧ marginal held v 3 = 2 := by
  have le : beforeLast ≤ start true :=
    (by decide +kernel : ∀ i, beforeLast i ≤ start true i)
  have reached := path held le_rfl (by decide +kernel :
    check held true (start true) beforeLast ((rounds true).take 9) = true)
  rw [initial_price] at reached
  obtain ⟨bad, first, change⟩ := selected held (K := {1,2}) le (by decide +kernel)
  have eq : lower beforeLast {1,2} = ending :=
    funext (by decide +kernel : ∀ i, lower beforeLast {1,2} i = ending i)
  rw [eq] at change
  have loss := (substitutes held (benchmarks true).1).2
  refine ⟨reached, bad, first, change, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [loss, utility le, Nat.cast_lt]
    decide +kernel
  · simp only [Compatible, supply, mem_served, demands le]
    decide +kernel
  · ext i
    rw [mem_served, demands le]
    revert i
    decide +kernel
  · rw [utility le]
    norm_num [beforeLast]
  · exact smaller_coalition.2.1

/- The ranking is strict, so two runs of the same length reach the same prices.
A clearing run cannot be a proper prefix of a longer one. -/

variable {v p q : Buyer → Bundle → ℝ} {n t : ℕ} {a z : A}

private theorem deterministic (left : Path m ∅ v (select m v) 0 n p)
    (right : Path m ∅ v (select m v) 0 n q) : p = q := by
  have inj : ∀ K L, rank K = rank L → K = L := by decide +kernel
  induction left generalizing q with
  | refl =>
    cases right
    rfl
  | @step _ _ K _ short first ih =>
    cases right with
    | @step _ _ L prev short' first' =>
      obtain rfl := ih prev
      rw [inj K L (le_antisymm (first L short') (first' K short))]

private theorem final_price (left : Path m ∅ v (select m v) 0 n p)
    (clear : Clears m v p a) (right : Path m ∅ v (select m v) 0 t q) (le : n ≤ t) : p = q := by
  induction right with
  | refl =>
    obtain rfl : n = 0 := by omega
    exact deterministic m left .refl
  | @step t q K prev short first ih =>
    by_cases lt : n ≤ t
    · obtain rfl := ih lt
      have all (i : Buyer) := mem_served.mpr (clear.2 i)
      exact (short.short ⟨a, ⟨clear.1, fun i => .inl (all i)⟩, fun i _ => all i⟩).elim
    obtain rfl : n = t + 1 := by omega
    exact deterministic m left (prev.step short first)

private abbrev outcome [DecidableEq A] (h : Bool) (z : A) :=
  total m (cost h ending) univ z = best m (cost h ending) univ ∧
  (∀ i, ending i ≤ bidsNat h i (m z i)) ∧
  (∀ a, best m (bidsNat h) univ = total m (bidsNat h) univ a ↔ a = z)

private theorem outcomes : ∀ h, outcome held h Four.split ∧ outcome full h splitBoth := by
  decide +kernel

/-- This split uniquely maximizes welfare and is the only possible finish under the ranking. -/
def UniqueRun (h : Bool) (z : A) :=
  Path m ∅ (bidsAt h) (select m (bidsAt h)) 0 10 (posted h ending) ∧
  (∀ p a, Finished m ∅ (bidsAt h) (select m (bidsAt h)) p a ↔ p = posted h ending ∧ a = z) ∧
  (∀ a, value m (bidsAt h) univ = ∑ i, bidsAt h i (m a i) ↔ a = z)

private theorem run [DecidableEq A] (test : check m h (start h) ending (rounds h) = true)
    (ok : outcome m h z) : UniqueRun m h z := by
  have reached := path m le_rfl test
  rw [initial_price] at reached
  have le : ending ≤ start h := (by decide +kernel : ∀ t i, ending i ≤ start t i) h
  have clear : Clears m (bidsAt h) (posted h ending) z :=
    ⟨(supply m _ _ _).mpr ok.1, fun i => (demands le _ _).mpr (ok.2.1 i)⟩
  have one (a : A) : value m (bidsAt h) univ = ∑ i, bidsAt h i (m a i) ↔ a = z := by
    rw [show value m (bidsAt h) univ = best m (bidsNat h) univ from value_eq m _ _]
    simp only [bidsAt, ← Nat.cast_sum, Nat.cast_inj]
    exact ok.2.2 a
  refine ⟨reached, ?_, one⟩
  intro p a
  constructor
  · rintro ⟨⟨n, left⟩, done⟩
    have eq : p = posted h ending := by
      rcases le_total n (rounds h).length with l | l
      · exact final_price m left done reached l
      exact (final_price m reached clear left l).symm
    subst p
    have norm : Normal ∅ (posted h ending) :=
      ⟨fun _ _ => Nat.cast_nonneg _, fun i => by simp [posted, bidsNat]⟩
    exact ⟨rfl, (one a).mp (done.optimal (initial_demand h).1.values norm).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨_, reached⟩, clear⟩

/-- With either bid by buyer 3 and fixed priority among the smallest eligible groups, ten
unit rounds from zero give A to buyer 3 and B to buyer 1 as the unique efficient and clearing
split under both assignment conventions. -/
theorem unique_run (h : Bool) : UniqueRun held h Four.split ∧ UniqueRun full h splitBoth :=
  ⟨run held (checks h).1 (outcomes h).1, run full (checks h).2 (outcomes h).2⟩

def reports (h : Bool) (i : Buyer) : Bool := if i = 3 then h else true

private theorem others (i : Buyer) (ne : i ≠ 3) : bidsAt false i = bidsAt true i := by
  have same : ∀ j, j ≠ 3 → ∀ b, bidsNat false j b = bidsNat true j b := by decide +kernel
  funext b
  rw [bidsAt, bidsAt, same i ne]

def pivot (z : A) (h : Bool) := pivotCharge m (fun i t => bidsAt t i) (fun _ => z) 3 (reports h)

private theorem pivot_eq (ok : benchmark m h) (done : UniqueRun m h z) (got : m z 3 = {true}) :
    pivot m z h = 1 := by
  let types := fun i t => bidsAt t i
  have profile : bids types (reports h) = bidsAt h := by
    funext i
    change bidsAt (reports h i) i = bidsAt h i
    by_cases same : i = 3
    · simp [reports, same]
    cases h <;> simp [reports, same, others i same]
  change value m (bids types (reports h)) (univ.erase 3) -
    (∑ i ∈ univ.erase 3, bids types (reports h) i (m z i)) = 1
  rw [profile]
  have loss := (substitutes m ok).2 3
  rw [marginal, (done.2.2 z).mpr rfl, value_split m _ 3, got] at loss
  have val : bidsAt h 3 {true} = (losses h 3 : ℝ) + 1 := by
    unfold bidsAt
    exact_mod_cast (by decide +kernel : ∀ t, bidsNat t 3 {true} = losses t 3 + 1) h
  linarith

/-- In the four-buyer auction satisfying (5.4) under either assignment convention, the fixed
priority makes buyer 3 pay 3 for A when honest and 2 with the lower bid, although the Clarke
pivot charge is 1 in both cases. -/
theorem overcharge (h : Bool) :
    (ASC held (bidsAt h) ∧ ASC full (bidsAt h)) ∧
    (UniqueRun held h Four.split ∧ UniqueRun full h splitBoth) ∧
    held Four.split 3 = {true} ∧ full splitBoth 3 = {true} ∧
    posted h ending 3 {true} = (if h then 3 else 2) ∧
    pivot held Four.split h = 1 ∧ pivot full splitBoth h = 1 := by
  have goods : held Four.split 3 = {true} ∧ full splitBoth 3 = {true} := by decide +kernel
  refine ⟨both_asc h, unique_run h, goods.1, goods.2, ?_,
    pivot_eq held (benchmarks h).1 (unique_run h).1 goods.1,
    pivot_eq full (benchmarks h).2 (unique_run h).2 goods.2⟩
  cases h <;> norm_num [posted, bidsNat, ending]

/-- With the other three buyers sincere, the same fixed priority and a unique efficient split
under both reports satisfying (5.4), consistently lowering the bids for A and AB by one keeps
A and raises buyer 3's true value minus price from zero to one. -/
theorem profitable_lie :
    (∀ i, i ≠ 3 → bidsAt false i = bidsAt true i) ∧
    (∀ h, ASC held (bidsAt h) ∧ ASC full (bidsAt h)) ∧
    (∀ h, UniqueRun held h Four.split ∧ UniqueRun full h splitBoth) ∧
    bidsAt true 3 {true} - posted true ending 3 {true} = 0 ∧
    bidsAt true 3 {true} - posted false ending 3 {true} = 1 := by
  refine ⟨others, both_asc, unique_run, ?_⟩
  norm_num [bidsAt, posted, bidsNat, ending]

end
end Vohra.AscendingReading
