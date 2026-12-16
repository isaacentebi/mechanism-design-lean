module

public import Vohra.LotteryValues.Families

@[expose] public section

/-! A five-unit counterexample to the raw-mean reading of 6.2.1 and 6.2.3.
The two agents use the same rule with their own report first. The state in
a Bayesian comparison is the independent opponent's truthful report. -/

namespace Vohra.LotteryValues
open IC Optimal Finset
noncomputable section

namespace TwoAgents
variable {T : Type}

def allocation (x : T → T → ℕ) (r s : T) := (x r s, x s r)

def FiveUnits (x : T → T → ℕ) : Prop :=
  (∀ r s, allocation x s r = (allocation x r s).swap) ∧
  ∀ r s, (allocation x r s).1 + (allocation x r s).2 ≤ 5

def quantity (x : T → T → ℕ) (r s : T) : ℝ := x r s

abbrev Amount := {q : ℝ // 0 ≤ q}

/-- The primitive assumptions hold on the entire nonnegative real line,
including every lottery outcome and every mean used below. -/
structure Assumptions [LinearOrder T] (v : T → ℝ → ℝ) : Prop where
  zero : ∀ t, v t 0 = 0
  mono : ∀ t, Monotone (fun q : Amount => v t q.val)
  differences : IncreasingDifferences (fun t (q : Amount) => v t q.val)

/-- If values vanish at zero, are nondecreasing in nonnegative quantity and have strictly increasing
differences, then the value of every nonnegative quantity is nondecreasing in type. -/
theorem Assumptions.type_mono [LinearOrder T] {v : T → ℝ → ℝ} (h : Assumptions v)
    (q : Amount) : Monotone (fun t => v t q.val) := by
  intro i j ij
  have k := h.differences.weak ij (show (⟨0, le_rfl⟩ : Amount) ≤ q from q.property)
  simpa only [h.zero, sub_zero] using k

/-- Among nonnegative real quantities, a strictly larger quantity has a strictly larger square. -/
theorem square_lt {x y : Amount} (lt : x < y) : x.val ^ 2 < y.val ^ 2 := by
  have h : x.val < y.val := lt
  nlinarith [x.property]

end TwoAgents

namespace Quadratic
open TwoAgents

def fair (_ : Bool) : ℝ := 1/2
def value (t : Bool) (q : ℝ) : ℝ := (if t then 2 else 1) * q ^ 2

/-- Assigning probability 1/2 to each of two types gives positive probabilities totaling one and
assigns probability 1/4 to each ordered pair of independent draws. -/
theorem probability :
    (∀ s, 0 < fair s) ∧ ∑ s, fair s = 1 ∧ ∀ t s, fair t * fair s = 1/4 := by
  norm_num [fair, Fintype.sum_bool]

private theorem bool_lt : ∀ i j : Bool, i < j → i = false ∧ j = true := by decide

/-- On all nonnegative quantities the binary values q² and 2q² vanish at zero, are nondecreasing and have strict increasing differences. -/
theorem assumptions : Assumptions value := by
  refine ⟨by simp [value], ?_, ?_⟩
  · intro t x y le
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    cases t <;> norm_num [value] <;> linarith [square_lt lt]
  · intro i j ij x y xy
    obtain ⟨rfl, rfl⟩ := bool_lt _ _ ij
    norm_num [value]
    linarith [square_lt xy]

/-- With an independent fair binary opponent and values q² and 2q², Bayesian truthful charges exist exactly when the second moment of quantity is nondecreasing. -/
theorem second_moment_iff (x : Bool → Bool → ℝ) :
    (∃ P, Bayesian fair (gross value x) P) ↔ Monotone (mean fair (fun q => q ^ 2) x) := by
  have h : StrictMono (fun t : Bool => if t then (2 : ℝ) else 1) := by
    intro i j ij
    obtain ⟨rfl, rfl⟩ := bool_lt _ _ ij
    norm_num
  exact transformed_iff (fun s => (probability.1 s).le) probability.2.1 h (fun q => q ^ 2) x

-- False is type 1, true is type 2.
def rising (r s : Bool) : ℕ := if r then 2 else if s then 3 else 0
def falling (r s : Bool) : ℕ := rising (!r) (!s)
def smoother (r s : Bool) : ℕ := if r then 2 else if s then 2 else 1

abbrev raw (x : Bool → Bool → ℕ) := mean fair id (quantity x)
abbrev squareMean (x : Bool → Bool → ℕ) := mean fair (fun q => q ^ 2) (quantity x)
abbrev U (x : Bool → Bool → ℕ) := interim fair (gross value (quantity x))

/-- The anonymous five-unit rule with independent fair types has increasing means 3/2 and 2 but decreasing second moments 9/2 and 4. -/
theorem moments :
    FiveUnits rising ∧ raw rising false = 3/2 ∧ raw rising true = 2 ∧
    squareMean rising false = 9/2 ∧ squareMean rising true = 4 ∧ StrictMono (raw rising) := by
  refine ⟨⟨fun _ _ => rfl, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [raw, mean, fair, Fintype.sum_bool, quantity, rising]
  · norm_num [raw, mean, fair, Fintype.sum_bool, quantity, rising]
  · norm_num [squareMean, mean, fair, Fintype.sum_bool, quantity, rising]
  · norm_num [squareMean, mean, fair, Fintype.sum_bool, quantity, rising]
  intro i j ij
  obtain ⟨rfl, rfl⟩ := bool_lt _ _ ij
  norm_num [raw, mean, fair, Fintype.sum_bool, quantity, rising]

/-- When two agents independently draw private values q² or 2q² with equal chances and maximize
expected value minus price, giving low reports 0 or 3 units against low or high rivals and high
reports 2 units makes honesty require the low price minus the high price to be at most 1/2 for the
low type and at least 1 for the high type. -/
theorem price_bounds (p : Bool → ℝ) :
    (U rising false true - p true ≤ U rising false false - p false ↔
      p false - p true ≤ 1/2) ∧
    (U rising true false - p false ≤ U rising true true - p true ↔
      1 ≤ p false - p true) := by
  norm_num [U, interim, gross, fair, Fintype.sum_bool, value, quantity, rising]
  constructor <;> constructor <;> intro h <;> linarith

/-- For two agents with independent equally likely private values q² and 2q² who maximize expected
value minus payment, giving low reports 0 or 3 units against low or high rivals and high reports 2
units uses at most five units and raises mean awards from 3/2 to 2, yet no contingent charges make
honesty optimal. -/
theorem rising_impossible :
    FiveUnits rising ∧ Assumptions value ∧ StrictMono (raw rising) ∧
    (¬ ∃ p, Adjacent (U rising) p) ∧ (¬ ∃ P, Bayesian fair (gross value (quantity rising)) P) := by
  have hn : nextType false = true := by
    have lt := lt_next (show false < true by decide)
    cases h : nextType false <;> simp [h] at lt ⊢
  have impossible : ¬ ∃ p, Adjacent (U rising) p := by
    rintro ⟨p, hp⟩
    specialize hp false
    rw [hn] at hp
    linarith [(price_bounds p).1.mp hp.2, (price_bounds p).2.mp hp.1]
  refine ⟨moments.1, assumptions, moments.2.2.2.2.2, impossible, ?_⟩
  rintro ⟨P, hp⟩
  have h := (bayesian_interim _ _ _).mp hp
  exact impossible ⟨_, fun s => ⟨h _ _, h _ _⟩⟩

/-- For the increasing-mean five-unit rule, pricing the means as certain quantities passes fictitious truth and participation tests while the high type gains 9/2 by lying under the actual fair lottery. -/
theorem value_at_mean :
    let p : Bool → ℝ := fun r => if r then 23/4 else 9/4
    value false (raw rising false) = 9/4 ∧ U rising false false = 9/2 ∧
    Honest (table value (raw rising)) p ∧ IR (table value (raw rising)) p ∧
    gain (U rising) p true false = 9/2 := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [value, moments.2.1]
  · norm_num [U, interim, gross, fair, Fintype.sum_bool, value, quantity, rising]
  · intro t r
    cases t <;> cases r <;> norm_num [table, p, value, moments.2.1, moments.2.2.1]
  · intro t
    cases t <;> norm_num [table, p, value, moments.2.1, moments.2.2.1]
  norm_num [gain, p, U, interim, gross, fair, Fintype.sum_bool, value, quantity, rising]

def payment (r s : Bool) : ℝ := if r then (if s then 0 else 19/2) else 4

/-- For two agents maximizing expected value minus payment with independent equiprobable values q²
and 2q², giving low reports 2 units for 4 and high reports 3 units for 19/2 against low rivals or
nothing for free against high rivals uses at most five units and makes honesty optimal in
expectation with nonnegative truthful payoffs in every state despite mean awards falling from 2 to
3/2. -/
theorem falling_possible :
    FiveUnits falling ∧ Assumptions value ∧ raw falling false = 2 ∧ raw falling true = 3/2 ∧
    ¬ Monotone (raw falling) ∧ Bayesian fair (gross value (quantity falling)) payment ∧
    ∀ t s, 0 ≤ payment t s ∧ payment t s ≤ value t (quantity falling t s) := by
  have a : raw falling false = 2 := by
    norm_num [raw, mean, fair, Fintype.sum_bool, quantity, falling, rising]
  have b : raw falling true = 3/2 := by
    norm_num [raw, mean, fair, Fintype.sum_bool, quantity, falling, rising]
  refine ⟨⟨fun _ _ => rfl, by decide⟩, assumptions, a, b, ?_, ?_, ?_⟩
  · intro h
    linarith [h (show false ≤ true by decide)]
  · intro t r
    cases t <;> cases r <;>
      norm_num [gross, value, fair, Fintype.sum_bool, quantity, falling, rising, payment]
  intro t s
  cases t <;> cases s <;> norm_num [payment, value, quantity, falling, rising]

/-- For two agents with independent equally likely private values q² and 2q², giving low reports 2
units for 4 and high reports 3 units for 19/2 against a low rival or nothing for free against a high
rival makes either lie reduce expected value minus payment by 1/4. -/
theorem strict_loss (t r : Bool) (ne : t ≠ r) :
    gain (U falling) (expectedPay fair payment) t r = -(1/4) := by
  cases t <;> cases r <;> first | exact (ne rfl).elim |
    norm_num [gain, U, interim, expectedPay, gross, value, fair, Fintype.sum_bool,
      quantity, falling, rising, payment]

/-- For two agents maximizing expected value minus payment with independent equiprobable values q²
and 2q², replacing low awards of 0 or 3 by 1 or 2 against low or high rivals while high reports
receive 2 keeps mean awards at 3/2 and 2 within five units and makes honesty optimal at prices 5/2
and 11/2. -/
theorem same_means :
    FiveUnits smoother ∧ raw smoother = raw rising ∧
    Bayesian fair (gross value (quantity smoother)) (fun r _ => if r then 11/2 else 5/2) := by
  refine ⟨⟨fun _ _ => rfl, by decide⟩, ?_, ?_⟩
  · funext r
    cases r <;> norm_num [raw, mean, fair, Fintype.sum_bool, quantity, rising, smoother]
  intro t r
  cases t <;> cases r <;>
    norm_num [gross, value, fair, Fintype.sum_bool, quantity, smoother]

/-- For two private types valuing q units at q² and 2q² and receiving 0 and 1 units respectively,
with all revenue weight on the lower type, prices of 0 and 1 maximize revenue subject to honesty and
participation at zero for both types even though the higher type gains 1 in value minus payment by
reporting honestly instead of low. -/
theorem zero_top :
    let a : Bool → ℝ := fun t => if t then 1 else 0
    let f : Bool → ℝ := fun t => if t then 0 else 1
    let W := table value a
    Indexed W a ∧ Monotone a ∧ Honest W a ∧ IR W a ∧ gain W a true false = -1 ∧
    ∀ p, Honest W p → IR W p → ∑ t, f t * p t ≤ ∑ t, f t * a t := by
  intro a f W
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t q => (if t then 2 else 1) * q, fun _ => 0, ?_, ?_⟩
    · intro i j ij x y xy
      obtain ⟨rfl, rfl⟩ := bool_lt _ _ ij
      exact linear_increasing (show (1 : ℝ) < 2 by norm_num) xy
    intro t r
    cases t <;> cases r <;> norm_num [W, table, a, value]
  · intro i j ij
    rcases ij.eq_or_lt with rfl | lt
    · exact le_rfl
    obtain ⟨rfl, rfl⟩ := bool_lt _ _ lt
    norm_num [a]
  · intro t r
    cases t <;> cases r <;> norm_num [W, table, a, value]
  · intro t
    cases t <;> norm_num [W, table, a, value]
  · norm_num [gain, W, table, a, value]
  intro p _ ir
  have bound := ir false
  norm_num [W, table, a, f, value, Fintype.sum_bool] at bound ⊢
  linarith

end Quadratic
end
end Vohra.LotteryValues
