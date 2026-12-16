module

public import Vohra.IC.Bayesian
public import Vohra.Optimal.Discrete

@[expose] public section

/-! Pages 115–117. Each report names a lottery. Its expected gross value
may include a report term common to all types. That term affects the price
level but cancels out of differences between types. -/

namespace Vohra.LotteryValues
open IC Optimal Finset
noncomputable section

variable {T A S Q : Type} [Fintype S]

def gross (v : T → Q → ℝ) (x : T → S → Q) (t r : T) (s : S) : ℝ := v t (x r s)

def mean (μ : S → ℝ) (g : Q → ℝ) (x : A → S → Q) (a : A) : ℝ :=
  ∑ s, μ s * g (x a s)

/-- With finitely many states and weights summing to one, a payment depending only on the report
equals its own weighted average over states. -/
theorem expected_fixed {μ : S → ℝ} (one : ∑ s, μ s = 1) (p : T → ℝ) :
    expectedPay μ (fun r _ => p r) = p := by
  funext t
  simp [expectedPay, ← sum_mul, one]

variable [LinearOrder T] [LinearOrder A]
variable {U : Table T ℝ} {a : T → A} {μ : S → ℝ} {V : T → T → S → ℝ}

/-- The expected values have strict increasing differences in an ordered
index of the lottery, up to a type-independent amount for each report. -/
def Indexed (U : Table T ℝ) (a : T → A) : Prop :=
  ∃ (w : T → A → ℝ) (b : T → ℝ), IncreasingDifferences w ∧
    ∀ t r, U t r = w t (a r) + b r

/-- For ordered types with quasilinear payoffs, strict increasing differences in a lottery index up to a common report term make implementability equivalent to monotonicity of that index. -/
theorem Indexed.implementable_iff (h : Indexed U a) : Implementable U ↔ Monotone a := by
  obtain ⟨w, b, hw, he⟩ := h
  rw [← ordered_iff hw]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun r => p r - b r, fun t r => ?_⟩
    have k := hp t r
    rw [he, he] at k
    unfold table
    linarith
  · rintro ⟨p, hp⟩
    refine ⟨fun r => p r + b r, fun t r => ?_⟩
    have k := hp t r
    unfold table at k
    rw [he, he]
    linarith

/-- When ordered types maximize expected value minus payment under common finite state probabilities
and their expected gross values have strict increasing differences in type and an ordered lottery
index after removing a report term common to all types, unrestricted contingent charges can make
honesty optimal exactly when the index never falls with type (6.2.1). -/
theorem Indexed.bayesian_iff (h : Indexed (interim μ V) a)
    (nn : ∀ s, 0 ≤ μ s) (one : ∑ s, μ s = 1) :
    (∃ P, Bayesian μ V P) ↔ Monotone a := by
  rw [IC.bayesian_iff μ nn one, ← rochet, h.implementable_iff]

variable [Fintype T] {p : T → ℝ}

/-- For finitely many ordered types with payoffs equal to expected gross value minus expected price,
if removing a report term common to all types leaves strict increasing differences in type and an
ordered lottery index, checking honesty in both directions between neighbors is equivalent to
checking all reports (6.2.2). -/
theorem Indexed.adjacent_iff (h : Indexed U a) (p : T → ℝ) :
    Adjacent U p ↔ Honest U p := by
  obtain ⟨w, b, hw, he⟩ := h
  have shift (x y z : ℝ) : x - (y - z) = x + z - y := by ring
  simpa only [Adjacent, Honest, table, he, shift] using
    (Optimal.adjacent_iff (q := a) (p := fun r => p r - b r) hw)

/-- The book's Eq. 6.2 applied to the whole table of expected gross values. -/
abbrev prices (U : Table T ℝ) : T → ℝ := charge U id

/-- For any table of expected gross values on finitely many ordered types, the price change between
neighboring reports in Equation 6.2 equals the higher type’s expected gain in gross value from
reporting honestly instead of one step lower. -/
theorem prices_step (U : Table T ℝ) (s : T) :
    prices U (nextType s) - prices U s = U (nextType s) (nextType s) - U (nextType s) s :=
  charge_step U id s

/-- For any table of expected gross values on finitely many ordered types, Equation 6.2 charges the
lowest type its full expected value for reporting honestly. -/
theorem prices_bottom (U : Table T ℝ) {t : T} (ht : ∀ s, t ≤ s) :
    prices U t = U t t := by
  have hz : rent U id t = 0 := by
    apply sum_eq_zero
    intro s hs
    exact (not_lt.mpr (ht s) (mem_filter.mp hs).2).elim
  simp [prices, charge, hz]

/-- For finitely many ordered types, if each type values its predecessor’s report at least as much
as the predecessor does, prices that set the lowest rent to zero and bind each downward neighbor
constraint leave nonnegative truthful payoffs. -/
theorem prices_IR (hi : ∀ s, U s s ≤ U (nextType s) s) : IR U (prices U) :=
  charge_IR (v := U) (q := id) (fun s => sub_nonneg.mpr (hi s))

/-- If some prices satisfy both neighbor constraints on a finite ordered interim table, the prices from Eq. 6.2 do too. -/
theorem prices_adjacent (hp : Adjacent U p) : Adjacent U (prices U) := by
  intro s
  obtain ⟨hd, hu⟩ := hp s
  constructor <;> linarith [prices_step U s]

/-- On any finite ordered interim table, some prices pass all neighbor checks exactly when each neighboring pair passes the two-report cycle test. -/
theorem neighbors_iff (U : Table T ℝ) :
    (∃ p, Adjacent U p) ↔ ∀ s, U s (nextType s) + U (nextType s) s ≤
      U s s + U (nextType s) (nextType s) := by
  constructor
  · rintro ⟨p, hp⟩ s
    linarith [(hp s).1, (hp s).2]
  intro pair
  refine ⟨prices U, fun s => ?_⟩
  constructor <;> linarith [prices_step U s, pair s]

/-- On a finite ordered interim table, downward neighbor constraints make the difference between the formula price and the actual price nondecreasing. -/
theorem price_gap_mono
    (hd : ∀ s, U (nextType s) s - p s ≤ U (nextType s) (nextType s) - p (nextType s)) :
    Monotone (fun t => prices U t - p t) := by
  intro s t st
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    rcases st.eq_or_lt with rfl | lt
    · exact le_rfl
    apply le_trans _ (ih _ (lt_next lt) (next_le lt))
    linarith [hd s, prices_step U s]

/-- With finite ordered types and zero outside utility, even the downward neighbor constraints and bottom participation alone bound every charge by Eq. 6.2. -/
theorem downward_upper
    (hd : ∀ s, U (nextType s) s - p s ≤ U (nextType s) (nextType s) - p (nextType s))
    (hr : ∀ t, (∀ s, t ≤ s) → p t ≤ U t t) (t : T) : p t ≤ prices U t := by
  let b := univ.min' (show (univ : Finset T).Nonempty from ⟨t, mem_univ _⟩)
  have least (s : T) : b ≤ s := min'_le _ _ (mem_univ s)
  have gap := price_gap_mono hd (least t)
  dsimp only at gap
  rw [prices_bottom U least] at gap
  linarith [hr b least]

/-- For finitely many ordered types with fixed expected values and nonnegative weights positive at
the top, if each values its predecessor’s report at least as much as its predecessor does,
unrestricted prices maximizing revenue under both neighbor checks and participation at zero for
expected value minus price leave the lowest type zero rent and higher types indifferent to reporting
one step lower (6.2.4). -/
theorem adjacent_binding (hi : ∀ s, U s s ≤ U (nextType s) s)
    {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) (top : ∀ m, (∀ t, t ≤ m) → 0 < f m)
    (hp : Adjacent U p) (hr : IR U p)
    (opt : ∀ r, Adjacent U r → IR U r → ∑ t, f t * r t ≤ ∑ t, f t * p t) :
    p = prices U := by
  have upper := downward_upper (fun s => (hp s).1) (fun t _ => sub_nonneg.mp (hr t))
  funext t
  apply le_antisymm (upper t)
  by_contra! h
  let m := univ.max' (show (univ : Finset T).Nonempty from ⟨t, mem_univ _⟩)
  have last (s : T) : s ≤ m := le_max' _ _ (mem_univ s)
  have gap := price_gap_mono (fun s => (hp s).1) (last t)
  have strict : p m < prices U m := by linarith
  apply (not_lt.mpr (opt _ (prices_adjacent hp) (prices_IR hi)))
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (upper i) (hf i))
    ⟨m, mem_univ _, mul_lt_mul_of_pos_left strict (top m last)⟩

/-- For finitely many ordered types maximizing expected value minus price, if removing a report term
common to all types leaves strict increasing differences in type and an ordered lottery index that
never falls with type, the prices from Equation 6.2 applied to expected values make honesty optimal
(6.2.3). -/
theorem Indexed.prices_honest (h : Indexed U a) (ha : Monotone a) : Honest U (prices U) := by
  obtain ⟨p, hp⟩ := h.implementable_iff.mpr ha
  exact (h.adjacent_iff _).mp (prices_adjacent ((h.adjacent_iff p).mpr hp))

/-- With finitely many ordered types and common weights totaling 1 over finite states, if expected
values have strict increasing differences in a nondecreasing lottery index after subtracting a
type-independent report term and never fall between neighbors at the lower report, charging Equation
6.2 in every state makes honesty and participation at zero optimal for expected value minus payment. -/
theorem Indexed.prices_bayesian (h : Indexed (interim μ V) a) (one : ∑ s, μ s = 1)
    (ha : Monotone a) (hi : ∀ s, interim μ V s s ≤ interim μ V (nextType s) s) :
    let P := fun r (_ : S) => prices (interim μ V) r
    Bayesian μ V P ∧ IR (interim μ V) (expectedPay μ P) := by
  dsimp only
  rw [bayesian_interim, expected_fixed one]
  exact ⟨h.prices_honest ha, prices_IR hi⟩

/-- With finitely many ordered types, nonnegative type weights positive at the top and common
weights totaling 1 over finite states, if fixed expected values never fall between neighbors at the
lower report and have strict increasing differences in a lottery index after removing a
type-independent report term, revenue-maximizing unrestricted Bayesian truthful charges with interim
participation at zero leave the lowest type zero expected net payoff and higher types indifferent to
reporting one step lower (6.2.4). -/
theorem Indexed.binding (h : Indexed (interim μ V) a) (one : ∑ s, μ s = 1)
    (hi : ∀ s, interim μ V s s ≤ interim μ V (nextType s) s)
    {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) (top : ∀ m, (∀ t, t ≤ m) → 0 < f m)
    {P : T → S → ℝ} (hp : Bayesian μ V P)
    (hr : IR (interim μ V) (expectedPay μ P))
    (opt : ∀ R, Bayesian μ V R → IR (interim μ V) (expectedPay μ R) →
      ∑ t, f t * expectedPay μ R t ≤ ∑ t, f t * expectedPay μ P t) :
    expectedPay μ P = prices (interim μ V) := by
  have honest := (bayesian_interim _ _ _).mp hp
  apply adjacent_binding hi hf top ((h.adjacent_iff _).mpr honest) hr
  intro r adj ir
  have cmp := opt (fun t _ => r t)
  rw [bayesian_interim, expected_fixed one] at cmp
  exact cmp ((h.adjacent_iff _).mp adj) ir

end
end Vohra.LotteryValues
