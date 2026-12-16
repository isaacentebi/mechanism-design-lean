module

public import Vohra.Ascending.Direction

@[expose] public section

/-! Pages 95–96. All surplus and revenue changes are derived from bids
and prices. In particular we need to bound the new revenue of assignments
which were previously suboptimal or incompatible. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

variable {I A B : Type} [DecidableEq I] [DecidableEq B] [Fintype B] [Nonempty B]
  {m : A → I → B} {e : B} {v p : I → B → ℝ} {K : Finset I} {i : I} {b : B}

theorem adjusted (v p : I → B → ℝ) (K : Finset I) (i : I) (b : B) :
    adjust v p K i b = p i b + increment v p K i b := rfl

theorem Integral.adjust (hp : Integral p) (v : I → B → ℝ) (K : Finset I) :
    Integral (Ascending.adjust v p K) := by
  intro i b
  apply (hp i b).add
  unfold increment
  split_ifs <;> first | exact Whole.zero | exact Whole.one

theorem untouched (hi : i ∉ K) (v p : I → B → ℝ) : adjust v p K i = p i := by
  funext b
  simp [adjusted, increment, hi]

theorem inactive_demand (hi : i ∉ K) (v p : I → B → ℝ) :
    demand v (adjust v p K) i = demand v p i := by
  ext b
  simp only [mem_demand, Demands, surplus, untouched hi v p]

theorem net_after (d : Demands v p i b) (K : Finset I) :
    v i b - adjust v p K i b = surplus v p i + buyerChange K i := by
  rw [adjusted, increment, ite_eq_left (mem_demand.mpr d), buyerChange]
  unfold Demands at d
  split <;> linarith

/-- For a finite nonempty set of bundles and integer values and personalized prices, raising by
one the prices of all bundles tied for best value minus price for each selected buyer lowers
each selected buyer’s best payoff by one and leaves all others’ payoffs unchanged. -/
theorem surplus_after (hv : Integral v) (hp : Integral p) (K : Finset I) (i : I) :
    surplus v (adjust v p K) i = surplus v p i + buyerChange K i := by
  obtain ⟨b, d⟩ := demand_exists v p i
  apply le_antisymm _ ((net_after d K) ▸ net_le v (adjust v p K) i b)
  obtain ⟨c, h⟩ := demand_exists v (adjust v p K) i
  rw [← show v i c - adjust v p K i c = _ from h]
  by_cases cBest : Demands v p i c
  · exact (net_after cBest K).le
  have gap := ((hv i c).sub (hp i c)).gap (hv.surplus hp i) ((net_le v p i c).lt_of_ne cBest)
  have increase : p i c ≤ adjust v p K i c := ascending _ _ _ _ _
  unfold buyerChange
  split <;> linarith

/-- (Lemma 5.4.2) For a finite nonempty set of bundles and integer values and personalized
prices, raising by one the prices of all bundles tied for best value minus price for any
selected buyers preserves every buyer’s previous best choices. -/
theorem demand_mono (hv : Integral v) (hp : Integral p) (K : Finset I) (i : I) :
    demand v p i ⊆ demand v (adjust v p K) i := by
  intro b d
  exact mem_demand.mpr ((net_after (mem_demand.mp d) K).trans (surplus_after hv hp K i).symm)

theorem Fresh.adjust (h : Fresh v p) (hv : Integral v) (hp : Integral p) (K : Finset I) :
    Fresh v (Ascending.adjust v p K) := by
  intro i b pos
  apply mem_demand.mp
  apply demand_mono hv hp
  by_contra miss
  rw [adjusted, increment, ite_eq_right miss, ite_self, add_zero] at pos
  exact miss (mem_demand.mpr (h i b pos))

/-- The properties of prices needed from one iteration to the next. -/
structure Prices (e : B) (v p : I → B → ℝ) : Prop where
  normal : Normal e p
  integer : Integral p
  fresh : Fresh v p

omit [DecidableEq I] [DecidableEq B] in
theorem initial (e : B) (v : I → B → ℝ) : Prices e v 0 :=
  ⟨normal_zero e, fun _ _ => Whole.zero, fun _ _ pos => (lt_irrefl _ pos).elim⟩

variable [Fintype I]

theorem Prices.advance (hp : Prices e v p) (valid : Normal e v) (hv : Integral v)
    (sub : K ⊆ active v p) : Prices e v (adjust v p K) := by
  refine ⟨⟨fun i b => (hp.normal.nonneg i b).trans (ascending v p K i b), ?_⟩,
    hp.integer.adjust v K, hp.fresh.adjust hv hp.integer K⟩
  intro i
  by_cases hi : i ∈ K
  · have miss := mt mem_demand.mp (active_nonempty valid hp.normal (sub hi))
    simp [adjusted, hp.normal.empty, increment, hi, miss]
  rw [untouched hi, hp.normal.empty]

theorem sales_after (m : A → I → B) (v p : I → B → ℝ) (K : Finset I) (a : A) :
    sales m (adjust v p K) a = sales m p a + count m v p K a := by
  simp only [sales, adjusted, sum_add_distrib, increment_sum]

variable [Fintype A] [Nonempty A] {a : A}

omit [DecidableEq B] in
theorem Prices.compatible (hp : Prices e v p) (d : Discardable m e) : CanServe m e v p ∅ :=
  compatible_exists d hp.normal hp.fresh

omit [DecidableEq B] in
theorem supply_count (d : Discardable m e) (hp : Prices e v p)
    (bad : ¬CanServe m e v p K) (h : Supplies m p a) :
    count m v p K a < K.card := by
  obtain ⟨z, hz, sub⟩ := compatible_supply d hp.normal hp.fresh h
  exact lt_of_le_of_lt (card_le_card (inter_subset_inter (Subset.refl _) sub)) (count_lt bad hz)

/-- In a finite bundle market with at least one assignment and freedom to discard any buyer’s
bundle, if personalized prices are nonnegative integers and the empty bundle and all undemanded
bundles are free, a unit raise on every demanded bundle of a minimally undersupplied group of
buyers with positive surplus increases maximum receipts by the group size minus one. -/
theorem revenue_after (d : Discardable m e) (hp : Prices e v p)
    (h : MinimalShortage m e v p K) :
    revenue m (adjust v p K) = revenue m p + sellerChange K := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := supply_exists m (adjust v p K)
    rw [← show sales m (adjust v p K) z = _ from hz, sales_after, sellerChange]
    by_cases sold : Supplies m p z
    · have low : (count m v p K z : ℝ) + 1 ≤ K.card := by
        exact_mod_cast Nat.succ_le_of_lt (supply_count d hp h.short sold)
      linarith [show sales m p z = revenue m p from sold]
    · have gap := (hp.integer.sales m z).gap (hp.integer.value m univ)
        ((sales_le m p z).lt_of_ne sold)
      have le : (count m v p K z : ℝ) ≤ K.card := by
        exact_mod_cast (show count m v p K z ≤ K.card from card_le_card inter_subset_left)
      unfold revenue at *
      linarith
  · obtain ⟨i, hi⟩ := h.nonempty (hp.compatible d)
    obtain ⟨z, hz, eq⟩ := h.exact hi
    have eq' : (count m v p K z : ℝ) + 1 = K.card := by exact_mod_cast eq
    have le := sales_le m (adjust v p K) z
    rw [sales_after, show sales m p z = _ from hz.1] at le
    unfold sellerChange
    linarith

/-- A former seller optimum leaves supply exactly when fewer than
|K| − 1 of the selected buyers were satisfied by it. -/
theorem leaves_supply (d : Discardable m e) (hp : Prices e v p)
    (h : MinimalShortage m e v p K) (old : Supplies m p a) :
    ¬Supplies m (adjust v p K) a ↔ count m v p K a + 1 < K.card := by
  have le := supply_count d hp h.short old
  unfold Supplies
  rw [sales_after, revenue_after d hp h, show sales m p a = _ from old, sellerChange]
  have lt : (count m v p K a : ℝ) + 1 ≤ K.card := by exact_mod_cast Nat.succ_le_of_lt le
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor
  · intro k
    exact lt.lt_of_ne (fun eq => k (by linarith))
  · intro k
    linarith

/-- An assignment previously below maximum revenue enters supply
exactly when it was one unit behind and served all selected buyers. -/
theorem enters_supply (d : Discardable m e) (hp : Prices e v p)
    (h : MinimalShortage m e v p K) (old : ¬Supplies m p a) :
    Supplies m (adjust v p K) a ↔ sales m p a + 1 = revenue m p ∧ K ⊆ served m v p a := by
  have lt : sales m p a + 1 ≤ revenue m p :=
    (hp.integer.sales m a).gap (hp.integer.value m univ) ((sales_le m p a).lt_of_ne old)
  have le : (count m v p K a : ℝ) ≤ K.card := by
    exact_mod_cast (show count m v p K a ≤ K.card from card_le_card inter_subset_left)
  unfold Supplies
  rw [sales_after, revenue_after d hp h, sellerChange]
  constructor
  · intro eq
    refine ⟨by linarith, ?_⟩
    have eq' : (count m v p K a : ℝ) = K.card := by linarith
    have equal : K ∩ served m v p a = K :=
      eq_of_subset_of_card_le inter_subset_left (Nat.cast_inj.mp eq').ge
    exact inter_eq_left.mp equal
  · rintro ⟨eq, sub⟩
    rw [count, inter_eq_left.mpr sub]
    linarith

/-- For finitely many buyers and bundles and a finite nonempty set of assignments allowing any
buyer’s bundle to be discarded, with nonnegative integer values and personalized prices, the
empty bundle free and worth zero and undemanded bundles free, a unit raise on every best bundle
of a minimally undersupplied group of buyers with positive surplus lowers maximum receipts plus
buyers’ best net payoffs by one. -/
theorem progress (env : Market m e v) (hp : Prices e v p)
    (h : MinimalShortage m e v p K) :
    bound m v (adjust v p K) = bound m v p - 1 := by
  simp only [bound, revenue_after env.discard hp h, surplus_after env.integer hp.integer,
    sum_add_distrib, buyer_total, sellerChange]
  ring

end
end Vohra.Ascending
