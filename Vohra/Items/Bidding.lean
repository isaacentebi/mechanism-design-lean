module

public import Vohra.Items.Dual

@[expose] public section

/-! A finite-increment bidding proof of the item-price approximation
needed in Section 5.5. A bidder keeps its own goods at their current prices
and has to offer one more increment to acquire any other good. -/

namespace Vohra.Items
open Finset
noncomputable section

variable {I G : Type} [Fintype G] [DecidableEq I]

def quote (r : Assignment I G) (p : Prices G) (ε : ℝ) (i : I) : Prices G :=
  fun x => if r x = some i then p x else p x + ε

omit [Fintype G] in
theorem quote_le (r : Assignment I G) (p : Prices G) (i : I) {ε : ℝ} (pos : 0 ≤ ε) :
    p ≤ quote r p ε i := by
  intro x
  unfold quote
  split <;> simp [pos]

/-- At any stage, a bidder has some best bundle containing all current holdings. -/
structure Stage (v : I → Val G) (s : Finset I) (ε : ℝ)
    (r : Assignment I G) (p : Prices G) : Prop where
  nonneg : 0 ≤ p
  clear : Settled r p s
  keeps : ∀ i ∈ s, ∃ d, Demand (v i) (quote r p ε i) d ∧ held r i ⊆ d

variable {v : I → Val G} {s : Finset I} {ε : ℝ} {r : Assignment I G} {p : Prices G}

theorem start (v : I → Val G) (s : Finset I) (ε : ℝ) :
    Stage v s ε (fun _ => none) 0 := by
  refine ⟨le_rfl, fun _ k => (k rfl).elim, ?_⟩
  intro i _
  obtain ⟨d, h⟩ := demand_exists (v i) (quote (fun _ => none) 0 ε i)
  exact ⟨d, h, by simp [held]⟩

/-- At every stage total prices are bounded by the buyers' maximum
aggregate gain over consuming nothing, even when some goods do not sell. -/
theorem Stage.ceiling (z : Stage v s ε r p) (pos : 0 ≤ ε) :
    ∑ x, p x ≤ ∑ i ∈ s, (indirect (v i) 0 - v i ∅) := by
  rw [← z.clear.eq]
  unfold bill
  apply sum_le_sum
  intro i hi
  obtain ⟨d, hd, sub⟩ := z.keeps i hi
  have cmp := hd ∅
  have val := net_le (v i) 0 d
  simp only [net, sum_empty, sub_zero, Pi.zero_apply, sum_const_zero] at cmp val
  have cost : ∑ x ∈ held r i, p x ≤ ∑ x ∈ d, quote r p ε i x :=
    (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => z.nonneg x)).trans
      (sum_le_sum (fun x _ => quote_le r p i pos x))
  linarith

variable [DecidableEq G] {i : I} {d : Finset G}

def takeGoods (r : Assignment I G) (i : I) (d : Finset G) : Assignment I G :=
  fun x => if x ∈ d then some i else r x

def bid (r : Assignment I G) (p : Prices G) (ε : ℝ) (i : I) (d : Finset G) : Prices G :=
  fun x => if x ∈ d then quote r p ε i x else p x

omit [Fintype G] in
theorem bid_ge (pos : 0 ≤ ε) (r : Assignment I G) (p : Prices G) (i : I) (d : Finset G) :
    p ≤ bid r p ε i d := by
  intro x
  unfold bid
  split
  · exact quote_le r p i pos x
  · exact le_rfl

theorem quote_same (p : Prices G) (ε : ℝ) (sub : held r i ⊆ d) :
    quote (takeGoods r i d) (bid r p ε i d) ε i = quote r p ε i := by
  funext x
  by_cases k : x ∈ d
  · simp [quote, takeGoods, bid, k]
  · have no : r x ≠ some i := fun e => k (sub (mem_held.mpr e))
    simp [quote, takeGoods, bid, k, no]

theorem other_quote {j : I} (pos : 0 ≤ ε) (hj : i ≠ j) (r : Assignment I G) (p : Prices G)
    (d : Finset G) :
    quote r p ε j ≤ quote (takeGoods r i d) (bid r p ε i d) ε j ∧
    ∀ x ∈ held (takeGoods r i d) j,
      x ∈ held r j ∧ quote r p ε j x = quote (takeGoods r i d) (bid r p ε i d) ε j x := by
  constructor
  · intro x
    by_cases k : x ∈ d
    · have h : p x ≤ quote r p ε i x := quote_le r p i pos x
      simp only [quote, takeGoods, bid, ite_eq_left k, Option.some.injEq, ite_eq_right hj]
      unfold quote at h
      split_ifs at h ⊢ <;> linarith
    · simp [quote, takeGoods, bid, k]
  · intro x hx
    by_cases k : x ∈ d
    · simp [takeGoods, k, hj] at hx
    · simpa [quote, takeGoods, bid, k] using hx

/-- Taking a demanded extension and raising each newly acquired item's
price by one increment preserves the holding invariant under gross substitutes. -/
theorem Stage.advance (z : Stage v s ε r p) (pos : 0 ≤ ε)
    (gs : ∀ j ∈ s, Substitutes (v j)) (hi : i ∈ s)
    (best : Demand (v i) (quote r p ε i) d) (sub : held r i ⊆ d) :
    Stage v s ε (takeGoods r i d) (bid r p ε i d) := by
  refine ⟨z.nonneg.trans (bid_ge pos r p i d), ?_, ?_⟩
  · intro x hx
    by_cases k : x ∈ d
    · exact ⟨i, hi, by simp [takeGoods, k]⟩
    · obtain ⟨j, hj, hj'⟩ := z.clear x (by simpa [bid, k] using hx)
      exact ⟨j, hj, by simp [takeGoods, k, hj']⟩
  · intro j hj
    by_cases e : i = j
    · subst j
      refine ⟨d, by rwa [quote_same p ε sub], ?_⟩
      intro x hx
      by_contra k
      exact k (sub (by simpa [takeGoods, k] using hx))
    · obtain ⟨ge, fixed⟩ := other_quote pos e r p d
      obtain ⟨old, h, keep⟩ := z.keeps j hj
      obtain ⟨new, hn, preserve⟩ := gs j hj ge h
      exact ⟨new, hn, fun x hx => preserve x (keep (fixed x hx).1) (fixed x hx).2⟩

/-- With finitely many goods, if a bid includes an item the bidder does not hold and the price
increment is nonnegative, the new total of item prices is at least the old total plus one
increment. -/
theorem price_gain (pos : 0 ≤ ε) (p : Prices G) (larger : ¬d ⊆ held r i) :
    (∑ x, p x) + ε ≤ ∑ x, bid r p ε i d x := by
  obtain ⟨x, hx, notHeld⟩ := not_subset.mp larger
  have h : r x ≠ some i := mt mem_held.mpr notHeld
  rw [← add_sum_erase univ p (mem_univ x),
    ← add_sum_erase univ (bid r p ε i d) (mem_univ x)]
  have k : bid r p ε i d x = p x + ε := by simp [bid, quote, hx, h]
  rw [k, add_right_comm]
  exact add_le_add_right (sum_le_sum (fun y _ => bid_ge pos r p i d y)) _

/-- For finitely many goods and participating buyers with real gross-substitutes bundle values,
any fixed positive surcharge per item a buyer does not hold allows an assignment and nonnegative
item prices with unsold goods free such that every participant’s own bundle is among their best
choices by value minus quoted cost. -/
theorem terminal (gs : ∀ i ∈ s, Substitutes (v i)) (pos : 0 < ε) :
    ∃ r p, Stage v s ε r p ∧ ∀ i ∈ s, Demand (v i) (quote r p ε i) (held r i) := by
  by_contra no
  have more (n : ℕ) : ∃ r p, Stage v s ε r p ∧ (n : ℝ) * ε ≤ ∑ x, p x := by
    induction n with
    | zero => exact ⟨_, _, start v s ε, by simp⟩
    | succ n ih =>
      obtain ⟨r, p, z, k⟩ := ih
      have fail : ¬∀ i ∈ s, Demand (v i) (quote r p ε i) (held r i) :=
        fun all => no ⟨r, p, z, all⟩
      push Not at fail
      obtain ⟨i, hi, bad⟩ := fail
      obtain ⟨d, hd, sub⟩ := z.keeps i hi
      have larger : ¬d ⊆ held r i := fun h => bad ((Subset.antisymm h sub) ▸ hd)
      refine ⟨_, _, z.advance pos.le gs hi hd sub, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left k _).trans (price_gain pos.le p larger)
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i ∈ s, (indirect (v i) 0 - v i ∅)) / ε)
  obtain ⟨_, _, z, k⟩ := more n
  exact ((div_lt_iff₀ pos).mp hn).not_ge (k.trans (z.ceiling pos.le))

end
end Vohra.Items
