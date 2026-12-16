module

public import Vohra.Border.Tails
public import Vohra.Optimal.Myerson

@[expose] public section

/-! Section 6.4. A bidder may contribute an empty set to a Border test.
At a nonempty cutoff, the probability of missing the set is the mass
strictly below the cutoff. The type laws need not agree. -/

namespace Vohra.Exchange
open Finset Border Optimal LP.Transport
noncomputable section

variable {T I : Type} [Fintype T]

section Tails
variable [LinearOrder T]

def Upper (s : Finset T) : Prop := s = ∅ ∨ ∃ r, s = tail r

/-- On a finite ordered support the complement of an inclusive upper tail has exactly the mass strictly below its cutoff. -/
theorem outside_tail (f : T → ℝ) (r : T) :
    outside f (tail r) = ∑ t with t < r, f t := by
  have e : (tail r)ᶜ = univ.filter (fun t => t < r) := by
    ext t
    simp [tail]
  rw [outside, e]

/-- For nonnegative type weights and nondecreasing interim chances on a finite ordered support, some upper tail or the empty set maximizes promised mass plus any fixed multiple of outside mass. -/
theorem best_tail {f a : T → ℝ} (nn : ∀ t, 0 ≤ f t) (ha : Monotone a) (p : ℝ) :
    ∃ z, Upper z ∧ ∀ s, mass f a s + p * outside f s ≤ mass f a z + p * outside f z := by
  let z := above a p
  have up : Upper z := by
    rcases z.eq_empty_or_nonempty with h | h
    · exact .inl h
    obtain ⟨r, hr, lo⟩ := exists_min_image z id h
    refine .inr ⟨r, ?_⟩
    ext t
    simp only [tail, mem_filter, mem_univ, true_and]
    exact ⟨fun h => lo _ h, fun h => mem_filter.mpr
      ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hr).2 (ha h)⟩⟩
  refine ⟨z, up, fun s => ?_⟩
  have formula (u : Finset T) :
      mass f a u + p * outside f u = ∑ t, f t * (if t ∈ u then a t else p) := by
    rw [← sum_add_sum_compl u]
    simp only [mass, outside, mul_sum]
    congr 1
    · exact sum_congr rfl fun t ht => by rw [ite_eq_left ht]
    exact sum_congr rfl fun t ht => by rw [ite_eq_right (mem_compl.mp ht), mul_comm]
  rw [formula, formula]
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (nn t)
  simp only [z, above, mem_filter, mem_univ, true_and]
  split_ifs with h k l
  · exact le_rfl
  · exact le_of_not_gt k
  · exact l.le
  · exact le_rfl

variable [Fintype I] [DecidableEq I] {F : Prior I T} {q : Target I T}

def Cutoffs (F : Prior I T) (q : Target I T) : Prop :=
  ∀ s : I → Finset T, (∀ i, Upper (s i)) →
    ∑ i, mass (F.mass i) (q i) (s i) ≤ 1 - ∏ i, outside (F.mass i) (s i)

private def test (F : Prior I T) (q : Target I T) (s : I → Finset T) :=
  (∑ i, mass (F.mass i) (q i) (s i)) + ∏ i, outside (F.mass i) (s i)

private theorem replace_one (F : Prior I T) {q : Target I T} (hm : ∀ i, Monotone (q i))
    (s : I → Finset T) (i : I) :
    ∃ z, Upper z ∧ test F q s ≤ test F q (Function.update s i z) := by
  let p := ∏ j ∈ univ.erase i, outside (F.mass j) (s j)
  obtain ⟨z, hz, best⟩ := best_tail (fun t => (F.pos i t).le) (hm i) p
  refine ⟨z, hz, ?_⟩
  let m := ∑ j ∈ univ.erase i, mass (F.mass j) (q j) (s j)
  have e (u : I → Finset T) (h : ∀ j, j ≠ i → u j = s j) :
      test F q u = m + (mass (F.mass i) (q i) (u i) + p * outside (F.mass i) (u i)) := by
    unfold test
    rw [← sum_erase_add _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i), add_assoc]
    have a : ∑ j ∈ univ.erase i, mass (F.mass j) (q j) (u j) = m :=
      sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
    have b : ∏ j ∈ univ.erase i, outside (F.mass j) (u j) = p :=
      prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
    rw [a, b]
  rw [e s (fun _ _ => rfl), e _ (fun _ h => Function.update_of_ne h _ _), Function.update_self]
  exact add_le_add_right (best _) _

/-- For a single object, finite independent full-support laws on a common ordered support and nondecreasing interim chances, all bidder-specific subset bounds follow from the bounds for upper tails including the empty tail. -/
theorem cutoffs_iff (hm : ∀ i, Monotone (q i)) :
    IndependentCuts F q ↔ Cutoffs F q := by
  refine ⟨fun h s _ => h s, fun h s => ?_⟩
  have step (k : Finset I) : ∃ z : I → Finset T, (∀ i ∈ k, Upper (z i)) ∧ test F q s ≤ test F q z := by
    induction k using Finset.induction_on with
    | empty => exact ⟨s, by simp, le_rfl⟩
    | @insert i k hi ih =>
      obtain ⟨u, hu, cmp⟩ := ih
      obtain ⟨z, hz, e⟩ := replace_one F hm u i
      refine ⟨Function.update u i z, ?_, cmp.trans e⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hu j hj
  obtain ⟨z, hz, cmp⟩ := step univ
  exact le_sub_iff_add_le.mpr (cmp.trans (le_sub_iff_add_le.mp (h z fun i => hz i (mem_univ i))))

/-- For one object that may be withheld and finitely many independent bidders with full support on
a common finite ordered type set, interim winning chances that never fall with own type are
feasible exactly when they are nonnegative and, for every choice of an inclusive upper tail or the
empty set per bidder, the promised wins on those tails total at most the chance that someone
qualifies. -/
theorem asymmetric_border (hm : ∀ i, Monotone (q i)) :
    Reduced F q ↔ (∀ i t, 0 ≤ q i t) ∧ Cutoffs F q := by
  rw [independent_iff, cutoffs_iff hm]

end Tails

section Rank
variable [Fintype I] [DecidableEq I] [DecidableEq T]

def rank (F : Prior I T) (k : Finset (I × T)) : ℝ :=
  ∑ r ∈ sources pair k, F.prob r

/-- For independent full-support laws on finite type sets, the probability of at least one match is a normalized, nondecreasing and submodular rank on bidder-type pairs. -/
theorem rank_properties (F : Prior I T) :
    rank F ∅ = 0 ∧ Monotone (rank F) ∧
    ∀ a b, rank F (a ∪ b) + rank F (a ∩ b) ≤ rank F a + rank F b := by
  have mono {a b : Finset (I × T)} (h : a ⊆ b) :
      sources pair a ⊆ sources pair b := by
    intro r hr
    obtain ⟨i, hi⟩ := sources_iff.mp hr
    exact sources_iff.mpr ⟨i, h hi⟩
  have weight {u v : Finset (I → T)} (h : u ⊆ v) :
      ∑ r ∈ u, F.prob r ≤ ∑ r ∈ v, F.prob r :=
    sum_le_sum_of_subset_of_nonneg h (fun r _ _ => (F.prob_pos r).le)
  refine ⟨by simp [rank, sources], fun _ _ h => weight (mono h), fun a b => ?_⟩
  have union : sources pair (a ∪ b) = sources pair a ∪ sources pair b := by
    ext r
    simp only [sources_iff, mem_union, exists_or]
  have inter : sources pair (a ∩ b) ⊆ sources pair a ∩ sources pair b :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  unfold rank
  rw [union]
  conv_rhs => rw [← sum_union_inter]
  exact add_le_add_right (weight inter) _

/-- For one object that may be withheld and finitely many independent bidders with full support on
a common finite type set, the feasible unconditional winning probabilities without incentive
constraints form a polymatroid in which each entry is nonnegative and each set of bidder–type
pairs has total weight at most the chance that one of those pairs occurs. -/
theorem polymatroid (F : Prior I T) (x : I × T → ℝ) :
    (∃ q, Reduced F q ∧ joint F q = x) ↔
      0 ≤ x ∧ ∀ k, ∑ z ∈ k, x z ≤ rank F k := by
  constructor
  · rintro ⟨q, h, rfl⟩
    exact ⟨fun z => mul_nonneg (F.pos _ _).le (h.nonneg _ _), (reduced_iff.mp h).2⟩
  · rintro ⟨nn, cuts⟩
    let q : Target I T := fun i t => x (i,t) / F.mass i t
    have e : joint F q = x := funext fun z => mul_div_cancel₀ _ (F.pos _ _).ne'
    refine ⟨q, reduced_iff.mpr ⟨fun i t => div_nonneg (nn _) (F.pos i t).le, ?_⟩, e⟩
    rw [e]
    exact cuts

end Rank
end
end Vohra.Exchange
