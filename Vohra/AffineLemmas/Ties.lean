module

public import Vohra.AffineLemmas.Arcs
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Counterexamples on the book's entire nonnegative domain. The first
agent gets a favorite. When only left and right tie for first place, left
wins if the outside option has positive value and right wins otherwise.
When the outside option and left both rank first, the second agent chooses
between them, with ties going to the outside option. -/

namespace Vohra.Roberts.Ties
open IC Function Set
open scoped Pointwise
noncomputable section

abbrev Alt := Option Bool
abbrev left : Alt := some false
abbrev right : Alt := some true
abbrev values := full Bool Alt

def pick (u : Alt → ℝ) : Alt :=
  if u left ≤ u none ∧ u right ≤ u none then none
  else if u right < u left ∨ (u right = u left ∧ 0 < u none) then left else right

def choose (r : Bool → Values Alt) :=
  if pick (r false).val = none ∧ (r false).val left = (r false).val none then
    if (r true).val none < (r true).val left then left else none
  else pick (r false).val

theorem best (u : Alt → ℝ) (a : Alt) : u a ≤ u (pick u) := by
  unfold pick
  split
  · rename_i top
    rcases a with _ | (_ | _)
    · exact le_rfl
    · exact top.1
    · exact top.2
  rename_i low
  split
  · rename_i win
    have le : u right ≤ u left := win.elim (fun h => h.le) (fun h => h.1.le)
    rcases a with _ | (_ | _)
    · exact le_of_not_ge fun h => low ⟨h, le.trans h⟩
    · exact le_rfl
    · exact le
  rename_i lose
  have le : u left ≤ u right := le_of_not_gt fun h => lose (.inl h)
  rcases a with _ | (_ | _)
  · exact le_of_not_ge fun h => low ⟨le.trans h, h⟩
  · exact le
  · exact le_rfl

theorem first_best (r : Bool → Values Alt) (a : Alt) :
    (r false).val a ≤ (r false).val (choose r) := by
  have k := best (r false).val a
  unfold choose
  split
  · rename_i tied
    rw [tied.1] at k
    split
    · rwa [tied.2]
    exact k
  exact k

def tie (n : ℕ) (_ : Bool) : Values Alt :=
  ⟨fun a => if a = none then n else 2, by rintro (_ | a) <;> simp⟩

theorem pick_right : choose (tie 0) = right := by norm_num [choose, pick, tie, left, right]
theorem pick_left : choose (tie 1) = left := by norm_num [choose, pick, tie, left, right]
theorem pick_outside : choose (tie 2) = none := by norm_num [choose, pick, tie, left, right]

/-- For two quasilinear agents with all nonnegative private values for left, right and outside,
choosing a favorite of the first agent at zero prices reaches every outcome and makes truth a
dominant strategy when left beats right in a two-way tie exactly if outside has positive value,
outside wins a tie with right alone and the second agent settles any top tie between left and
outside, favoring outside if indifferent. -/
theorem truthful : Surjective choose ∧ DSIC values choose (fun _ _ => 0) := by
  constructor
  · rintro (_ | (_ | _))
    · exact ⟨_, pick_outside⟩
    · exact ⟨_, pick_left⟩
    · exact ⟨_, pick_right⟩
  intro i r t s
  cases i
  · simpa [slice, table, values, full] using
      first_best (update r false t) (choose (update r false s))
  simp [slice, table, values, full, choose]
  split_ifs <;> linarith

/-- For two agents with all nonnegative values for left, right and outside, choosing the
first agent’s favorite under the tie rule specified in the definition allows unrestricted
value differences, reaches every outcome and prevents two types of one agent from gaining
combined value by swapping outcomes at a fixed opposing report. -/
theorem rule : Rule values choose := of_dsic full_rich truthful.1 truthful.2

theorem three : Arrow.Three Alt := ⟨none, left, right, by decide, by decide, by decide⟩

/-- For two quasilinear agents with unrestricted nonnegative private values, a truthful rule
choosing a favorite of the first agent at zero prices can switch from left to right when both agents
still value each at 2 but lower their outside value from 1 to 0, improving left’s advantage over
outside for both. -/
theorem weak_step_counterexample :
    choose (tie 1) = left ∧ choose (tie 0) = right ∧
    gap values (tie 1) left right = gap values (tie 0) left right ∧
    ∀ i, gap values (tie 1) left none i < gap values (tie 0) left none i := by
  refine ⟨pick_left, pick_right, ?_, ?_⟩
  · funext i
    simp [gap, values, full, tie, left, right]
  intro i
  norm_num [gap, values, full, tie, left]

theorem left_zero : (0 : Bool → ℝ) ∈ U values choose right left :=
  ⟨tie 1, pick_left, funext fun _ => sub_self _⟩

theorem right_zero : (0 : Bool → ℝ) ∈ U values choose left right :=
  ⟨tie 0, pick_right, funext fun _ => sub_self _⟩

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can select left when
both agents tie left and right and select right when both value it 1 more than left. -/
theorem sign_counterexample :
    (0 : Bool → ℝ) ∈ U values choose right left ∧
    -(0 : Bool → ℝ) + (1 : ℝ) • (1 : Bool → ℝ) ∈ U values choose left right := by
  refine ⟨left_zero, rule.U_upper (by decide) ?_ right_zero⟩
  intro i
  simp

theorem first_nonneg {a b : Alt} {x : Bool → ℝ} (hx : x ∈ U values choose a b) :
    0 ≤ x false := by
  obtain ⟨r, hr, rfl⟩ := hx
  have k := first_best r a
  rw [hr] at k
  exact sub_nonneg.mpr k

theorem first_pos {x : Bool → ℝ} (hx : x ∈ U values choose none right) : 0 < x false := by
  obtain ⟨r, hr, rfl⟩ := hx
  apply sub_pos.mpr
  by_contra! le
  have k := first_best r left
  rw [hr] at k
  have outside : pick (r false).val = none := ite_eq_left ⟨k.trans le, le⟩
  unfold choose at hr
  rw [outside] at hr
  split_ifs at hr
  contradiction

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can select outside
over right with both agents indifferent on the boundary of the winning gaps, yet never select right
over outside with both indifferent. -/
theorem reverse_counterexample :
    (0 : Bool → ℝ) ∈ U values choose right none ∧
    (0 : Bool → ℝ) ∉ interior (U values choose right none) ∧
    -(0 : Bool → ℝ) ∉ U values choose none right := by
  refine ⟨⟨tie 2, pick_outside, by funext i; norm_num [gap, values, full, tie, right]⟩, ?_, ?_⟩
  · obtain ⟨w, hw, cut⟩ := rule.support three
    have hn : 0 ≤ height values choose right none := by
      apply (rule.height_glb right none).2
      rintro _ ⟨x, hx, rfl⟩
      exact (first_nonneg hx).trans (Finset.le_sup' x (Finset.mem_univ false))
    rw [(cut right none (by decide)).interior_eq hw]
    simpa using hn
  intro mem
  simpa using first_pos mem

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can allow opposite
winning gaps to sum to zero for left and right while ruling out that sum for right and outside. -/
theorem raw_sums_differ :
    (0 : Bool → ℝ) ∈ U values choose right left + U values choose left right ∧
    (0 : Bool → ℝ) ∉ U values choose right none + U values choose none right := by
  refine ⟨by simpa using Set.add_mem_add left_zero right_zero, ?_⟩
  intro mem
  obtain ⟨x, hx, y, hy, eq⟩ := Set.mem_add.mp mem
  have e := congrFun eq false
  simp only [Pi.add_apply, Pi.zero_apply] at e
  linarith [first_nonneg hx, first_pos hy]

def vertical (s : ℝ) (i : Bool) := if i then s else 0

def favorLeft (n : ℕ) : Values Alt :=
  ⟨fun a => if a = left then n else 0, by intro a; by_cases e : a = left <;> simp [e]⟩

private theorem outside_veto : vertical (-1) ∉ U values choose none left := by
  rintro ⟨r, hr, eq⟩
  have f : (r false).val left = (r false).val none := sub_eq_zero.mp (congrFun eq false)
  have s : ¬ (r true).val none < (r true).val left := by
    have neg : (r true).val left - (r true).val none = -1 := congrFun eq true
    linarith
  have k := first_best r right
  rw [hr] at k
  have outside : pick (r false).val = none := ite_eq_left ⟨f.le, k.trans f.le⟩
  simp [choose, outside, f, s, left] at hr

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can admit winning
gaps along outside → left → right → left while both the two-step sum and the three-step sum fail to
occur between their respective endpoints without the positive increments in Lemmas 4.2.19 and
4.2.21. -/
theorem zero_increment_counterexample :
    ∃ x ∈ U values choose none left, ∃ y ∈ U values choose left right,
    ∃ z ∈ U values choose right left, x + y ∉ U values choose none right ∧
      x + y + z ∉ U values choose none left := by
  have hx : vertical 1 ∈ U values choose none left := by
    refine ⟨update (tie 2) true (favorLeft 1), ?_, ?_⟩
    · norm_num [choose, pick, tie, favorLeft, left, right]
    funext i
    cases i <;> norm_num [gap, values, full, vertical, tie, favorLeft, left]
  have hy : vertical (-2) ∈ U values choose left right := by
    refine ⟨update (tie 0) true (favorLeft 2), ?_, ?_⟩
    · norm_num [choose, pick, tie, left, right]
    funext i
    cases i <;> norm_num [gap, values, full, vertical, tie, favorLeft, left, right]
  refine ⟨_, hx, _, hy, _, left_zero, ?_⟩
  rw [show vertical 1 + vertical (-2) = vertical (-1) by
    funext i; cases i <;> norm_num [vertical], add_zero]
  exact ⟨fun h => (lt_irrefl (0 : ℝ)) (first_pos h), outside_veto⟩

theorem vertical_mem (s : ℝ) : vertical s ∈ U values choose right left := by
  obtain ⟨t, z, val⟩ := (full_rich (I := Bool) (A := Alt)) true (fun a => if a = left then s else 0)
  refine ⟨update (tie 1) true t, by norm_num [choose, pick, tie, left, right], ?_⟩
  funext i
  cases i
  · simp [gap, values, full, tie, vertical, left, right]
  simp [gap, values, val, vertical, left, right]

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can have distinct
sums of opposite winning gaps between left and right whose midpoint lies on the boundary of the
attainable sums. -/
theorem midpoint_counterexample :
    let S := U values choose right left + U values choose left right
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (1/2 : ℝ) • x + (1/2 : ℝ) • y ∉ interior S := by
  intro S
  have mem (s : ℝ) : vertical s ∈ S := by
    simpa [S] using Set.add_mem_add (vertical_mem s) right_zero
  refine ⟨_, mem 1, _, mem (-1), ?_, ?_⟩
  · intro eq
    have e := congrFun eq true
    norm_num [vertical] at e
  rw [← smul_add, show vertical 1 + vertical (-1) = 0 by
    funext i; cases i <;> norm_num [vertical], smul_zero]
  exact rule.zero_not_interior_sum _ _

def secondWeight (i : Bool) : ℝ := if i then 1 else 0

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can give the arc from
right to left cost −∞ and that round trip negative cost when only the second agent counts, while the
round trip from right to itself costs zero. -/
theorem diagonal_counterexample :
    Feasible secondWeight ∧ arcInf values choose secondWeight right left = ⊥ ∧
    arcInf values choose secondWeight right left + arcInf values choose secondWeight left right < 0 ∧
    arcInf values choose secondWeight right right + arcInf values choose secondWeight right right = 0 := by
  have bot : arcInf values choose secondWeight right left = ⊥ := by
    apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro t
    apply (arcInf_le (vertical_mem (t - 1))).trans_lt
    rw [EReal.coe_lt_coe_iff]
    simp [dotProduct, secondWeight, vertical]
  refine ⟨⟨fun i => by cases i <;> simp [secondWeight], by simp [secondWeight]⟩, bot, ?_, ?_⟩
  · rw [bot, EReal.bot_add]
    exact EReal.bot_lt_zero
  simp [rule.arcInf_self]

/-- For two quasilinear agents with unrestricted nonnegative private values for left, right and
outside, a truthful rule choosing a favorite of the first agent at zero prices can attain zero gaps
in both directions between left and right, yet adding 1 or 2 to each agent’s zero total cannot give
a gap from right to itself. -/
theorem closed_chain_counterexample :
    (0 : Bool → ℝ) ∈ U values choose right left ∧
    (0 : Bool → ℝ) ∈ U values choose left right ∧
    (0 : Bool → ℝ) ∈ U values choose right right ∧
    (0 : Bool → ℝ) + 0 + (1 : ℝ) • 1 ∉ U values choose right right ∧
    (0 : Bool → ℝ) + 0 + 0 + (2 * 1 : ℝ) • 1 ∉ U values choose right right := by
  refine ⟨left_zero, right_zero, by rw [rule.U_self]; exact mem_singleton _, ?_, ?_⟩ <;>
    rw [rule.U_self, mem_singleton_iff] <;> intro eq <;>
    have k := congrFun eq false <;> norm_num at k

end
end Vohra.Roberts.Ties
