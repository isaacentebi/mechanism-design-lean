module

public import Vohra.IC.SaksYu
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! Example 4, pp. 48–49. Project the bundle to a favorite item at each
report. To lift the projected prices back, perturb one value at a time. -/

namespace Vohra.Examples.UnitDemand
open IC IC.Geometry Set
noncomputable section

inductive Bundle where
  | neither | a | b | both
  deriving Fintype

inductive Single where
  | neither | a | b
  deriving Fintype

abbrev Bid := ℝ × ℝ

def quadrant : Set Bid := {t | 0 ≤ t.1 ∧ 0 ≤ t.2}

def value (t : Bid) : Bundle → ℝ
  | .neither => 0
  | .a => t.1
  | .b => t.2
  | .both => max t.1 t.2

def types : Set (Bundle → ℝ) :=
  {u | u .neither = 0 ∧ 0 ≤ u .a ∧ 0 ≤ u .b ∧ u .both = max (u .a) (u .b)}

/-- All nonnegative unit-demand value vectors arise by recording the two item values. -/
theorem parametrization : types = value '' quadrant := by
  ext u
  constructor
  · rintro ⟨e, ha, hb, m⟩
    refine ⟨(u .a, u .b), ⟨ha, hb⟩, ?_⟩
    funext c
    cases c
    · exact e.symm
    · rfl
    · rfl
    · exact m.symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht.1, ht.2, rfl⟩

/-- With zero for nothing and the larger nonnegative item value for both,
the set of four outcome values is nonconvex. -/
theorem nonconvex : ¬ Convex ℝ types := by
  intro h
  have ha : value (1, 0) ∈ types := by norm_num [types, value]
  have hb : value (0, 1) ∈ types := by norm_num [types, value]
  have e := (h ha hb (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  norm_num [value] at e

def linear (t : Bid) : Single → ℝ
  | .neither => 0
  | .a => t.1
  | .b => t.2

def pick (s : Bid) : Bundle → Single
  | .neither => .neither
  | .a => .a
  | .b => .b
  | .both => if s.2 ≤ s.1 then .a else .b

def project (f : Bid → Bundle) (s : Bid) := pick s (f s)

private theorem own (s : Bid) (c : Bundle) : linear s (pick s c) = value s c := by
  cases c <;> try rfl
  by_cases h : s.2 ≤ s.1
  · simp [pick, h, linear, value]
  · simp [pick, h, linear, value, max_eq_right (le_of_not_ge h)]

private theorem lower (s t : Bid) (c : Bundle) : linear t (pick s c) ≤ value t c := by
  cases c <;> try exact le_rfl
  simp only [pick, value]
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

variable {f : Bid → Bundle}

/-- Replacing a reported bundle by the reporting type's favorite item
weakly increases every report-to-truth arc for unit-demand values. -/
theorem arc_le_projected (f : Bid → Bundle) (s t : Bid) :
    arc (table value f) s t ≤ arc (table linear (project f)) s t := by
  simp only [arc, table, project, own]
  exact sub_le_sub_left (lower s t _) _

/-- For unit demand, projecting each bundle to a favorite item preserves the two-cycle test. -/
theorem projected_pairs (h : Pairwise quadrant value f) :
    Pairwise quadrant linear (project f) := by
  intro s hs t ht
  rw [project, project, own, own]
  exact (add_le_add (lower t s _) (lower s t _)).trans (h s hs t ht)

private theorem projected_prices (h : Pairwise quadrant value f) :
    ∃ p, Obeys quadrant linear (project f) p := by
  have cq : Convex ℝ quadrant :=
    fun _ hs _ ht _ _ ha hb _ =>
      ⟨add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1),
       add_nonneg (mul_nonneg ha hs.2) (mul_nonneg hb ht.2)⟩
  have aff : AffineValues quadrant linear := by
    intro s _ t _ a b _ _ _ c
    cases c <;> simp [linear]
  have cont : ∀ c, Continuous (fun t => linear t c) := by
    intro c
    cases c
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  exact implements_iff.mp ((saks_yu cq aff cont).mpr (projected_pairs h))

-- At a bundle report s, raise just one coordinate above the old maximum.
-- Pairwise monotonicity forces the raised item to be the projected choice.
private theorem offer (h : Pairwise quadrant value f) {s : Bid} (hs : s ∈ quadrant)
    (e : f s = .both) (t : Bid) {δ : ℝ} (pos : 0 < δ) :
    ∃ r ∈ quadrant, linear t (project f r) = value t .both ∧
      linear r (project f r) ≤ linear r (project f s) + δ := by
  suffices ∃ r : Bid, s ≤ r ∧ value r .both = value s .both + δ ∧
      ∀ c, linear s c < linear r c → linear t c = value t .both by
    obtain ⟨r, le, gap, test⟩ := this
    have hr : r ∈ quadrant := ⟨hs.1.trans le.1, hs.2.trans le.2⟩
    have k := h s hs r hr
    rw [e, gap] at k
    have inc : linear s (project f r) < linear r (project f r) := by
      refine lt_of_le_of_lt (lower r s (f r)) ?_
      rw [project, own]
      linarith
    refine ⟨r, hr, test _ inc, ?_⟩
    have mono : linear s (project f s) ≤ linear r (project f s) := by
      cases project f s
      · exact le_rfl
      · exact le.1
      · exact le.2
    have bound : linear r (project f r) ≤ value r .both := by
      cases project f r
      · exact hr.1.trans (le_max_left _ _)
      · exact le_max_left _ _
      · exact le_max_right _ _
    have eq : linear s (project f s) = value s .both := by rw [project, own, e]
    linarith
  let m := max s.1 s.2
  have a : s.1 ≤ m + δ := (le_max_left _ _).trans (le_add_of_nonneg_right pos.le)
  have b : s.2 ≤ m + δ := (le_max_right _ _).trans (le_add_of_nonneg_right pos.le)
  rcases le_total t.2 t.1 with ht | ht
  · refine ⟨(m + δ, s.2), ⟨a, le_rfl⟩, max_eq_left b, ?_⟩
    rintro (_ | _ | _) inc
    · exact (lt_irrefl _ inc).elim
    · exact (max_eq_left ht).symm
    · exact (lt_irrefl _ inc).elim
  · refine ⟨(s.1, m + δ), ⟨le_rfl, b⟩, max_eq_right a, ?_⟩
    rintro (_ | _ | _) inc
    · exact (lt_irrefl _ inc).elim
    · exact (lt_irrefl _ inc).elim
    · exact (max_eq_right ht).symm

/-- For any deterministic rule on all nonnegative item pairs with unit demand,
the two-cycle condition makes every truthful projected price truthful for the original bundles. -/
theorem lift_prices (h : Pairwise quadrant value f) {p : Bid → ℝ}
    (hp : Obeys quadrant linear (project f) p) : Obeys quadrant value f p := by
  intro t ht s hs
  rw [← own t (f t)]
  change value t (f s) - p s ≤ linear t (project f t) - p t
  by_cases e : f s = .both
  · rw [e]
    apply le_of_forall_pos_le_add
    intro δ pos
    obtain ⟨r, hr, eq, bound⟩ := offer h hs e t pos
    linarith [hp r hr s hs, hp t ht r hr]
  · have eq : value t (f s) = linear t (project f s) := by
      unfold project
      cases k : f s <;> first | rfl | exact (e k).elim
    rw [eq]
    exact hp t ht s hs

/-- For one buyer with any nonnegative private values for two indivisible goods, zero for neither
and the larger value for both, a deterministic rule admits real charges making honesty maximize
value minus charge exactly when no pair of types gains in total by swapping bundles (Example 4). -/
theorem example4 (F : (Bundle → ℝ) → Bundle) :
    Implementable (restricted types (fun u c => u c) F) ↔
      Pairwise types (fun u c => u c) F := by
  rw [implements_iff, parametrization]
  constructor
  · exact fun ⟨_, hp⟩ => hp.pairwise
  intro h
  let f := F ∘ value
  have pair : Pairwise quadrant value f :=
    fun s hs t ht => h _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  obtain ⟨p, hp⟩ := projected_prices pair
  refine ⟨fun u => p (u .a, u .b), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
  exact lift_prices pair hp t ht s hs

/-- For a deterministic rule defined on just the four-coordinate types (0,x,y,max(x,y)) for all
nonnegative private item values x and y, real charges can make honesty maximize value minus charge
exactly when no two types gain in total by swapping their assigned bundles (Example 4). -/
theorem example4_on_types (F : ↥types → Bundle) :
    Implementable (table (fun (t : ↥types) c => t.val c) F) ↔
      ∀ s t : ↥types, s.val (F t) + t.val (F s) ≤ s.val (F s) + t.val (F t) := by
  classical
  let G (u : Bundle → ℝ) := if h : u ∈ types then F ⟨u, h⟩ else .neither
  have eq (s : ↥types) : G s.val = F s := by simp [G, s.property]
  have agree : restricted types (fun u c => u c) G =
      table (fun (t : ↥types) c => t.val c) F := by
    funext t s
    exact congrArg t.val (eq s)
  rw [← agree, example4]
  constructor
  · intro h s t
    simpa only [eq] using h _ s.property _ t.property
  · intro h s hs t ht
    simpa only [G, dite_eq_left hs, dite_eq_left ht] using h ⟨s, hs⟩ ⟨t, ht⟩

def efficient (t : Bid) : Bundle :=
  if max t.1 t.2 = 0 then .neither else if t.2 ≤ t.1 then .both else .b

/-- For nonnegative item values, zero for nothing and the larger value for both goods, a truthful
free rule assigning nothing, both and the second good along (0,0) → (1,0) → (0,2) can raise this
path’s cost from 1 to 3 when each bundle is replaced by the reported favorite item. -/
theorem printed_step_fails :
    Obeys quadrant value efficient (fun _ => 0) ∧
    Pairwise quadrant value efficient ∧
    efficient (0, 0) = .neither ∧ efficient (1, 0) = .both ∧ efficient (0, 2) = .b ∧
    arc (table value efficient) (0, 0) (1, 0) +
      arc (table value efficient) (1, 0) (0, 2) = 1 ∧
    arc (table linear (project efficient)) (0, 0) (1, 0) +
      arc (table linear (project efficient)) (1, 0) (0, 2) = 3 := by
  have best (t : Bid) : value t (efficient t) = max t.1 t.2 := by
    unfold efficient
    split_ifs
    · rename_i h
      exact h.symm
    · rfl
    · rename_i h
      exact (max_eq_right (le_of_not_ge h)).symm
  have ok : Obeys quadrant value efficient (fun _ => 0) := by
    intro t ht s _
    rw [best, sub_zero, sub_zero]
    cases efficient s
    · exact ht.1.trans (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_rfl
  refine ⟨ok, ok.pairwise, ?_⟩
  norm_num [arc, table, value, linear, project, pick, efficient]

end
end Vohra.Examples.UnitDemand
