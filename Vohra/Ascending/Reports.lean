module

public import Vohra.Ascending.Incentives

@[expose] public section

/-! Ascending implementation in §5.4.1. The auctioneer can use just the
reported demand correspondences and prices. A fixed choice from a finite
set makes all ties consistent across valuation profiles. -/

namespace Vohra.Ascending
open Finset
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype B] [Nonempty B]
  {m : A → I → B} {e : B} {v w p q : I → B → ℝ} {a z : A}

def SameDemand (v w p : I → B → ℝ) := ∀ i, demand v p i = demand w p i

theorem SameDemand.buyer (h : SameDemand v w p) (i : I) (x : B) :
    Demands v p i x ↔ Demands w p i x := by rw [← mem_demand, ← mem_demand, h i]

variable [Fintype I]

theorem SameDemand.active (hv : Normal e v) (hw : Normal e w) (hp : Normal e p)
    (h : SameDemand v w p) : Ascending.active v p = Ascending.active w p := by
  ext i
  constructor
  · intro hi
    exact by_contra fun miss =>
      active_nonempty hv hp hi ((h.buyer i e).mpr (inactive_empty hw hp miss))
  · intro hi
    exact by_contra fun miss =>
      active_nonempty hw hp hi ((h.buyer i e).mp (inactive_empty hv hp miss))

theorem SameDemand.served (h : SameDemand v w p) (m : A → I → B) (a : A) :
    Ascending.served m v p a = Ascending.served m w p a := by
  ext i
  rw [mem_served, mem_served]
  exact h.buyer _ _

variable [Fintype A] [Nonempty A] [DecidableEq I]

def pick {X : Type} (L : Finset X) (h : L.Nonempty) := Classical.choose h

def groups (m : A → I → B) (e : B) (v p : I → B → ℝ) :=
  univ.filter (MinimalShortage m e v p)

def winners (m : A → I → B) (v p : I → B → ℝ) :=
  univ.filter (Clears m v p)

def selected (m : A → I → B) (e : B) (v : I → B → ℝ) : Policy I B :=
  fun p K => ∃ h, K = pick (groups m e v p) h

theorem selection (m : A → I → B) (e : B) (v : I → B → ℝ) :
    CanChoose m e v (selected m e v) := by
  intro p _ h
  obtain ⟨K, hK⟩ := h.minimal
  have ne : (groups m e v p).Nonempty := ⟨K, mem_filter.mpr ⟨mem_univ _, hK⟩⟩
  exact ⟨pick _ ne, (mem_filter.mp (Classical.choose_spec ne)).2, ne, rfl⟩

omit [DecidableEq I] in
theorem SameDemand.winners (h : SameDemand v w p) :
    Ascending.winners m v p = Ascending.winners m w p := by
  ext z
  simp only [Ascending.winners, mem_filter, Clears, h.buyer]

theorem SameDemand.groups (hv : Normal e v) (hw : Normal e w) (hp : Normal e p)
    (h : SameDemand v w p) : Ascending.groups m e v p = Ascending.groups m e w p := by
  have serve (K : Finset I) : CanServe m e v p K ↔ CanServe m e w p K := by
    simp only [CanServe, Compatible, h.served]
  ext K
  simp only [Ascending.groups, mem_filter, minimal_iff, h.active hv hw hp, serve]

variable [DecidableEq B]

omit [Fintype I] [Fintype A] [Nonempty A] in
theorem SameDemand.adjust (h : SameDemand v w p) (K : Finset I) :
    Ascending.adjust v p K = Ascending.adjust w p K := by
  funext i b
  simp only [adjusted, increment, h i]

def Result (m : A → I → B) (e : B) (v p : I → B → ℝ) (a : A) :=
  Finished m e v (selected m e v) p a ∧ ∃ h, a = pick (winners m v p) h

/-- At every normalized integral profile with free disposal, fixed
choices from the eligible groups and clearing assignments give a result. -/
theorem result_exists (env : Market m e v) : ∃ p a, Result m e v p a := by
  obtain ⟨n, p, a, path, done, _⟩ := termination env (selection _ _ _)
  have ne : (winners m v p).Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, done⟩⟩
  exact ⟨p, pick _ ne, ⟨⟨n, path⟩, (mem_filter.mp (Classical.choose_spec ne)).2⟩, ne, rfl⟩

private theorem determined {n : ℕ} (h : Path m e v (selected m e v) 0 n p)
    (g : Path m e v (selected m e v) 0 n q) : p = q := by
  induction h generalizing q with
  | refl => cases g; rfl
  | @step n p K path _ sel ih =>
    cases g with
    | @step _ r L path' _ sel' =>
      have eq := ih path'
      subst r
      obtain ⟨_, rfl⟩ := sel
      obtain ⟨_, rfl⟩ := sel'
      rfl

/-- With a fixed selection from every eligible set and integral
normalized values, the final prices and allocation are unique. -/
theorem Result.unique (env : Market m e v) (h : Result m e v p a) (g : Result m e v q z) :
    p = q ∧ a = z := by
  obtain ⟨⟨⟨n, path⟩, clear⟩, ha⟩ := h
  obtain ⟨⟨⟨t, path'⟩, clear'⟩, hz⟩ := g
  have cost := path.total env (initial _ _)
  have cost' := path'.total env (initial _ _)
  rw [(clears_iff env.values (path.prices env (initial _ _)).normal).mp ⟨a, clear⟩] at cost
  rw [(clears_iff env.values (path'.prices env (initial _ _)).normal).mp ⟨z, clear'⟩] at cost'
  have len : n = t := Nat.cast_inj (R := ℝ) |>.mp (by linarith)
  subst t
  have eq := determined path path'
  subst q
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- In a finite bundle market with at least one assignment, freedom to discard any buyer’s
bundle and nonnegative integer values (zero for nothing), two profiles give identical final
prices and assignments if full demands agree along the first run and both use fixed group and
assignment choices with unit raises from zero on every demanded bundle of a minimally
undersupplied group. -/
theorem demand_only (env : Market m e v) (env' : Market m e w)
    (seen : ∀ n r, Path m e v (selected m e v) 0 n r → SameDemand v w r)
    (h : Result m e v p a) (g : Result m e w q z) : p = q ∧ a = z := by
  have copy {n r} (path : Path m e v (selected m e v) 0 n r) :
      Path m e w (selected m e w) 0 n r := by
    induction path with
    | refl => exact .refl
    | @step n r K path short sel ih =>
      have same := seen n r path
      have eq := same.groups (m := m) env.values env'.values (path.prices env (initial _ _)).normal
      have k : K ∈ groups m e w r := eq ▸ mem_filter.mpr ⟨mem_univ _, short⟩
      unfold selected at sel
      rw [eq] at sel
      rw [same.adjust]
      exact ih.step (mem_filter.mp k).2 sel
  obtain ⟨⟨⟨n, path⟩, done⟩, won⟩ := h
  have eq := (seen _ _ path).winners (m := m)
  have k : a ∈ winners m w p := eq ▸ mem_filter.mpr ⟨mem_univ _, done⟩
  rw [eq] at won
  exact Result.unique env' ⟨⟨⟨n, copy path⟩, (mem_filter.mp k).2⟩, won⟩ g

end
end Vohra.Ascending
