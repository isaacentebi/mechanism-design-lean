module

public import Vohra.Network.Support
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Theorem 3.3.1. Peel off as much as possible of one supported path or cycle.
The induction measure counts positive arcs and nodes of nonzero balance. -/

namespace Vohra.Network.Flow
open Finset Quiver
attribute [local instance] complete
noncomputable section
variable {V : Type} [Fintype V] {x y : Flow V}

private abbrev Index (V : Type) := (V × V) ⊕ (V × Bool)

private def coord (x : Flow V) : Index V → ℝ
  | .inl (i,j) => x i j
  | .inr (i,true) => balance x i
  | .inr (i,false) => -balance x i

private def active (x : Flow V) := univ.filter (fun k => 0 < coord x k)

private theorem active_iff {k : Index V} : k ∈ active x ↔ 0 < coord x k := by
  simp [active]

private theorem coord_sub (x y : Flow V) (r : ℝ) (i : Index V) :
    coord (x - r • y) i = coord x i - r * coord y i := by
  rcases i with ⟨i,j⟩ | ⟨i,_ | _⟩ <;> simp [coord, balance_sub, balance_smul]; ring

private theorem shrink (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : active y ⊆ active x) (hn : (active y).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ 0 ≤ x - r • y ∧ active (x - r • y) ⊂ active x := by
  obtain ⟨k, hk, hmin⟩ := exists_min_image _ (fun i => coord x i / coord y i) hn
  let r := coord x k / coord y k
  have hr : 0 < r := div_pos (active_iff.mp (hs hk)) (active_iff.mp hk)
  have lower (i : Index V) (hp : 0 < coord y i) : r * coord y i ≤ coord x i :=
    (le_div_iff₀ hp).mp (hmin i (active_iff.mpr hp))
  have sub : active (x - r • y) ⊆ active x := by
    intro i hi
    rw [active_iff, coord_sub] at hi
    rw [active_iff]
    by_cases h : 0 ≤ coord y i
    · linarith [mul_nonneg hr.le h]
    have hn := lt_of_not_ge h
    rcases i with ⟨i,j⟩ | ⟨i,_ | _⟩
    · exact (not_lt.mpr (hy i j) hn).elim
    · have hle := lower (.inr (i,true)) (by simpa [coord] using hn)
      simp only [coord] at hi hle ⊢
      linarith
    · have hle := lower (.inr (i,false)) (by simpa [coord] using hn)
      simp only [coord] at hi hle ⊢
      linarith
  refine ⟨r, hr, ?_, (ssubset_iff_of_subset sub).mpr ⟨k, hs hk, ?_⟩⟩
  · intro i j
    change 0 ≤ x i j - r * y i j
    rcases (show 0 ≤ y i j from hy i j).eq_or_lt with he | hp
    · rw [← he, mul_zero, sub_zero]
      exact hx i j
    exact sub_nonneg.mpr (lower (.inl (i,j)) hp)
  · rw [active_iff, coord_sub]
    simp [r, div_mul_cancel₀ _ (active_iff.mp hk).ne']

variable [DecidableEq V] {s t : V} {p : Route s t}

private theorem piece_subset (hp : Piece (balance x) p) (hs : Supported x p) :
    active (incidence p) ⊆ active x := by
  intro i hi
  rw [active_iff] at hi ⊢
  rcases i with ⟨i,j⟩ | ⟨i,flag⟩
  · exact hs i j hi
  rcases hp with ⟨_, hb, hc⟩ | ⟨he, _⟩
  · cases flag <;> simp only [coord, balance_inc, demand] at hi ⊢ <;>
      split_ifs at hi <;> subst_vars <;> linarith
  · subst t
    cases flag <;> simp [coord] at hi

theorem peel (hx : 0 ≤ x) (hp : Piece (balance x) p) (hs : Supported x p) :
    ∃ r : ℝ, 0 < r ∧ 0 ≤ x - r • incidence p := by
  obtain ⟨i,j,hij⟩ := hp.used
  obtain ⟨r,hr,hl,_⟩ := shrink hx (fun i j => inc_nn p i j) (piece_subset hp hs)
    ⟨.inl (i,j), active_iff.mpr hij⟩
  exact ⟨r,hr,hl⟩

/-- A nonnegative shipment along a single walk. -/
structure Shipment (V : Type) where
  src : V
  dst : V
  path : Route src dst
  amount : ℝ
  positive : 0 < amount

def assemble (l : List (Shipment V)) : Flow V :=
  (l.map fun q => q.amount • incidence q.path).sum

def net (l : List (Shipment V)) : V → ℝ :=
  (l.map fun q => q.amount • demand q.src q.dst).sum

omit [Fintype V] in
theorem assemble_nn (l : List (Shipment V)) : 0 ≤ assemble l := by
  induction l with
  | nil => simp [assemble]
  | cons q l ih =>
    change 0 ≤ q.amount • incidence q.path + assemble l
    intro i j
    exact add_nonneg (mul_nonneg q.positive.le (inc_nn q.path i j)) (ih i j)

theorem balance_assemble (l : List (Shipment V)) : balance (assemble l) = net l := by
  induction l with
  | nil => simp [assemble, net]
  | cons q l ih =>
    change balance (q.amount • incidence q.path + assemble l) = q.amount • demand q.src q.dst + net l
    rw [balance_add, balance_smul, balance_inc, ih]

/-- In a finite directed network, a finite list of positive real shipments along walks
meeting the specified net demands determines a unique nonnegative flow with those balances
when each traversal adds the shipment amount to its arc (Theorem 3.3.1). -/
theorem compose (l : List (Shipment V)) {b : V → ℝ} (hb : net l = b) :
    ∃! x, x = assemble l ∧ 0 ≤ x ∧ balance x = b := by
  exact ⟨_, ⟨rfl, assemble_nn l, (balance_assemble l).trans hb⟩, fun _ h => h.1⟩

private theorem split_flow (x : Flow V) (hx : 0 ≤ x) :
    ∃ l : List (Shipment V), assemble l = x ∧ ∀ q ∈ l, Piece (balance x) q.path := by
  induction n : (active x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = 0
    · exact ⟨[], by simp [assemble, he], by simp⟩
    obtain ⟨s,t,p,hp,hs⟩ := supported_piece hx he
    obtain ⟨i,j,hij⟩ := hp.used
    obtain ⟨r,hr,hl,hsub⟩ := shrink hx (fun i j => inc_nn p i j) (piece_subset hp hs)
      ⟨.inl (i,j), active_iff.mpr hij⟩
    obtain ⟨l,hlx,hpieces⟩ := ih _ (n ▸ card_lt_card hsub) _ hl rfl
    refine ⟨⟨s,t,p,r,hr⟩ :: l, ?_, ?_⟩
    · change r • incidence p + assemble l = x
      rw [hlx, add_sub_cancel]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      rcases hpieces q hq with ⟨hn,hb,hc⟩ | hcy
      · refine .inl ⟨hn, ?_, ?_⟩
        · have hh : 0 < coord x (.inr (q.src,false)) :=
            active_iff.mp (hsub.1 (active_iff.mpr (by simpa [coord] using hb)))
          simpa [coord] using hh
        · exact active_iff.mp (hsub.1 ((active_iff (k := .inr (q.dst,true))).mpr hc))
      exact .inr hcy

/-- Every nonnegative real flow on a finite directed network is a finite sum of positive
shipments along simple supply-to-demand paths and nonempty simple cycles with exactly the
original net inflows (Theorem 3.3.1). -/
theorem decomposition (hx : 0 ≤ x) :
    ∃ l : List (Shipment V), assemble l = x ∧ net l = balance x ∧
      ∀ q ∈ l, Piece (balance x) q.path := by
  obtain ⟨l,h,hp⟩ := split_flow x hx
  exact ⟨l, h, by rw [← balance_assemble, h], hp⟩

end
end Vohra.Network.Flow
