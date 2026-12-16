module

public import Vohra.Network.Paths
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-! Chapter 3. Attainment in finite networks and the role of reachability. -/

namespace Vohra.Network
open Quiver
variable {V : Type} [Quiver V] {s t : V} {w : V → V → ℝ}

/-- Only closed walks that can occur on a trip from s to t matter for that trip. -/
def SafeRoute (w : V → V → ℝ) (s t : V) : Prop :=
  ∀ i, Path s i → Path i t → ∀ c : Path i i, 0 ≤ cost w c

theorem vertices_prefix {a b c : V} (l : Path a b) (r : Path b c) :
    l.vertices <+: (l.comp r).vertices := by
  induction r with
  | nil => simp
  | cons r e ih =>
    rw [Path.comp_cons, Path.vertices_cons, List.concat_eq_append]
    exact ih.trans (List.prefix_append _ _)

theorem simplify_path (p : Path s t) (h : SafeRoute w s t) :
    ∃ q : Path s t, q.vertices.Nodup ∧ cost w q ≤ cost w p := by
  induction p with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | @cons i j p e ih =>
    obtain ⟨q, hn, hq⟩ := ih (fun a l r => h a l (r.cons e))
    by_cases hj : j ∈ q.vertices
    · obtain ⟨l, r, rfl⟩ := q.exists_eq_comp_of_mem_vertices hj
      have hl := hn.sublist (vertices_prefix l r).sublist
      refine ⟨l, hl, ?_⟩
      have hc := h j l .nil (r.cons e)
      rw [cost_comp] at hq
      rw [cost_cons] at hc ⊢
      linarith
    · refine ⟨q.cons e, by simp only [Path.vertices_cons, List.nodup_concat, hj, hn, not_false_eq_true,
          and_self], ?_⟩
      simp only [cost_cons]
      exact add_le_add_left hq _

theorem safe_of_bdd (h : BddBelow (lengths w s t)) : SafeRoute w s t := by
  intro i l r c
  obtain ⟨b, hb⟩ := h
  have hl : BddBelow (lengths w s i) := by
    refine ⟨b - cost w r, ?_⟩
    rintro _ ⟨p, rfl⟩
    have := hb (show cost w (p.comp r) ∈ lengths w s t from ⟨_, rfl⟩)
    rw [cost_comp] at this
    linarith
  have hle : dist w s i - cost w c ≤ dist w s i := by
    apply le_dist ⟨l⟩
    intro p
    have := dist_le hl (p.comp c)
    rw [cost_comp] at this
    linarith
  linarith

variable [Fintype V]

private theorem bounded_costs_finite (w : V → V → ℝ) (s t : V) (n : ℕ) :
    {d | ∃ p : Path s t, p.length ≤ n ∧ cost w p = d}.Finite := by
  induction n generalizing t with
  | zero =>
    apply (Set.finite_singleton (0 : ℝ)).subset
    rintro _ ⟨p, hp, rfl⟩
    cases p with
    | nil => simp
    | cons => simp at hp
  | succ n ih =>
    have hf := Set.finite_iUnion fun i : V => (ih i).image (fun x => x + w i t)
    apply (hf.insert 0).subset
    rintro _ ⟨p, hp, rfl⟩
    cases p with
    | nil => simp
    | @cons i _ p e =>
      apply Set.mem_insert_of_mem
      exact Set.mem_iUnion.mpr ⟨i, _, ⟨p, by simpa using hp, rfl⟩, (cost_cons w p e).symm⟩

private def simpleCosts (w : V → V → ℝ) (s t : V) : Set ℝ :=
  {d | ∃ p : Path s t, p.vertices.Nodup ∧ cost w p = d}

private theorem simple_finite (w : V → V → ℝ) (s t : V) : (simpleCosts w s t).Finite := by
  apply (bounded_costs_finite w s t (Fintype.card V)).subset
  rintro _ ⟨p, hp, rfl⟩
  have hn := hp.length_le_card
  rw [Path.vertices_length] at hn
  exact ⟨p, by omega, rfl⟩

/-- In a finite directed network with one real cost per allowed ordered pair and a route
from s to t, some simple path minimizes cost among all s-to-t walks exactly when every
closed walk reachable from s and able to reach t has nonnegative cost (corrected Corollary
3.4.2). -/
theorem shortest_iff (hr : Nonempty (Path s t)) :
    (∃ p : Path s t, p.vertices.Nodup ∧ ∀ q : Path s t, cost w p ≤ cost w q) ↔
      SafeRoute w s t := by
  constructor
  · rintro ⟨p, _, hp⟩
    apply safe_of_bdd
    refine ⟨cost w p, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hp q
  · intro h
    obtain ⟨r⟩ := hr
    obtain ⟨q, hn, _⟩ := simplify_path r h
    obtain ⟨d, ⟨p, hp, rfl⟩, hmin⟩ := Set.exists_min_image _ id (simple_finite w s t)
      ⟨_, q, hn, rfl⟩
    refine ⟨p, hp, fun r => ?_⟩
    obtain ⟨q, hn, hq⟩ := simplify_path r h
    exact le_trans (hmin _ ⟨q, hn, rfl⟩) hq

/-- In any finite directed network, even if disconnected, real vertex prices can rise by at
most the prescribed real cost on each allowed ordered pair exactly when every closed walk
has nonnegative total cost. -/
theorem finite_feasible_iff : (∃ u, Potential w u) ↔ NoNegative w := by
  constructor
  · rintro ⟨u, h⟩
    exact h.noNegative
  · intro h
    have best (t : V) : ∃ d : ℝ, (∃ s, ∃ p : Path s t, cost w p = d) ∧
        ∀ s, ∀ q : Path s t, d ≤ cost w q := by
      have hf := Set.finite_iUnion fun s => simple_finite w s t
      obtain ⟨d, hd, hmin⟩ := Set.exists_min_image _ id hf
        ⟨0, Set.mem_iUnion.mpr ⟨t, .nil, by simp, cost_nil w t⟩⟩
      obtain ⟨s, p, _, he⟩ := Set.mem_iUnion.mp hd
      refine ⟨d, ⟨s, p, he⟩, fun i q => ?_⟩
      obtain ⟨r, hn, hr⟩ := simplify_path q (w := w) fun j _ _ => h j
      exact le_trans (hmin _ (Set.mem_iUnion.mpr ⟨i, r, hn, rfl⟩)) hr
    choose u hu using best
    refine ⟨u, ?_⟩
    intro i j e
    obtain ⟨s, p, he⟩ := (hu i).1
    have := (hu j).2 s (p.cons e)
    rw [cost_cons, he] at this
    linarith

end Vohra.Network
