module

public import Vohra.Network.Flow

@[expose] public section

/-! A nonzero nonnegative flow supports a simple source-to-sink path or a simple cycle. -/

namespace Vohra.Network.Flow
open Quiver Finset
attribute [local instance] complete
variable {V : Type} [DecidableEq V] {s t : V} {x : Flow V}

/-- The route uses only arcs carrying strictly positive flow. -/
def Supported (x : Flow V) (p : Route s t) : Prop :=
  ∀ i j, 0 < incidence p i j → 0 < x i j

theorem Supported.extend (p : Route s t) (hp : Supported x p)
    {k : V} (hx : 0 < x t k) : Supported x (p.cons (show t ⟶ k from ())) := by
  intro i j h
  by_cases he : i = t ∧ j = k
  · rwa [he.1, he.2]
  exact hp i j (by simpa [pulse, he] using h)

/-- A piece is either a simple path from a supply node to a demand node or a nonempty simple cycle. -/
def Piece (b : V → ℝ) (p : Route s t) : Prop :=
  (p.vertices.Nodup ∧ b s < 0 ∧ 0 < b t) ∨
    (s = t ∧ 0 < p.length ∧ p.vertices.dropLast.Nodup)

theorem Piece.used {b : V → ℝ} {p : Route s t} (hp : Piece b p) :
    ∃ i j, 0 < incidence p i j := by
  cases p with
  | nil =>
    rcases hp with ⟨_, hn, hp⟩ | ⟨_, hh, _⟩
    · exact (lt_asymm hn hp).elim
    · simp at hh
  | cons p e => exact ⟨_, _, last_pos p e⟩

variable [Fintype V]

omit [DecidableEq V] in
private theorem outgoing (hx : 0 ≤ x) (h : balance x s < 0 ∨
    (balance x s ≤ 0 ∧ ∃ i, 0 < x i s)) : ∃ j, 0 < x s j := by
  have hn : 0 ≤ ∑ j, x j s := sum_nonneg fun j _ => hx j s
  by_contra! hno
  have hle : ∑ j, x s j ≤ 0 := sum_nonpos fun j _ => hno j
  unfold balance at h
  rcases h with h | ⟨h, i, hi⟩
  · linarith
  have hlt : 0 < ∑ j, x j s := sum_pos' (fun j _ => hx j s) ⟨i, mem_univ _, hi⟩
  linarith

omit [DecidableEq V] in
private theorem start (hx : 0 ≤ x) (hne : x ≠ 0) :
    ∃ s, (∃ j, 0 < x s j) ∧ (balance x s < 0 ∨ ∀ j, balance x j = 0) := by
  by_cases h : ∃ i, balance x i < 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, outgoing hx (.inl hi), .inl hi⟩
  push Not at h
  have hb := (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp (sum_balance x)
  have he : ∃ i j, 0 < x i j := by
    by_contra! hn
    exact hne (le_antisymm (fun i j => hn i j) hx)
  obtain ⟨i, j, hpos⟩ := he
  exact ⟨i, ⟨j, hpos⟩, .inr fun j => hb j (mem_univ _)⟩

private theorem longest (x : Flow V) (s : V) :
    ∃ t, ∃ p : Route s t, p.vertices.Nodup ∧ Supported x p ∧
      ∀ k, 0 < x t k → k ∈ p.vertices := by
  let L := {n : ℕ | ∃ t, ∃ p : Route s t, p.vertices.Nodup ∧ Supported x p ∧ p.length = n}
  have hf : L.Finite := by
    apply (Finset.range (Fintype.card V)).finite_toSet.subset
    rintro n ⟨t, p, hn, _, rfl⟩
    have := hn.length_le_card
    simpa [Nat.lt_iff_add_one_le] using this
  obtain ⟨n, ⟨t, p, hn, hs, rfl⟩, hm⟩ := Set.exists_max_image L id hf
    ⟨0, s, .nil, by simp, by simp [Supported], rfl⟩
  refine ⟨t, p, hn, hs, ?_⟩
  intro k hk
  by_contra hno
  have h := hm (p.length + 1) ⟨k, p.cons (), by rw [Path.vertices_cons, List.nodup_concat]; exact ⟨hno, hn⟩,
    hs.extend p hk, rfl⟩
  exact Nat.not_succ_le_self _ h

/-- On a finite network any nonzero, nonnegative real flow contains a positive simple cycle or a positive simple path from a net supplier to a net demander. -/
theorem supported_piece (hx : 0 ≤ x) (hne : x ≠ 0) :
    ∃ s t, ∃ p : Route s t, Piece (balance x) p ∧ Supported x p := by
  obtain ⟨s, hs, hstart⟩ := start hx hne
  obtain ⟨t, p, hn, hp, hm⟩ := longest x s
  by_cases ht : 0 < balance x t
  · have hb : balance x s < 0 := hstart.resolve_right (fun h => ht.ne' (h t))
    exact ⟨s, t, p, .inl ⟨hn, hb, ht⟩, hp⟩
  have hex : ∃ k, 0 < x t k := by
    cases p with
    | nil => exact hs
    | cons p e => exact outgoing hx (.inr ⟨not_lt.mp ht, _, hp _ _ (last_pos p e)⟩)
  obtain ⟨k, hk⟩ := hex
  obtain ⟨l, r, rfl⟩ := p.exists_eq_comp_of_mem_vertices (hm k hk)
  have hr : r.vertices.Nodup := by
    rw [Path.vertices_comp] at hn
    exact (List.nodup_append.mp hn).2.1
  refine ⟨k, k, r.cons (), .inr ⟨rfl, by simp, by simpa using hr⟩, ?_⟩
  apply Supported.extend r _ hk
  intro i j hij
  apply hp i j
  rw [inc_comp]
  exact add_pos_of_nonneg_of_pos (inc_nn l i j) hij

end Vohra.Network.Flow
