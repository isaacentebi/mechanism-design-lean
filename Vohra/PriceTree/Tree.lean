module

public import Vohra.Network.Flow
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! Page 111. Choose one predecessor for each destination other than the source.
Breaking ties in cost by the number of arcs prevents zero-cost cycles in the selection. -/

namespace Vohra.PriceTree
open Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {T : Type} {s t : T} {w : T → T → ℝ} {E : T → T → Prop} {L : T → ℕ}

def Tight (w : T → T → ℝ) (s i j : T) : Prop :=
  dist w s j = dist w s i + w i j

def Uses (E : T → T → Prop) {a : T} : ∀ {b : T}, Route a b → Prop
  | _, .nil => True
  | j, .cons p _ => Uses E p ∧ E p.end j

structure Tree (w : T → T → ℝ) (s : T) (E : T → T → Prop) (L : T → ℕ) : Prop where
  root : ∀ i, ¬ E i s
  parent : ∀ j, j ≠ s → ∃! i, E i j
  tight : ∀ i j, E i j → Tight w s i j
  zero : L s = 0
  step : ∀ i j, E i j → L j = L i + 1

private theorem lower (h : NoNegative w) (p : Route s t) : dist w s t ≤ cost w p :=
  dist_le (h.bdd (show Route t s from .cons .nil ())) p

/-- In a complete network with real costs and no negative cycle, a walk from the source
attains the distance to its destination exactly when each change in distance equals the arc cost. -/
theorem shortest_iff_tight (h : NoNegative w) (p : Route s t) :
    cost w p = dist w s t ↔ Uses (Tight w s) p := by
  induction p with
  | nil => simp [Uses, dist_self h]
  | @cons i j p e ih =>
    have hl := lower h p
    have he := h.dist_potential (connected_complete T) s e
    rw [cost_cons, Uses, ← ih]
    change _ ↔ _ ∧ dist w s j = dist w s i + w i j
    constructor
    · intro hp
      constructor <;> linarith
    · rintro ⟨hp, ht⟩
      rw [hp, ht]

private theorem fewest [Fintype T] (h : NoNegative w) (s t : T) :
    ∃ p : Route s t, cost w p = dist w s t ∧
      ∀ q : Route s t, cost w q = dist w s t → p.length ≤ q.length := by
  classical
  obtain ⟨p, _, best⟩ := (shortest_iff (w := w) (connected_complete T s t)).mpr
    fun i _ _ => h i
  have ep := le_antisymm (le_dist (connected_complete T s t) best) (lower h p)
  have ne : ∃ n : ℕ, ∃ q : Route s t, cost w q = dist w s t ∧ q.length = n :=
    ⟨_, p, ep, rfl⟩
  obtain ⟨q, hq, hlen⟩ := Nat.find_spec ne
  exact ⟨q, hq, fun r hr => hlen.le.trans (Nat.find_min' ne ⟨r, hr, rfl⟩)⟩

/-- In a finite complete network with real costs and no negative cycle, any source admits
a tree of tight arcs with one parent per other vertex and levels equal to the fewest arcs
on a cheapest walk from the source to each vertex. -/
theorem exists_tree [Fintype T] (h : NoNegative w) (s : T) :
    ∃ E L, Tree w s E L ∧ ∀ t (p : Route s t), cost w p = dist w s t → L t ≤ p.length := by
  classical
  choose path best minimal using fewest h s
  let level (t : T) := (path t).length
  have step (t : T) : ∃ i, t ≠ s → Tight w s i t ∧ level t = level i + 1 := by
    by_cases ht : t = s
    · exact ⟨s, fun k => False.elim (k ht)⟩
    have pos : (path t).length ≠ 0 := fun k => ht ((path t).eq_of_length_zero k).symm
    obtain ⟨i, q, e, hq⟩ := (path t).length_ne_zero_iff_eq_cons.mp pos
    have hp := best t
    rw [hq] at hp
    have hu := (shortest_iff_tight h (q.cons e)).mp hp
    have hi := (shortest_iff_tight h q).mpr hu.1
    have htight : Tight w s i t := hu.2
    have alt : cost w ((path i).cons e) = dist w s t := by
      rw [cost_cons, best i]
      exact htight.symm
    refine ⟨i, fun _ => ⟨htight, le_antisymm (minimal t _ alt) ?_⟩⟩
    change (path i).length + 1 ≤ (path t).length
    rw [hq, Path.length_cons]
    exact Nat.add_le_add_right (minimal i q hi) 1
  choose pred hp using step
  refine ⟨fun i j => j ≠ s ∧ i = pred j, level, ⟨?_, ?_, ?_, ?_, ?_⟩, minimal⟩
  · exact fun _ h' => h'.1 rfl
  · exact fun j hj => ⟨pred j, ⟨hj, rfl⟩, fun _ hi => hi.2⟩
  · rintro _ j ⟨hj, rfl⟩
    exact (hp j hj).1
  · exact Nat.eq_zero_of_le_zero (minimal s .nil (by simp [dist_self h]))
  · rintro _ j ⟨hj, rfl⟩
    exact (hp j hj).2

private theorem shape (tree : Tree w s E L) (p : Route s t) (hp : Uses E p) :
    p.vertices.Nodup ∧ (∀ i ∈ p.vertices, L i ≤ L t) ∧ p.length = L t ∧
      Uses (Tight w s) p := by
  induction p with
  | nil => simp [tree.zero, Uses]
  | @cons i j p e ih =>
    obtain ⟨hn, hb, hl, huse⟩ := ih hp.1
    have eL := tree.step i j hp.2
    refine ⟨?_, ?_, ?_, huse, tree.tight i j hp.2⟩
    · rw [Path.vertices_cons, List.nodup_concat]
      refine ⟨fun hj => ?_, hn⟩
      have := hb j hj
      omega
    · intro v hv
      rcases (Path.mem_vertices_cons _ _).mp hv with h | rfl
      · have := hb v h
        omega
      · exact le_rfl
    · rw [Path.length_cons, hl, eL]

private theorem unique_path (tree : Tree w s E L) (p q : Route s t)
    (hp : Uses E p) (hq : Uses E q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q _ => exact False.elim (tree.root _ hq.2)
  | @cons i j p e ih =>
    cases q with
    | nil => exact False.elim (tree.root _ hp.2)
    | @cons k _ q e' =>
      have arc : E i j := hp.2
      have nt : j ≠ s := fun he => tree.root i (he ▸ arc)
      have eq : i = k := (tree.parent _ nt).unique arc hq.2
      subst k
      have ee : e = e' := @Subsingleton.elim Unit _ e e'
      rw [ih q hp.1 hq.1, ee]

/-- In a complete real network without negative cycles, if the source has level zero and no
parent and each other vertex has one parent along a tight arc from the preceding level,
each vertex has a unique selected walk from the source that is simple, minimizes cost
and uses as many arcs as its level. -/
theorem Tree.spans (tree : Tree w s E L) (h : NoNegative w) (t : T) :
    ∃ p : Route s t, Uses E p ∧ (∀ q : Route s t, Uses E q → q = p) ∧ p.vertices.Nodup ∧
      p.length = L t ∧ cost w p = dist w s t ∧ ∀ q : Route s t, cost w p ≤ cost w q := by
  have span (u : T) : ∃ p : Route s u, Uses E p := by
    induction u using WellFounded.induction (measure L).wf with
    | h u ih =>
      by_cases hu : u = s
      · subst u
        exact ⟨.nil, trivial⟩
      obtain ⟨i, hi, _⟩ := tree.parent u hu
      have lt : L i < L u := by rw [tree.step _ _ hi]; exact Nat.lt_succ_self _
      obtain ⟨p, hp⟩ := ih i lt
      exact ⟨p.cons (), hp, hi⟩
  obtain ⟨p, hp⟩ := span t
  obtain ⟨hn, _, hl, ht⟩ := shape tree p hp
  have hc := (shortest_iff_tight h p).mpr ht
  exact ⟨p, hp, fun q hq => unique_path tree q p hq hp, hn, hl, hc,
    fun q => hc.le.trans (lower h q)⟩

/-- The union of the arcs of all simple shortest paths from the source. -/
def OnShortest (w : T → T → ℝ) (s i j : T) : Prop :=
  ∃ (t : T) (p : Route s i) (q : Route j t),
    ((p.cons (show i ⟶ j from ())).comp q).vertices.Nodup ∧
    cost w ((p.cons (show i ⟶ j from ())).comp q) = dist w s t

/-- In a complete network with real costs and no negative cycle, the change in source
distance along each arc of a simple shortest path from the source equals its cost. -/
theorem OnShortest.tight (h : NoNegative w) {i j : T} (ha : OnShortest w s i j) :
    Tight w s i j := by
  obtain ⟨t, p, q, _, hc⟩ := ha
  rw [cost_comp, cost_cons] at hc
  have hd := h.dist_potential (connected_complete T) s
  unfold Tight
  linarith [lower h p, hd.bound q, hd (show i ⟶ j from ())]

/-- In a complete real network without negative cycles, if the source has level zero and no
parent and every other vertex has one parent along a tight arc from the preceding level,
each selected arc belongs to a simple shortest path from the source. -/
theorem Tree.subset (tree : Tree w s E L) (h : NoNegative w) {i j : T} (he : E i j) :
    OnShortest w s i j := by
  obtain ⟨p, hp, _⟩ := tree.spans h i
  have hu : Uses E (p.cons (show i ⟶ j from ())) := ⟨hp, he⟩
  obtain ⟨hn, _, _, ht⟩ := shape tree _ hu
  exact ⟨j, p, .nil, hn, (shortest_iff_tight h _).mpr ht⟩

end
end Vohra.PriceTree
