module

public import Vohra.Regret.Basic

@[expose] public section

/-! Chapters 3–4. A reporting tolerance adds the same amount to each
arc's cost. The smallest attainable tolerance is the negative of
the smallest mean cycle cost. An arc runs from the report to
the true type, so the list of actual deviations runs in reverse. -/

namespace Vohra.Regret
open IC Checker Network Quiver
attribute [local instance] Network.complete
noncomputable section

variable {n : ℕ} {U : Input n} {e : ℝ} {i j : Fin n}

private def shifted (U : Input n) (e : ℝ) (i j : Fin n) : ℝ :=
  arc (realTable U) i j + e

private theorem shifted_potential (p : Fin n → ℝ) :
    Bound U e p ↔ Potential (shifted U e) p := by
  constructor
  · intro h s t _
    unfold shifted arc
    linarith only [show (realTable U t s - p s) - (realTable U t t - p t) ≤ e from h t s]
  intro h t s
  have he := h (show s ⟶ t from ())
  unfold shifted arc at he
  unfold gain
  linarith only [he]

private theorem shifted_cost (U : Input n) (e : ℝ) (r : Route i j) :
    Network.cost (shifted U e) r =
      Network.cost (arc (realTable U)) r + (r.length : ℝ) * e := by
  induction r with
  | nil => simp
  | cons r a ih =>
    rw [cost_cons,cost_cons,ih,Path.length_cons,Nat.cast_succ,shifted]
    ring

/-- For any finite rational table and real e, some real charges bound every reporting gain
by e exactly when each closed walk of k moves costs at least −ke. -/
theorem bound_iff_cycles (U : Input n) (e : ℝ) :
    (∃ p, Bound U e p) ↔ ∀ (i : Fin n) (c : Route i i),
      -(c.length : ℝ) * e ≤ Network.cost (arc (realTable U)) c := by
  simp_rw [shifted_potential]
  rw [feasible_iff (connected_complete (Fin n))]
  unfold NoNegative
  simp only [shifted_cost,neg_mul,neg_le_iff_add_nonneg]

-- Appending an edge to a simple path either preserves simplicity
-- or closes a simple cycle that can be discarded at no extra cost.
private theorem simplify {w : Fin n → Fin n → ℝ}
    (h : ∀ (s : Fin n) (c : Route s s), 0 < c.length → c.vertices.dropLast.Nodup →
      0 ≤ Network.cost w c) (r : Route i j) :
    ∃ q : Route i j, q.vertices.Nodup ∧ Network.cost w q ≤ Network.cost w r := by
  induction r with
  | nil => exact ⟨.nil,by simp,le_rfl⟩
  | @cons a b r f ih =>
    obtain ⟨q,hn,hq⟩ := ih
    by_cases mem : b ∈ q.vertices
    · obtain ⟨l,t,rfl⟩ := q.exists_eq_comp_of_mem_vertices mem
      have hl := hn.sublist (vertices_prefix l t).sublist
      rw [Path.vertices_comp,List.nodup_append] at hn
      have hc := h b (t.cons f) (by simp) (by simpa using hn.2.1)
      refine ⟨l,hl,?_⟩
      rw [cost_comp] at hq
      rw [cost_cons] at hc ⊢
      linarith
    refine ⟨q.cons f,by rw [Path.vertices_cons,List.nodup_concat]; exact ⟨mem,hn⟩,?_⟩
    rw [cost_cons,cost_cons]
    exact add_le_add_left hq _

private theorem simple_length {c : Route i i} (h : c.vertices.dropLast.Nodup) :
    c.length ≤ n := by
  simpa only [List.length_dropLast,Path.vertices_length,Nat.add_sub_cancel,Fintype.card_fin]
    using h.length_le_card

/-- For a rational table of n types, real charges can bound all reporting gains by e exactly
when each simple cycle of k moves with 1 ≤ k ≤ n costs at least −ke, including loops. -/
theorem bound_iff_simple_cycles (U : Input n) (e : ℝ) :
    (∃ p, Bound U e p) ↔ ∀ (i : Fin n) (c : Route i i),
      0 < c.length → c.length ≤ n → c.vertices.dropLast.Nodup →
      -(c.length : ℝ) * e ≤ Network.cost (arc (realTable U)) c := by
  constructor
  · exact fun h i c _ _ _ => (bound_iff_cycles U e).mp h i c
  intro h
  have hn (s : Fin n) (c : Route s s) (hp : 0 < c.length) (hd : c.vertices.dropLast.Nodup) :
      0 ≤ Network.cost (shifted U e) c := by
    rw [shifted_cost]
    linarith only [h s c hp (simple_length hd) hd]
  simp_rw [shifted_potential]
  apply (feasible_iff (connected_complete (Fin n))).mpr
  intro s c
  obtain ⟨q,hq,hc⟩ := simplify hn c
  apply le_trans _ hc
  cases q with
  | nil => simp
  | cons q f =>
    rw [Path.vertices_cons,List.nodup_concat] at hq
    exact (hq.1 q.start_mem_vertices).elim

/-- The mean gain on a nonempty cycle equals minus its cost per move. -/
def meanGain (U : Input n) (c : Route i i) : ℝ :=
  -Network.cost (arc (realTable U)) c / (c.length : ℝ)

/-- The set includes loops so that honest reporting contributes the zero gain. -/
def cycleMeans (U : Input n) : Set ℝ :=
  {v | ∃ (i : Fin n) (c : Route i i), 0 < c.length ∧ c.vertices.dropLast.Nodup ∧ meanGain U c = v}

-- At a fixed length, group the walks by their penultimate type.
private theorem finite_costs (w : Fin n → Fin n → ℝ) (i j : Fin n) (k : ℕ) :
    {d | ∃ r : Route i j, r.length = k ∧ Network.cost w r = d}.Finite := by
  induction k generalizing j with
  | zero =>
    apply (Set.finite_singleton (0 : ℝ)).subset
    rintro _ ⟨r,hr,rfl⟩
    cases r with
    | nil => simp
    | cons => simp at hr
  | succ k ih =>
    have hf := Set.finite_iUnion fun s : Fin n => (ih s).image (fun d => d + w s j)
    apply hf.subset
    rintro _ ⟨r,hr,rfl⟩
    cases r with
    | nil => simp at hr
    | @cons s _ r f =>
      exact Set.mem_iUnion.mpr ⟨s,_,⟨r,by simpa using hr,rfl⟩,(cost_cons w r f).symm⟩

/-- Any finite rational table has only finitely many distinct mean gains over nonempty
simple cycles of reports. -/
theorem cycleMeans_finite (U : Input n) : (cycleMeans U).Finite := by
  have hf := Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun k : Fin (n+1) =>
    (finite_costs (arc (realTable U)) i i k.val).image (fun d => -d / (k.val : ℝ))
  apply hf.subset
  rintro _ ⟨i,c,_,hc,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
    ⟨⟨c.length,Nat.lt_succ_of_le (simple_length hc)⟩,_,⟨c,rfl,rfl⟩,rfl⟩⟩

private theorem mean_le {c : Route i i} (hp : 0 < c.length) :
    meanGain U c ≤ e ↔ -(c.length : ℝ) * e ≤ Network.cost (arc (realTable U)) c := by
  rw [meanGain,div_le_iff₀ (Nat.cast_pos.mpr hp)]
  constructor <;> intro h <;> linarith

/-- For any finite rational value table, a real upper bound on all reporting gains is
attainable exactly when it is at least the mean gain of every nonempty simple cycle. -/
theorem bound_iff_means (U : Input n) (e : ℝ) :
    (∃ p, Bound U e p) ↔ ∀ v ∈ cycleMeans U, v ≤ e := by
  rw [bound_iff_simple_cycles]
  constructor
  · rintro h _ ⟨i,c,hp,hd,rfl⟩
    exact (mean_le hp).mpr (h i c hp (simple_length hd) hd)
  intro h i c hp _ hd
  exact (mean_le hp).mp (h _ ⟨i,c,hp,hd,rfl⟩)

/-- For any finite rational table, a real tolerance is the smallest attainable upper bound
on all reporting gains exactly when it is the largest mean gain of a nonempty simple cycle.
-/
theorem least_iff_maximum (U : Input n) (e : ℝ) :
    IsLeast {r | ∃ p, Bound U r p} e ↔ IsGreatest (cycleMeans U) e := by
  constructor
  · rintro ⟨feasible,least⟩
    have ub := (bound_iff_means U e).mp feasible
    have ne : (cycleMeans U).Nonempty := by
      by_contra h
      have small := least (a := e-1) ((bound_iff_means U _).mpr
        (fun v hv => (h ⟨v,hv⟩).elim))
      linarith
    obtain ⟨v,hv,maximal⟩ :=
      Set.exists_max_image (cycleMeans U) id (cycleMeans_finite U) ne
    have eq := le_antisymm (least ((bound_iff_means U v).mpr maximal)) (ub v hv)
    exact ⟨eq.symm ▸ hv,fun v hv => ub v hv⟩
  rintro ⟨attain,upper⟩
  exact ⟨(bound_iff_means U e).mpr (fun _ hv => upper hv),
    fun _ hf => (bound_iff_means U _).mp hf _ attain⟩

private theorem reports_length (r : Route i j) : (Floyd.reports r).length = r.length := by
  induction r with
  | nil => rfl
  | cons r a ih => simp [Floyd.reports,ih]

/-- On every nonempty cycle of a finite rational table, the average gain from the listed
deviations is the negative of the average arc cost for every real charge vector. -/
theorem mean_gain_eq (U : Input n) (c : Route i i) (p : Fin n → ℝ) :
    ((Floyd.reports c).map (fun m => gain (realTable U) p m.1 m.2)).sum /
      ((Floyd.reports c).length : ℝ) = meanGain U c := by
  rw [reports_gain,cycle_gain,reports_length,meanGain]

private theorem reports_total {c : Route i i}
    (h : Network.cost (arc (realTable U)) c = -(c.length : ℝ) * e) (p : Fin n → ℝ) :
    ((Floyd.reports c).map (fun m => gain (realTable U) p m.1 m.2)).sum =
      ((Floyd.reports c).map (fun _ => e)).sum := by
  rw [reports_gain,cycle_gain,h,List.map_const',List.sum_replicate,nsmul_eq_mul,reports_length]
  ring

/-- If a nonempty cycle of k moves in a finite rational table costs −ke, then for any real
charges at least one move on the cycle gains e or more. -/
theorem cycle_forces {c : Route i i} (hp : 0 < c.length)
    (h : Network.cost (arc (realTable U)) c = -(c.length : ℝ) * e) (p : Fin n → ℝ) :
    ∃ m ∈ Floyd.reports c, e ≤ gain (realTable U) p m.1 m.2 := by
  have ne : Floyd.reports c ≠ [] :=
    List.length_pos_iff_ne_nil.mp ((reports_length c).symm ▸ hp)
  by_contra! all
  exact (List.sum_lt_sum_of_ne_nil ne (fun m => gain (realTable U) p m.1 m.2)
    (fun _ => e) all).ne (reports_total h p)

/-- If a cycle of k moves in a finite rational table costs −ke, every move gains exactly e
under every vector of real charges that bounds all reporting gains by e. -/
theorem cycle_binds {c : Route i i}
    (h : Network.cost (arc (realTable U)) c = -(c.length : ℝ) * e)
    (p : Fin n → ℝ) (hp : Bound U e p) :
    ∀ m ∈ Floyd.reports c, gain (realTable U) p m.1 m.2 = e := by
  intro m hm
  by_contra ne
  exact (List.sum_lt_sum (fun a : Floyd.Move n => gain (realTable U) p a.1 a.2)
    (fun _ => e) (fun a _ => hp a.1 a.2) ⟨m,hm,lt_of_le_of_ne (hp _ _) ne⟩).ne
    (reports_total h p)

/-- If e is the smallest attainable bound on reporting gains for a rational table of n
types, one simple cycle of k moves with 1 ≤ k ≤ n costs −ke and each of its moves gains e at
every minimizing vector of charges. -/
theorem minimizing_cycle (feasible : ∃ p, Bound U e p)
    (least : ∀ r : ℝ, (∃ q, Bound U r q) → e ≤ r) :
    ∃ (s : Fin n) (c : Route s s), 0 < c.length ∧ c.length ≤ n ∧
      c.vertices.dropLast.Nodup ∧ Network.cost (arc (realTable U)) c = -(c.length : ℝ) * e ∧
      ∀ p, Bound U e p → ∀ m ∈ Floyd.reports c, gain (realTable U) p m.1 m.2 = e := by
  have hm := (least_iff_maximum U e).mp ⟨feasible,fun r h => least r h⟩
  obtain ⟨s,c,hp,hd,he⟩ := hm.1
  rw [meanGain,div_eq_iff (Nat.cast_pos.mpr hp).ne'] at he
  have eq : Network.cost (arc (realTable U)) c = -(c.length : ℝ) * e := by linarith
  exact ⟨s,c,hp,simple_length hd,hd,eq,cycle_binds eq⟩

private theorem cost_of_mean (U : Input n) {c : Route i i} (hp : 0 < c.length) :
    Network.cost (arc (realTable U)) c = -(c.length : ℝ) * meanGain U c := by
  rw [meanGain,neg_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr hp).ne',neg_neg]

/-- Every unattainable real tolerance for a finite rational table is refuted by one simple
cycle of at most n moves that forces a gain strictly above the tolerance at any real
charges. -/
theorem impossible_iff_cycle (U : Input n) (e : ℝ) :
    (¬ ∃ p, Bound U e p) ↔ ∃ (s : Fin n) (c : Route s s), 0 < c.length ∧ c.length ≤ n ∧
      c.vertices.dropLast.Nodup ∧ Network.cost (arc (realTable U)) c < -(c.length : ℝ) * e ∧
      ∀ p : Fin n → ℝ, ∃ m ∈ Floyd.reports c, e < gain (realTable U) p m.1 m.2 := by
  constructor
  · intro hn
    rw [bound_iff_simple_cycles] at hn
    push Not at hn
    obtain ⟨s,c,hp,hl,hd,hc⟩ := hn
    refine ⟨s,c,hp,hl,hd,hc,fun p => ?_⟩
    obtain ⟨m,hm,h⟩ := cycle_forces hp (cost_of_mean U hp) p
    have lt : e < meanGain U c := lt_of_not_ge fun h => hc.not_ge ((mean_le hp).mp h)
    exact ⟨m,hm,lt.trans_le h⟩
  rintro ⟨_,_,_,_,_,_,h⟩ ⟨p,hp⟩
  obtain ⟨m,_,hm⟩ := h p
  exact hm.not_ge (hp m.1 m.2)

private theorem negative_length {c : Route i i} (hn : Network.cost (arc (realTable U)) c < 0) :
    2 ≤ c.length := by
  cases c with
  | nil => simp at hn
  | cons r f =>
    cases r with
    | nil => simp [arc] at hn
    | cons => simp [Path.length_cons]

private theorem distinct_move {m : Floyd.Move n} {p : Fin n → ℝ}
    (h : 0 < gain (realTable U) p m.1 m.2) : m.1 ≠ m.2 := by
  intro e
  simp [gain,e] at h

/-- If the least attainable upper bound e on reporting gains for a rational table of n types
is positive, one negative simple cycle of two to n genuine lies forces a gain of at least e
at any real charges and every move gains exactly e at every minimizing vector. -/
theorem positive_minimizing_cycle (feasible : ∃ p, Bound U e p)
    (least : ∀ r : ℝ, (∃ q, Bound U r q) → e ≤ r) (pos : 0 < e) :
    ∃ (s : Fin n) (c : Route s s), 2 ≤ c.length ∧ c.length ≤ n ∧
      c.vertices.dropLast.Nodup ∧ Network.cost (arc (realTable U)) c < 0 ∧ meanGain U c = e ∧
      (∀ p : Fin n → ℝ, ∃ m ∈ Floyd.reports c, m.1 ≠ m.2 ∧ e ≤ gain (realTable U) p m.1 m.2) ∧
      ∀ p, Bound U e p → ∀ m ∈ Floyd.reports c,
        m.1 ≠ m.2 ∧ gain (realTable U) p m.1 m.2 = e := by
  obtain ⟨s,c,hp,hl,hd,hc,bind⟩ := minimizing_cycle feasible least
  have neg := hc.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hp)) pos)
  refine ⟨s,c,negative_length neg,hl,hd,neg,?_,?_,?_⟩
  · rw [meanGain,div_eq_iff (Nat.cast_pos.mpr hp).ne',hc]
    ring
  · intro p
    obtain ⟨m,hm,he⟩ := cycle_forces hp hc p
    exact ⟨m,hm,distinct_move (pos.trans_le he),he⟩
  intro p h m hm
  have he := bind p h m hm
  exact ⟨distinct_move (pos.trans_eq he.symm),he⟩

/-- On any nonempty finite rational table, the minimum over real charges of the largest
reporting gain exists, is nonnegative and equals the largest mean gain on a simple cycle. -/
theorem exists_minimum [NeZero n] (U : Input n) :
    ∃ e : ℝ, 0 ≤ e ∧ IsLeast {r | ∃ p, Bound U r p} e ∧ IsGreatest (cycleMeans U) e := by
  let c : Route (0 : Fin n) 0 := .cons .nil ()
  have hz : (0 : ℝ) ∈ cycleMeans U :=
    ⟨0,c,by simp [c],by simp [c],by simp [meanGain,c,arc]⟩
  obtain ⟨e,he,hmax⟩ :=
    Set.exists_max_image (cycleMeans U) id (cycleMeans_finite U) ⟨0,hz⟩
  have h : IsGreatest (cycleMeans U) e := ⟨he,fun v hv => hmax v hv⟩
  exact ⟨e,h.2 hz,(least_iff_maximum U e).mpr h,h⟩

end
end Vohra.Regret
