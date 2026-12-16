module

public import Vohra.IC.Reporting
public import Mathlib.Algebra.Group.End

@[expose] public section

/-! Page 42, Theorem 4.2.2 and footnote 5. A permutation sends a true
type to its report. Network arcs point the other way. -/

namespace Vohra.ReportLaws
open IC Network Quiver Finset
attribute [local instance] Network.complete
noncomputable section
variable {T : Type} {a b : T}

/-- Total increase in value before charges for a permutation of a finite set. -/
def permGain (U : Table T ℝ) (S : Finset T) (σ : Equiv.Perm S) :=
  ∑ t : S, (U t (σ t) - U t t)

/-- If permuting the reports of a finite set of types strictly increases their total real
value before charges, the set contains at least one type. -/
theorem nonempty_of_profitable {U : Table T ℝ} {S : Finset T} {σ : Equiv.Perm S}
    (h : 0 < permGain U S σ) : S.Nonempty := by
  obtain ⟨t,_,_⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨t,t.property⟩

-- On a simple path every vertex except the first reports its predecessor.
-- The first reports the last, closing the cycle. Extending the path swaps
-- the reports assigned to the first vertex and to the fresh endpoint.
private theorem close_path [DecidableEq T] (w : T → T → ℝ)
    (r : Route a b) (hn : r.vertices.Nodup) :
    ∃ σ : Equiv.Perm T, σ a = b ∧ (∀ x, x ∉ r.vertices → σ x = x) ∧
      ∑ t ∈ r.vertices.toFinset.erase a, w (σ t) t = cost w r := by
  induction r with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, by simp⟩
  | @cons i j r e ih =>
    rw [Path.vertices_cons, List.nodup_concat] at hn
    obtain ⟨σ,ha,hout,hs⟩ := ih hn.2
    have hja : j ≠ a := fun h => hn.1 (h ▸ r.start_mem_vertices)
    have hj : j ∉ r.vertices.toFinset := by simpa using hn.1
    let τ := (Equiv.swap a j).trans σ
    have keep {x : T} (h : x ≠ a) (k : x ≠ j) : τ x = σ x := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne h k]
    refine ⟨τ, by simp [τ, hout j hn.1], ?_, ?_⟩
    · intro x hx
      rw [Path.mem_vertices_cons, not_or] at hx
      exact (keep (fun h => hx.1 (by rw [h]; exact r.start_mem_vertices)) hx.2).trans (hout x hx.1)
    have hv : (r.cons e).vertices.toFinset = insert j r.vertices.toFinset := by
      ext x
      simp
    rw [hv, erase_insert_of_ne hja, sum_insert (notMem_mono (erase_subset _ _) hj),
      cost_cons, ← hs, add_comm]
    have ht : τ j = i := by simp [τ, ha]
    rw [ht]
    congr 1
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxa,hx⟩ := mem_erase.mp hx
    rw [keep hxa (ne_of_mem_of_not_mem hx hj)]

-- Removing each repeated segment as soon as it closes reduces the test
-- for all finite walks to closures of paths with distinct vertices.
private theorem simplify (w : T → T → ℝ)
    (h : ∀ {i j : T} (q : Route i j), q.vertices.Nodup → 0 ≤ cost w q + w j i)
    (r : Route a b) : ∃ q : Route a b, q.vertices.Nodup ∧ cost w q ≤ cost w r := by
  induction r with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | @cons i j r e ih =>
    obtain ⟨q,hn,hq⟩ := ih
    by_cases hj : j ∈ q.vertices
    · obtain ⟨l,u,rfl⟩ := q.exists_eq_comp_of_mem_vertices hj
      have hl := hn.sublist (vertices_prefix l u).sublist
      rw [Path.vertices_comp, List.nodup_append] at hn
      refine ⟨l,hl,?_⟩
      rw [cost_comp] at hq
      rw [cost_cons]
      linarith [h u hn.2.1]
    · refine ⟨q.cons e, by rw [Path.vertices_cons, List.nodup_concat]; exact ⟨hj,hn⟩, ?_⟩
      rw [cost_cons, cost_cons]
      exact add_le_add_left hq _

private theorem restrict_perm (S : Finset T) (σ : Equiv.Perm T)
    (hout : ∀ x, x ∉ S → σ x = x) :
    ∃ τ : Equiv.Perm S, ∀ t : S, (τ t : T) = σ t := by
  have hm (x : T) : σ x ∈ S ↔ x ∈ S := by
    by_cases hx : x ∈ S
    · refine iff_of_true ?_ hx
      by_contra hn
      exact hn (by rw [σ.injective (hout (σ x) hn)]; exact hx)
    · rw [hout x hx]
  exact ⟨σ.subtypePerm hm, fun _ => rfl⟩

private theorem honest_sum {U : Table T ℝ} {p : T → ℝ} (hp : Honest U p)
    {I : Type} [Fintype I] (v : I → T) (σ : Equiv.Perm I) :
    ∑ i, (U (v i) (v (σ i)) - U (v i) (v i)) ≤ 0 := by
  calc
    _ ≤ ∑ i, (p (v (σ i)) - p (v i)) := sum_le_sum fun i _ => by
      linarith [hp (v i) (v (σ i))]
    _ = 0 := by rw [sum_sub_distrib, Equiv.sum_comp σ (fun i => p (v i)), sub_self]

/-- For any set of private types with real values and other reports fixed, real charges can make
honesty maximize value minus charge exactly when permuting the reports of any finite subset while
leaving all others truthful never raises total gross value (4.2.2, footnote 5). -/
theorem finite_permutation_iff (U : Table T ℝ) :
    Implementable U ↔ ∀ (S : Finset T) (σ : Equiv.Perm S), permGain U S σ ≤ 0 := by
  classical
  constructor
  · rintro ⟨p,hp⟩ S σ
    exact honest_sum hp Subtype.val σ
  intro h
  have hc {i j : T} (r : Route i j) (hn : r.vertices.Nodup) :
      0 ≤ cost (arc U) r + arc U j i := by
    obtain ⟨σ,hi,hout,hs⟩ := close_path (arc U) r hn
    let S := r.vertices.toFinset
    obtain ⟨τ,he⟩ := restrict_perm S σ (fun x hx => hout x (by simpa [S] using hx))
    have hg : permGain U S τ = -∑ t ∈ S, arc U (σ t) t := by
      rw [permGain, ← sum_coe_sort S, ← sum_neg_distrib]
      simp only [he, arc, neg_sub]
    have hsum : 0 ≤ ∑ t ∈ S, arc U (σ t) t := neg_nonpos.mp (hg ▸ h S τ)
    rw [← sum_erase_add S _ (List.mem_toFinset.mpr r.start_mem_vertices), hi, hs] at hsum
    exact hsum
  apply (rochet U).mpr
  intro i r
  obtain ⟨q,hn,hq⟩ := simplify (arc U) hc r
  exact le_trans (by simpa [arc] using hc q hn) hq

/-- For finitely many equally weighted private types with real values, a random reporting plan
with nonnegative probabilities summing to one in each row and column can raise total expected
gross value exactly when a deterministic permutation of reports can. -/
theorem profitable_balanced_iff [Fintype T] (U : Table T ℝ) :
    (∃ x, Balanced x ∧ 0 < grossGain U x) ↔
      ∃ σ : Equiv.Perm T, 0 < ∑ t, (U t (σ t) - U t t) := by
  classical
  rw [← not_iff_not, ← balanced_iff, not_exists]
  simp only [not_lt]
  constructor
  · rintro ⟨p,hp⟩ σ
    exact honest_sum hp id σ
  intro h
  apply (finite_permutation_iff U).mpr
  intro S σ
  let τ : Equiv.Perm T := Equiv.Perm.ofSubtype σ
  let f := fun t => U t (τ t) - U t t
  have hz : ∑ t ∈ Sᶜ, f t = 0 := by
    apply sum_eq_zero
    intro t ht
    simp [f, τ, Equiv.Perm.ofSubtype_apply_of_not_mem σ (mem_compl.mp ht)]
  have he : permGain U S σ = ∑ t ∈ S, f t := by
    rw [← sum_coe_sort]
    simp [permGain, f, τ]
  have hh : ∑ t, f t ≤ 0 := h τ
  rw [← sum_add_sum_compl S, hz, add_zero, ← he] at hh
  exact hh

/-- For a finite table of real private values, if a nonnegative reporting matrix with each row and
column summing to one raises total expected gross value, some matrix of zeros and ones with the
same row and column sums also raises it (page 42). -/
theorem integral_witness [Fintype T] {U : Table T ℝ} {x : Flow T}
    (hx : Balanced x) (hg : 0 < grossGain U x) :
    ∃ y, Balanced y ∧ (∀ s t, y s t = 0 ∨ y s t = 1) ∧ 0 < grossGain U y := by
  classical
  obtain ⟨σ,hσ⟩ := (profitable_balanced_iff U).mp ⟨x,hx,hg⟩
  let y : Flow T := fun s t => if s = σ t then 1 else 0
  refine ⟨y, ⟨⟨?_,fun t => by simp [y]⟩, ?_⟩, ?_, ?_⟩
  · intro s t
    change 0 ≤ if s = σ t then (1 : ℝ) else 0
    split <;> simp
  · intro s
    simp [y, ← σ.symm_apply_eq]
  · intro s t
    unfold y
    split <;> simp
  · rw [grossGain, sum_comm]
    simpa [y, ite_mul] using hσ

end
end Vohra.ReportLaws
