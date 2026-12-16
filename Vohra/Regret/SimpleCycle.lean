module

public import Vohra.Regret.Shortest

@[expose] public section

/-! Chapters 3–4. A repeated type in a proper prefix of a shortest
nonempty cycle would itself close a shorter allowed walk. -/

namespace Vohra.Regret.Shortest
open Network Floyd Quiver
attribute [local instance] Network.complete
variable {n : ℕ}

private theorem short_walk (allowed : Fin n → Fin n → Bool) {k : ℕ}
    (hmin : ∀ (i : Fin n) (d : Route i i), 0 < d.length → uses allowed d → k ≤ d.length)
    {s t : Fin n} (p : Route s t) (ha : uses allowed p) (hl : p.length < k) :
    p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons a b p f ih =>
    have prev : uses allowed p := fun u hu => ha u (List.mem_cons_of_mem _ hu)
    rw [Path.length_cons] at hl
    rw [Path.vertices_cons, List.nodup_concat]
    refine ⟨?_, ih prev (by omega)⟩
    intro hb
    obtain ⟨l,r,rfl⟩ := p.exists_eq_comp_of_mem_vertices hb
    have cycle : uses allowed (r.cons f) := by
      intro u hu
      apply ha u
      rw [reports, reports_comp]
      rw [reports] at hu
      exact List.mem_append_left _ hu
    have le := hmin b (r.cons f) (by simp) cycle
    rw [Path.length_cons] at le
    rw [Path.length_comp] at hl
    omega

/-- For any allowed reporting moves on finitely many types, a nonempty
closed walk using only allowed moves and having minimum length among all
such walks repeats no type before its final return. -/
theorem simple (allowed : Fin n → Fin n → Bool) {s : Fin n} {c : Network.Route s s}
    (hp : 0 < c.length) (ha : uses allowed c)
    (hmin : ∀ (i : Fin n) (d : Network.Route i i),
      0 < d.length → uses allowed d → c.length ≤ d.length) :
    c.vertices.dropLast.Nodup := by
  cases c with
  | nil => simp at hp
  | cons p f =>
    have prev : uses allowed p := fun u hu => ha u (List.mem_cons_of_mem _ hu)
    simpa using short_walk allowed hmin p prev (by simp)

end Vohra.Regret.Shortest
