module

public import Vohra.Challenge.Incentives

@[expose] public section

/-! A direct challenge is different from a path of challenges across holders. -/

namespace Vohra.Challenge
open Regret Profiles Function
variable {m n : ℕ} (E : Edges m) (h : Fin m) (v : Fin n → ℚ)

/-- With fixed challenge rights and a common finite rational value grid, the holder retains the
seat exactly when nobody with a direct right to challenge submits a strictly higher bid. -/
theorem retains_iff (r : Profile m n) :
    winner E h v r = h ↔ ∀ i, E i h → v (r i) ≤ v (r h) := by
  obtain ⟨allow,higher,keep,_⟩ := winner_spec E h v r
  constructor
  · intro eq i edge
    have le := higher i (by simp [eligible,edge])
    rwa [eq] at le
  · intro le
    apply keep
    simp only [eligible, Bool.or_eq_true, beq_iff_eq] at allow
    rcases allow with self | edge
    · rw [self]
    · exact le _ edge

/-- On a common finite rational grid containing two distinct values with all report combinations
available, a given other agent can win the seat in one round exactly when that agent has a
direct challenge edge to the current holder. -/
theorem can_unseat_iff (different : ∃ a b, v a < v b) (i : Fin m) (other : i ≠ h) :
    (∃ r, winner E h v r = i) ↔ E i h := by
  constructor
  · rintro ⟨r,win⟩
    have allow := (winner_spec E h v r).1
    simpa [win,eligible,other] using allow
  · intro edge
    obtain ⟨a,b,lt⟩ := different
    let r : Profile m n := update (fun _ => a) i b
    refine ⟨r,?_⟩
    by_contra lose
    have le := (winner_spec E h v r).2.1 i (by simp [eligible,edge])
    change v ((update (fun _ => a) i b) i) ≤
      v ((update (fun _ => a) i b) (winner E h v r)) at le
    rw [update_self,update_of_ne lose] at le
    exact lt.not_ge le

private theorem index_le (r q : Profile m n) (agree : ∀ i, eligible E h i → v (r i) = v (q i)) :
    winner E h v r ≤ winner E h v q := by
  obtain ⟨er,hr,_,tie⟩ := winner_spec E h v r
  obtain ⟨eq,hq,keep,_⟩ := winner_spec E h v q
  have backward := hq _ er
  rw [← agree _ er,← agree _ eq] at backward
  have equal := le_antisymm (hr _ eq) backward
  by_cases self : winner E h v r = h
  · rw [self] at equal
    have hqmax := equal.le
    rw [agree _ eq,agree _ (by simp [eligible])] at hqmax
    rw [self, keep hqmax]
  · exact tie self _ eq equal

/-- With fixed rights, a finite rational grid and the eligible runner-up price, changing any
number of reports without changing the bid amounts of eligible agents leaves the winner
and every bill unchanged. -/
theorem excluded_irrelevant (r q : Profile m n)
    (agree : ∀ i, eligible E h i → v (r i) = v (q i)) :
    winner E h v r = winner E h v q ∧ ∀ i, charges E h v i r = charges E h v i q := by
  have win := le_antisymm (index_le E h v r q agree)
    (index_le E h v q r fun i hi => (agree i hi).symm)
  refine ⟨win,fun i => ?_⟩
  have he : rival E h v r i = rival E h v q i := by
    funext j
    unfold rival
    split
    · rename_i hj
      exact agree j hj.1
    · rfl
  rw [charges,charges,win,threshold,threshold,he]

/-- With a common finite rational grid and no direct challenger other than the holder,
the holder always keeps the seat and every bill is zero. -/
theorem sole_holder (alone : ∀ i, i ≠ h → ¬E i h) (r : Profile m n) :
    winner E h v r = h ∧ ∀ i, charges E h v i r = 0 := by
  have win := (retains_iff E h v r).mpr (fun i edge => by
    rw [show i = h from Decidable.byContradiction fun ne => alone i ne edge])
  refine ⟨win, fun i => ?_⟩
  rw [charges,win]
  split
  · rename_i eq
    subst i
    apply le_antisymm
    · refine (threshold_le_iff E h v r h 0).mpr ⟨le_rfl,fun j he ne => ?_⟩
      exact (alone j ne (by simpa [eligible,ne] using he)).elim
    · exact ((threshold_le_iff E h v r h _).mp le_rfl).1
  · rfl

end Vohra.Challenge
