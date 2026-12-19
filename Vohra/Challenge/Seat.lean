module

public import Vohra.Regret.Report

@[expose] public section

/-! A one-round contest for one seat, with a publicly known holder and fixed
challenge rights. A directed edge i → h lets i challenge h directly. -/

namespace Vohra.Challenge
open Regret Profiles Function
variable {m n : ℕ}

abbrev Edges (m : ℕ) := Fin m → Fin m → Bool

/-- Only the current holder and direct challengers can win. -/
def eligible (E : Edges m) (h i : Fin m) : Bool := i == h || E i h

private theorem first {α : Type} (score : α → ℚ) (a : α) (f : Fin n → α) :
    let b := selectBest score a f
    b = a ∨ ∃ j, b = f j ∧ ∀ k, k < j → score (f k) < score b := by
  induction n generalizing a with
  | zero => exact Or.inl rfl
  | succ n ih =>
    let g : Fin n → α := fun i => f i.succ
    let x := if score a < score (f 0) then f 0 else a
    have step : selectBest score a f = selectBest score x g := by
      simp only [selectBest, Fin.foldl_succ, x, g]
      split <;> rfl
    dsimp only
    rw [step]
    by_cases keep : selectBest score x g = x
    · rw [keep]
      unfold x
      split
      · exact Or.inr ⟨0,rfl,fun _ e => False.elim (Fin.not_lt_zero _ e)⟩
      · exact Or.inl rfl
    obtain ⟨j,hj,hfirst⟩ := (ih x g).resolve_left keep
    refine Or.inr ⟨j.succ,hj,Fin.cases (fun _ => ?_) (fun k hk => ?_)⟩
    · have h0 : score (f 0) ≤ score x := by
        unfold x
        split
        · exact le_rfl
        · exact le_of_not_gt (by assumption)
      exact h0.trans_lt (lt_of_not_ge (mt (selectBest_spec score x g).2.2 keep))
    · exact hfirst k (Fin.succ_lt_succ_iff.mp hk)

variable (E : Edges m) (h : Fin m) (v : Fin n → ℚ)

def candidate (i : Fin m) := if eligible E h i then i else h

/-- Start with the holder, then scan eligible agents in index order, replacing only on a strict gain. -/
def winner (r : Profile m n) : Fin m :=
  selectBest (fun i => v (r i)) h (candidate E h)

/-- For fixed challenge rights and a common finite rational value grid, the holder or a direct
challenger with the largest eligible report wins, with priority for the holder then the lowest index. -/
theorem winner_spec (r : Profile m n) :
    let w := winner E h v r
    eligible E h w ∧
    (∀ i, eligible E h i → v (r i) ≤ v (r w)) ∧
    (v (r w) ≤ v (r h) → w = h) ∧
    (w ≠ h → ∀ i, eligible E h i → v (r i) = v (r w) → w ≤ i) := by
  obtain ⟨_,all,tie⟩ := selectBest_spec (fun i => v (r i)) h (candidate E h)
  have prior := first (fun i => v (r i)) h (candidate E h)
  change winner E h v r = h ∨ ∃ j, winner E h v r = candidate E h j ∧
    ∀ k, k < j → v (r (candidate E h k)) < v (r (winner E h v r)) at prior
  refine ⟨?_,fun i hi => ?_,tie,fun ne i hi heq => ?_⟩
  · rcases prior with ha | ⟨j,hj,_⟩
    · rw [ha]; simp [eligible]
    · rw [hj,candidate]
      split
      · assumption
      · simp [eligible]
  · have le := all i
    rwa [candidate, ite_eq_left hi] at le
  · obtain ⟨j,hj,prior⟩ := prior.resolve_left ne
    rw [candidate] at hj
    split at hj
    · by_contra! hlt
      have hbad := prior i (hj ▸ hlt)
      rw [candidate, ite_eq_left hi, heq] at hbad
      exact lt_irrefl _ hbad
    · exact (ne hj).elim

def rival (r : Profile m n) (i j : Fin m) : ℚ :=
  if eligible E h j ∧ j ≠ i then v (r j) else 0

/-- A winning report for i triggers the largest other eligible bid, with a zero floor. -/
def threshold (r : Profile m n) (i : Fin m) : ℚ :=
  selectBest id 0 (rival E h v r i)

/-- For fixed rights and finite rational reports, the winning charge is at most a given amount
exactly when that amount covers zero and every other eligible report. -/
theorem threshold_le_iff (r : Profile m n) (i : Fin m) (p : ℚ) :
    threshold E h v r i ≤ p ↔ 0 ≤ p ∧ ∀ j, eligible E h j → j ≠ i → v (r j) ≤ p := by
  obtain ⟨zero,all,_⟩ := selectBest_spec id 0 (rival E h v r i)
  constructor
  · intro bound
    refine ⟨le_trans zero bound,fun j he ne => ?_⟩
    have le : rival E h v r i j ≤ p := le_trans (all j) bound
    rwa [rival,ite_eq_left ⟨he,ne⟩] at le
  · rintro ⟨hp,upper⟩
    rcases first id 0 (rival E h v r i) with ha | ⟨j,hj,_⟩
    · exact ha.le.trans hp
    · apply hj.le.trans
      rw [rival]
      split
      · rename_i hne
        exact upper j hne.1 hne.2
      · exact hp

/-- With fixed rights and a finite rational grid, an agent's own report does not affect the price
that agent would pay upon winning. -/
theorem threshold_update (r : Profile m n) (i : Fin m) (s : Fin n) :
    threshold E h v (update r i s) i = threshold E h v r i := by
  unfold threshold
  have he : rival E h v (update r i s) i = rival E h v r i := by
    funext j
    by_cases hji : j = i
    · simp [rival,hji]
    · simp [rival,update_of_ne hji]
  rw [he]

end Vohra.Challenge
