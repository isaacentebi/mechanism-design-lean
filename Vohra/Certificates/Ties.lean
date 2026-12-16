module

public import Vohra.Regret.WorstProfile

@[expose] public section

/-! The quantitative checker resolves a tie among profitable moves
in input order, including ties between different bidders and profiles. -/

namespace Vohra.Certificates
open Regret Profiles Checker IC
variable {n m k : ℕ}

/-- If a finite list of candidates improves strictly on the initial
score, the computed maximizer is the first one with that score. -/
theorem first {α : Type} (score : α → ℚ) (a : α) (f : Fin n → α)
    (h : score a < score (selectBest score a f)) :
    ∃ i, selectBest score a f = f i ∧ ∀ j < i, score (f j) < score (f i) := by
  induction n generalizing a with
  | zero => simp [selectBest] at h
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    by_cases h0 : score a < score (f 0)
    · have he : selectBest score a f = selectBest score (f 0) g := by
        simp only [selectBest,Fin.foldl_succ,ite_eq_left h0,g]
      rw [he]
      by_cases h1 : score (f 0) < score (selectBest score (f 0) g)
      · obtain ⟨i,hi,hlt⟩ := ih (f 0) g h1
        refine ⟨i.succ,hi,?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact fun _ => h1.trans_eq (congrArg score hi)
        | succ j => exact fun hj => hlt j (Fin.succ_lt_succ_iff.mp hj)
      exact ⟨0,(selectBest_spec score (f 0) g).2.2 (le_of_not_gt h1),by simp⟩
    · have he : selectBest score a f = selectBest score a g := by
        simp only [selectBest,Fin.foldl_succ,ite_eq_right h0,g]
      rw [he] at h ⊢
      obtain ⟨i,hi,hlt⟩ := ih a g h
      refine ⟨i.succ,hi,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact fun _ =>
          (le_of_not_gt h0).trans_lt (h.trans_eq (congrArg score hi))
      | succ j => exact fun hj => hlt j (Fin.succ_lt_succ_iff.mp hj)

/-- For a nonempty finite rational table, every earlier true type
and every earlier report by the same type earns strictly less than
the selected move whenever lying can increase value less charge. -/
theorem single_order [NeZero n] (U : Input n) (p : Fin n → ℚ)
    (h : 0 < gain U p (worst U p).1 (worst U p).2) :
    let b := worst U p
    (∀ t < b.1, ∀ s, gain U p t s < gain U p b.1 b.2) ∧
    ∀ s < b.2, gain U p b.1 s < gain U p b.1 b.2 := by
  let score := fun b : Floyd.Move n => gain U p b.1 b.2
  let row t := selectBest score (t,t) fun s => (t,s)
  have hz (t : Fin n) : score (t,t) = 0 := by simp [score,gain]
  have hi : score (0,0) < score (selectBest score (0,0) row) := (hz 0).trans_lt h
  obtain ⟨i,he,hlt⟩ := first score (0,0) row hi
  change worst U p = row i at he
  have hr : score (i,i) < score (row i) := (hz i).trans_lt
    (lt_of_lt_of_eq h (congrArg score he))
  obtain ⟨j,hj,hlt'⟩ := first score (i,i) (fun s => (i,s)) hr
  change row i = (i,j) at hj
  dsimp only
  rw [he,hj]
  exact ⟨fun t ht s =>
    ((selectBest_spec score (t,t) (fun u => (t,u))).2.1 s).trans_lt
      ((hlt t ht).trans_eq (congrArg score hj)),hlt'⟩

variable (M : Market m n k) (p : Charges m n)
private def move (r : Profile m n) (i : Fin m) :=
  some (i,r,selectBest (Profiles.payoff M p i r) (r i) id)

private theorem local_le (r : Profile m n) (i : Fin m) (t : Fin n) :
    Profiles.payoff M p i r t - Profiles.payoff M p i r (r i) ≤
      profileGain M p (move M p r i) :=
  sub_le_sub ((selectBest_spec (Profiles.payoff M p i r) (r i) id).2.1 t) le_rfl

/-- At fixed charges on a complete finite rational private-value market,
every earlier profile, earlier bidder there or earlier report of the
chosen bidder there gives a strictly smaller gain than the profitable
move selected by the maximum-gain scan. -/
theorem market_order {i : Fin m} {r : Profile m n} {s : Fin n}
    (h : worstProfile M p = some (i,r,s)) :
    let g := Profiles.payoff M p i r s - Profiles.payoff M p i r (r i)
    (∀ q : Profile m n, encode q < encode r → ∀ j t,
      Profiles.payoff M p j q t - Profiles.payoff M p j q (q j) < g) ∧
    (∀ j < i, ∀ t, Profiles.payoff M p j r t - Profiles.payoff M p j r (r j) < g) ∧
    ∀ t < s, Profiles.payoff M p i r t < Profiles.payoff M p i r s := by
  let score := profileGain M p
  let rows := fun j : Fin (n^m) => bestAtProfile M p (decode j)
  have hpos := (worstProfile_spec M p h).1
  have hp : score none < score (worstProfile M p) := by
    rw [h]
    exact sub_pos.mpr hpos
  obtain ⟨u,hu,hu'⟩ := first score none rows hp
  change worstProfile M p = rows u at hu
  rw [hu] at hp h
  obtain ⟨j,hj,hj'⟩ := first score none (move M p (decode u)) hp
  change rows u = move M p (decode u) j at hj
  rw [hj] at h
  simp only [move,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro q hq a t
    rw [encode_decode] at hq
    have hh := hu' (encode q) hq
    rw [hj] at hh
    have hrow := (selectBest_spec score none (move M p q)).2.1 a
    have hrow' : score (move M p q a) ≤ score (rows (encode q)) := by
      unfold rows
      rw [decode_encode]
      exact hrow
    exact (local_le M p q a t).trans_lt (hrow'.trans_lt hh)
  · exact fun a ha t => (local_le M p _ a t).trans_lt (hj' a ha)
  · obtain ⟨w,hw,hw'⟩ := first (Profiles.payoff M p j (decode u)) (decode u j) id hpos
    rw [hw]
    exact hw'

/-- In any ordered list of moves on a rational table with fixed rational
charges, the displayed profitable move is the first one that strictly
raises value less charge. -/
theorem first_lie {U : Input n} {q : Fin n → ℚ} {moves : List (Floyd.Move n)}
    {b : Floyd.Move n} (h : findLie U q moves = some b) :
    0 < gain U q b.1 b.2 ∧ ∃ before after, moves = before ++ b :: after ∧
      ∀ a ∈ before, gain U q a.1 a.2 ≤ 0 := by
  simpa [findLie,List.find?_eq_some_iff_append] using h

end Vohra.Certificates
