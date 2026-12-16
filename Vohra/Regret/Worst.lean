module

public import Vohra.Regret.Basic

@[expose] public section

/-! Pages 40–42. Search for the largest gain at the given charges,
including the zero gain from reporting truthfully. -/

namespace Vohra.Regret
open IC Checker
variable {n : ℕ}

/-- Scan the candidates in order, keeping the first maximizer and its score. -/
def selectBest {α : Type} (score : α → ℚ) (a : α) (f : Fin n → α) : α :=
  (Fin.foldl n (fun best i =>
    let b := f i
    let v := score b
    if best.1 < v then (v,b) else best) (score a,a)).2

/-- The scan beats or ties every candidate and keeps its starting choice if that choice ties for best. -/
theorem selectBest_spec {α : Type} (score : α → ℚ) (a : α) (f : Fin n → α) :
    let b := selectBest score a f
    score a ≤ score b ∧ (∀ i, score (f i) ≤ score b) ∧ (score b ≤ score a → b = a) := by
  induction n generalizing a with
  | zero => simp [selectBest]
  | succ n ih =>
    simp only [selectBest, Fin.foldl_succ]
    by_cases h : score a < score (f 0)
    · rw [ite_eq_left h]
      obtain ⟨le, all, _⟩ := ih (f 0) (fun i => f i.succ)
      exact ⟨h.le.trans le, Fin.cases le all, fun back => (h.not_ge (le.trans back)).elim⟩
    rw [ite_eq_right h]
    obtain ⟨le, all, keep⟩ := ih a (fun i => f i.succ)
    exact ⟨le, Fin.cases ((le_of_not_gt h).trans le) all, keep⟩

variable [NeZero n] (U : Input n) (p : Fin n → ℚ)

/-- A true type and report attaining the largest gain, with ties broken in table order. -/
def worst : Floyd.Move n :=
  let score := fun b : Floyd.Move n => gain U p b.1 b.2
  selectBest score (0,0) fun t => selectBest score (t,t) fun s => (t,s)

/-- In a nonempty finite rational table at fixed charges, the selected type and report
attain the largest possible increase in value minus charge. -/
theorem worst_spec (t s : Fin n) :
    gain U p t s ≤ gain U p (worst U p).1 (worst U p).2 := by
  let score := fun b : Floyd.Move n => gain U p b.1 b.2
  let row := fun t => selectBest score (t,t) fun s => (t,s)
  exact ((selectBest_spec score (t,t) (fun s => (t,s))).2.1 s).trans
    ((selectBest_spec score (0,0) row).2.1 t)

/-- For a nonempty rational table at fixed rational charges, a real number bounds all
reporting gains exactly when it bounds the gain from the selected report. -/
theorem worst_bound_iff (e : ℝ) :
    Bound U e (fun t => (p t : ℝ)) ↔ (↑(gain U p (worst U p).1 (worst U p).2) : ℝ) ≤ e := by
  constructor
  · intro h
    simpa only [gain, realTable, Rat.cast_sub] using h (worst U p).1 (worst U p).2
  intro h t s
  simpa only [gain, realTable, Rat.cast_sub] using
    ((Rat.cast_le (K := ℝ)).mpr (worst_spec U p t s)).trans h

/-- In a nonempty finite rational table, the largest gain is zero exactly when honest
reporting maximizes value minus the charge for every type. -/
theorem worst_zero_iff :
    gain U p (worst U p).1 (worst U p).2 = 0 ↔ Honest U p := by
  constructor
  · exact fun h t s => sub_nonpos.mp ((worst_spec U p t s).trans_eq h)
  intro h
  exact le_antisymm (sub_nonpos.mpr (h _ _)) (by simpa [gain] using worst_spec U p 0 0)

end Vohra.Regret
