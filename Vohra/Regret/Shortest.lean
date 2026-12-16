module

public import Vohra.Regret.Worst

@[expose] public section

/-! Chapters 3–4. A shortest cycle using only selected moves. Give each
selected move length one and each other move length n + 1. Floyd starts
each diagonal at the cost of the self-loop, so a walk it returns is never
empty. Selecting the least diagonal gives a shortest nonempty cycle. -/

namespace Vohra.Regret.Shortest
open Network Floyd Quiver
attribute [local instance] Network.complete
variable {n : ℕ} (allowed : Fin n → Fin n → Bool) {i j : Fin n}

/-- Arc directions are reversed in a report list. -/
def fee (s t : Fin n) : ℚ := if allowed t s then 1 else n + 1

def uses (c : Route i j) := ∀ b ∈ reports c, allowed b.1 b.2 = true

private noncomputable def lengthCost (c : Route i j) :=
  Network.cost (fun s t => (fee allowed s t : ℝ)) c

private theorem estimates (c : Route i j) :
    (c.length : ℝ) ≤ lengthCost allowed c ∧
    (uses allowed c → lengthCost allowed c = (c.length : ℝ)) ∧
    (lengthCost allowed c ≤ n → uses allowed c) := by
  induction c with
  | nil => simp [lengthCost, uses, reports]
  | @cons a b c e ih =>
    have hn : 0 ≤ lengthCost allowed c := (Nat.cast_nonneg _).trans ih.1
    have hu : uses allowed (c.cons e) ↔ allowed b a = true ∧ uses allowed c := by
      simp [uses,reports]
    have hc : lengthCost allowed (c.cons e) =
        lengthCost allowed c + (fee allowed a b : ℝ) := by simp [lengthCost]
    rw [hu,hc,Path.length_cons,Nat.cast_succ]
    by_cases h : allowed b a = true
    · simp only [fee,h,↓reduceIte,Rat.cast_one,true_and]
      exact ⟨by linarith [ih.1],fun ha => by rw [ih.2.1 ha],
        fun ha => ih.2.2 (by linarith)⟩
    · simp only [fee,h,Bool.false_eq_true,↓reduceIte,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,false_and]
      exact ⟨by linarith [ih.1,Nat.cast_nonneg (α := ℝ) n],
        fun ha => ha.elim,fun ha => by linarith⟩

private theorem nonempty (w : Fin n → Fin n → ℚ) (i j : Fin n) :
    (paths w i j).moves ≠ [] := by
  suffices ∀ (ks : List (Fin n)) (M : Matrix n), (∀ a b, (M a b).moves ≠ []) →
      ∀ a b, (visit M ks a b).moves ≠ [] from
    this _ _ (by simp [start]) i j
  intro ks
  induction ks with
  | nil => exact fun _ h => h
  | cons k ks ih =>
    intro M h
    rw [visit]
    split
    · exact h
    apply ih
    intro a b
    simp only [step,tabulate_eq,better]
    split
    · simp [h]
    exact h a b

private theorem regular : Regular (paths (fee allowed)) := by
  intro r
  obtain ⟨c,_,hc⟩ := valid_paths (fee allowed) r r
  exact (Rat.cast_nonneg (K := ℝ)).mp
    (((Nat.cast_nonneg c.length).trans (estimates allowed c).1).trans_eq hc)

/-- The computed distance is no greater than the cost of any nonempty walk,
including walks returning to the starting point. -/
theorem distance_le (c : Route i j) (h : 0 < c.length) :
    ((paths (fee allowed) i j).weight : ℝ) ≤
      Network.cost (fun s t => (fee allowed s t : ℝ)) c := by
  have one (s t : Fin n) : ((paths (fee allowed) s t).weight : ℝ) ≤
      (fee allowed s t : ℝ) := Rat.cast_le.mpr <| by
    simpa [paths,start] using visit_le (start (fee allowed)) (List.finRange n) s t
  induction c with
  | nil => simp at h
  | @cons a b c f ih =>
    rw [cost_cons]
    by_cases hc : 0 < c.length
    · have htri := visit_triangle _ _ (regular allowed) a (.inr (List.mem_finRange a)) i b
      have hh := (Rat.cast_le (K := ℝ)).mpr htri
      rw [Rat.cast_add] at hh
      exact hh.trans (add_le_add (ih hc) (one a b))
    cases c with
    | nil => simpa using one i b
    | cons => simp at hc


variable [NeZero n]

def index (M : Matrix n) : Fin n :=
  selectBest (fun i => -(M i i).weight) (Fin.rev 0) Fin.rev

private theorem index_le (M : Matrix n) (r : Fin n) :
    (M (index M) (index M)).weight ≤ (M r r).weight := by
  have h := (selectBest_spec (fun i => -(M i i).weight) (Fin.rev 0) Fin.rev).2.1 (Fin.rev r)
  simpa only [Fin.rev_rev,neg_le_neg_iff,index] using h

/-- Among shortest eligible cycles start at the last possible row. -/
def pick : Fin n × List (Move n) :=
  let M := paths (fee allowed)
  let t := index M
  (t,(M t t).moves)

/-- If selected moves among n labels form a nonempty closed walk of length
at most n, the returned cycle consists of selected moves and uses as few as
possible, even in comparison with walks of arbitrary length. -/
theorem pick_spec (exists_short : ∃ (s : Fin n) (c : Route s s),
    0 < c.length ∧ c.length ≤ n ∧ uses allowed c) :
    let a := pick allowed
    ∃ c : Route a.1 a.1, reports c = a.2 ∧ 0 < c.length ∧ c.length ≤ n ∧
      uses allowed c ∧ ∀ (s : Fin n) (d : Route s s),
        0 < d.length → uses allowed d → c.length ≤ d.length := by
  let M := paths (fee allowed)
  let r := index M
  obtain ⟨c,hc,hcost⟩ := valid_paths (fee allowed) r r
  have hp : 0 < c.length := by
    have ne : reports c ≠ [] := hc ▸ nonempty (fee allowed) r r
    cases c with
    | nil => exact (ne rfl).elim
    | cons => simp
  have le (s : Fin n) (d : Route s s) (hd : 0 < d.length) (ha : uses allowed d) :
      lengthCost allowed c ≤ (d.length : ℝ) :=
    hcost.le.trans (((Rat.cast_le (K := ℝ)).mpr (index_le M s)).trans
      ((distance_le allowed d hd).trans_eq ((estimates allowed d).2.1 ha)))
  obtain ⟨s,d,hd,hn,ha⟩ := exists_short
  have hle := (le s d hd ha).trans (Nat.cast_le.mpr hn)
  have he := estimates allowed c
  exact ⟨c,hc,hp,Nat.cast_le.mp (he.1.trans hle),he.2.2 hle,
    fun j b hb ha => Nat.cast_le.mp (he.1.trans (le j b hb ha))⟩

end Vohra.Regret.Shortest
