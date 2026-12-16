module

public import Vohra.IC.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Exact Floyd–Warshall on a complete directed graph. We retain the sequence
of moves as well as the distance. The moves are stored in the direction in
which the agent reports, which reverses the graph's arrows. -/

namespace Vohra.Floyd
open Network Quiver
attribute [local instance] Network.complete
variable {n : ℕ}

abbrev Move (n : ℕ) := Fin n × Fin n

structure Entry (n : ℕ) where
  weight : ℚ
  moves : List (Move n)
  deriving Repr

/-- Each stage is stored as data. A function returning an entry could
recompute the previous stage every time the compiler applies it. -/
structure Matrix (n : ℕ) where
  rows : Vector (Vector (Entry n) n) n

instance : CoeFun (Matrix n) (fun _ => Fin n → Fin n → Entry n) :=
  ⟨fun M i j => M.rows[i.val][j.val]⟩

def tabulate (f : Fin n → Fin n → Entry n) : Matrix n :=
  ⟨Vector.ofFn fun i => Vector.ofFn (f i)⟩

@[simp] theorem tabulate_eq (f : Fin n → Fin n → Entry n) (i j : Fin n) :
    tabulate f i j = f i j := by
  change (tabulate f).rows[i.val][j.val] = _
  simp [tabulate]

def start (w : Fin n → Fin n → ℚ) : Matrix n :=
  tabulate fun i j => ⟨w i j, [(j,i)]⟩

def better (a b c : Entry n) : Entry n :=
  if b.weight + c.weight < a.weight then ⟨b.weight + c.weight, c.moves ++ b.moves⟩ else a

def step (M : Matrix n) (k : Fin n) : Matrix n :=
  tabulate fun i j => better (M i j) (M i k) (M k j)

def visit (M : Matrix n) : List (Fin n) → Matrix n
  | [] => M
  | k :: ks => if (M k k).weight < 0 then M else visit (step M k) ks

def paths (w : Fin n → Fin n → ℚ) := visit (start w) (List.finRange n)

def Regular (M : Matrix n) : Prop := ∀ i, 0 ≤ (M i i).weight

def Triangle (M : Matrix n) (k : Fin n) : Prop :=
  ∀ i j, (M i j).weight ≤ (M i k).weight + (M k j).weight

theorem step_weight (M : Matrix n) (k i j : Fin n) :
    (step M k i j).weight = min (M i j).weight ((M i k).weight + (M k j).weight) := by
  simp only [step, tabulate_eq, better]
  split
  · exact (min_eq_right (by linarith)).symm
  · exact (min_eq_left (by linarith)).symm

theorem step_le (M : Matrix n) (k i j : Fin n) : (step M k i j).weight ≤ (M i j).weight := by
  rw [step_weight]
  exact min_le_left _ _

theorem step_via (M : Matrix n) (k i j : Fin n) :
    (step M k i j).weight ≤ (M i k).weight + (M k j).weight := by
  rw [step_weight]
  exact min_le_right _ _

theorem step_triangle (M : Matrix n) (k : Fin n) (h : 0 ≤ (M k k).weight) :
    Triangle (step M k) k := by
  intro i j
  have a : (step M k i k).weight = (M i k).weight := by
    rw [step_weight, min_eq_left (by linarith)]
  have b : (step M k k j).weight = (M k j).weight := by
    rw [step_weight, min_eq_left (by linarith)]
  rw [a,b]
  exact step_via M k i j

theorem preserve (M : Matrix n) (k l : Fin n) (h : 0 ≤ (M k k).weight)
    (ht : Triangle M l) : Triangle (step M k) l := by
  intro i j
  have via := step_via M k i j
  have le := step_le M k i j
  conv_rhs => rw [step_weight, step_weight]
  rcases min_choice (M i l).weight ((M i k).weight + (M k l).weight) with hl | hl <;>
    rcases min_choice (M l j).weight ((M l k).weight + (M k j).weight) with hr | hr <;>
    rw [hl,hr] <;> linarith [ht i j, ht i k, ht k j, ht k k]

theorem visit_le (M : Matrix n) (ks : List (Fin n)) (i j : Fin n) :
    (visit M ks i j).weight ≤ (M i j).weight := by
  induction ks generalizing M with
  | nil => exact le_rfl
  | cons k ks ih =>
    rw [visit]
    split
    · exact le_rfl
    exact (ih _).trans (step_le M k i j)

theorem visit_triangle (M : Matrix n) (ks : List (Fin n)) (h : Regular (visit M ks))
    (l : Fin n) (hl : Triangle M l ∨ l ∈ ks) : Triangle (visit M ks) l := by
  induction ks generalizing M with
  | nil => exact hl.resolve_right (by simp)
  | cons k ks ih =>
    have hk := (h k).trans (visit_le M (k :: ks) k k)
    rw [visit, ite_eq_right (not_lt.mpr hk)] at h ⊢
    apply ih _ h
    rcases hl with hT | hm
    · exact .inl (preserve M k l hk hT)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl (step_triangle M l hk)
    exact .inr hm

/-- In a finite complete rational network, if the final diagonal is nonnegative, every row satisfies the original arc inequalities. -/
theorem row_feasible (w : Fin n → Fin n → ℚ) (h : Regular (paths w)) (r i j : Fin n) :
    (paths w r j).weight - (paths w r i).weight ≤ w i j := by
  have h1 := visit_triangle _ _ h i (.inr (List.mem_finRange _)) r j
  have h2 : (paths w i j).weight ≤ w i j := by
    simpa [paths, start] using visit_le (start w) (List.finRange n) i j
  change (paths w r j).weight ≤ (paths w r i).weight + (paths w i j).weight at h1
  linarith

def reports {i : Fin n} : {j : Fin n} → Route i j → List (Move n)
  | _, .nil => []
  | j, @Path.cons _ _ _ k _ p _ => (j,k) :: reports p

theorem reports_comp {i j k : Fin n} (p : Route i j) (q : Route j k) :
    reports (p.comp q) = reports q ++ reports p := by
  induction q with
  | nil => simp [reports]
  | cons q e ih => simp [reports, ih]

def Valid (w : Fin n → Fin n → ℚ) (M : Matrix n) : Prop :=
  ∀ i j, ∃ p : Route i j, reports p = (M i j).moves ∧
    cost (fun a b => (w a b : ℝ)) p = ((M i j).weight : ℝ)

theorem valid_start (w : Fin n → Fin n → ℚ) : Valid w (start w) := by
  intro i j
  refine ⟨.cons .nil (), ?_, ?_⟩ <;> simp [start, reports]

theorem valid_step {w : Fin n → Fin n → ℚ} {M : Matrix n} (h : Valid w M) (k : Fin n) :
    Valid w (step M k) := by
  intro i j
  simp only [step, tabulate_eq, better]
  split
  · obtain ⟨p,hp,cp⟩ := h i k
    obtain ⟨q,hq,cq⟩ := h k j
    exact ⟨p.comp q, by simp [reports_comp, hp, hq], by simp [cp, cq]⟩
  exact h i j

theorem valid_visit {w : Fin n → Fin n → ℚ} {M : Matrix n} (h : Valid w M)
    (ks : List (Fin n)) : Valid w (visit M ks) := by
  induction ks generalizing M with
  | nil => exact h
  | cons k ks ih =>
    rw [visit]
    split
    · exact h
    exact ih (valid_step h k)

/-- Each computed entry in a finite complete rational graph records a real walk of exactly the indicated cost, with its moves listed in reverse direction. -/
theorem valid_paths (w : Fin n → Fin n → ℚ) : Valid w (paths w) :=
  valid_visit (valid_start w) _

end Vohra.Floyd
