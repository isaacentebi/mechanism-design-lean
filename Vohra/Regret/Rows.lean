module

public import Vohra.Regret.Basic

@[expose] public section

/-! Chapters 3–4. Store one vector per walk length so each new cost
uses the previous row directly, even when the network has negative cycles. -/

namespace Vohra.Regret
open IC Checker Finset

variable {n : ℕ}

/-- The row at length k stores one minimum for each of the n destinations. -/
abbrev RowTable (n : ℕ) := Vector (Vector ℚ n) (n + 1)

/-- Extend the previous costs by trying every possible last edge. -/
def RowTable.step (U : Input n) (prev : Vector ℚ n) : Vector ℚ n :=
  Vector.ofFn fun i => univ.inf' ⟨i, mem_univ i⟩ fun j => prev[j.val] + arc U j i

/-- Append one row per edge, keeping all earlier lengths available. -/
def RowTable.build (U : Input n) : (m : ℕ) → Vector (Vector ℚ n) (m + 1)
  | 0 => (Vector.emptyWithCapacity (n + 1)).push (Vector.ofFn fun i => U i i)
  | m + 1 =>
    let t := RowTable.build U m
    t.push (RowTable.step U t[m])

/-- Compute all n + 1 rows in order, starting with the diagonal of the rational table. -/
def rowTable (U : Input n) : RowTable n := RowTable.build U n

/-- Look up a stored cost by walk length and destination. -/
def lookup (t : RowTable n) (k : Fin (n + 1)) (i : Fin n) : ℚ := t[k.val][i.val]

-- Expand before the compiler adds the two index arguments, so a partially
-- applied lookup captures the already constructed table.
/-- Bind `rows U` once to reuse the same table for every lookup. -/
@[macro_inline] def rows (U : Input n) : Fin (n + 1) → Fin n → ℚ := lookup (rowTable U)

private theorem build_eq (U : Input n) (m k : ℕ) (hk : k < m + 1) (i : Fin n) :
    (RowTable.build U m)[k][i.val] = cost U k i := by
  induction m generalizing k i with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [RowTable.build, cost]
  | succ m ih =>
    rw [RowTable.build]
    by_cases h : k < m + 1
    · rw [Vector.getElem_push_lt h]
      exact ih k h i
    have e : k = m + 1 := by omega
    subst k
    rw [Vector.getElem_push_eq, RowTable.step, Vector.getElem_ofFn, cost]
    apply Finset.inf'_congr _ rfl
    intro j _
    rw [ih m (by omega) j]

/-- For any rational table of n types, every stored entry for length k from zero through n
equals the minimum cost of a walk of exactly k edges to that destination when each source
starts at its diagonal value. -/
theorem rows_eq (U : Input n) (k : Fin (n + 1)) (i : Fin n) :
    rows U k i = cost U k.val i :=
  build_eq U n k.val k.isLt i

end Vohra.Regret
