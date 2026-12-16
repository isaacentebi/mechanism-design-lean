module

public import Vohra.Partitions.Basic

@[expose] public section

/-! Section 5.2. An assignment of goods induces a partition by owner,
including one block for any goods kept by the seller. -/

namespace Vohra.Partitions
open Finset Items Efficiency.Packages
noncomputable section

def Binary {K : Type} (f : K → ℝ) := ∀ k, f k = 0 ∨ f k = 1

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {v : I → Val G} {y : I × Finset G → ℝ} {z : Partition G → ℝ}

def fibre (r : Assignment I G) (a : Option I) : Finset G :=
  univ.filter fun x => r x = a

def blocks (r : Assignment I G) : Partition G := by
  refine ⟨(univ.image (fibre r)).erase ∅, notMem_erase _ _, fun x => ?_⟩
  have hx : x ∈ fibre r (r x) := by simp [fibre]
  refine ⟨fibre r (r x), mem_erase.mpr ⟨ne_empty_of_mem hx, mem_image_of_mem _ (mem_univ _)⟩,
    hx, fun b hb xb => ?_⟩
  obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_erase.mp hb).2
  rw [(mem_filter.mp xb).2]

/-- In any assignment of finitely many goods to finitely many buyers or the seller, each
buyer’s nonempty bundle is a block of the partition by owner. -/
theorem held_block (r : Assignment I G) (i : I) (h : held r i ≠ ∅) :
    held r i ∈ (blocks r).val :=
  mem_erase.mpr ⟨h, mem_image.mpr ⟨some i, mem_univ _, rfl⟩⟩

def sold (r : Assignment I G) (k : I × Finset G) : ℝ :=
  if k.2 = ∅ then 0 else certain r k

def point (σ τ : Partition G) : ℝ := if σ = τ then 1 else 0

/-- Putting unit weight on a single partition of finitely many goods supplies one copy of each
block and zero copies of every other bundle. -/
theorem point_supply (σ : Partition G) (b : Finset G) :
    (∑ τ : Partition G, if b ∈ τ.val then point σ τ else 0) =
      if b ∈ σ.val then 1 else 0 := by
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · simp [point]
  · intro τ _ ne
    simp [point, ne.symm]

omit [Fintype I] in
/-- For any assignment of finitely many goods, the sale quantity for each buyer and bundle is
either zero or one. -/
theorem sold_binary (r : Assignment I G) : Binary (sold r) := by
  intro k
  unfold sold certain
  split_ifs <;> simp

omit [Fintype G] in
/-- The weight assigned to each partition when one partition is chosen with certainty is
either zero or one. -/
theorem point_binary (σ : Partition G) : Binary (point σ) := by
  intro τ
  unfold point
  split <;> simp

/-- If finitely many buyers value the empty bundle at zero, counting only nonempty sales in
any assignment of finitely many goods gives exactly the sum of the buyers’ values for their
holdings. -/
theorem sold_value (empty : ∀ i, v i ∅ = 0) (r : Assignment I G) :
    LP.dot (worth v) (sold r) = ∑ i, v i (held r i) := by
  rw [← certain_value]
  apply sum_congr rfl
  rintro ⟨i,b⟩ _
  by_cases e : b = ∅ <;> simp [sold, e, worth, empty]

/-- Every assignment of finite goods to finite buyers, with unsold goods
allowed, admits zero-one CAP2 quantities and a single chosen partition. -/
theorem lift_assignment (r : Assignment I G) : Feasible (sold r) (point (blocks r)) := by
  have h := certain_feasible r
  refine ⟨fun k => ?_, fun σ => ?_, fun i => ?_, fun b => ?_, by simp [point]⟩
  · rcases sold_binary r k with e | e <;> simp [e]
  · rcases point_binary (blocks r) σ with e | e <;> simp [e]
  · refine (sum_le_sum ?_).trans (h.buyers i)
    intro b _
    unfold sold
    split
    · exact h.nonneg _
    · exact le_rfl
  · rw [point_supply]
    by_cases e : b = ∅
    · simp [sold, e, (blocks r).property.1]
    obtain ⟨x, xb⟩ := ne_empty_iff_nonempty.mp e
    by_cases hb : b ∈ (blocks r).val
    · rw [ite_eq_left hb]
      refine (sum_le_sum ?_).trans (h.goods x)
      intro i _
      refine le_trans ?_ (single_le_sum (f := fun c : Finset G =>
        if x ∈ c then certain r (i,c) else 0) ?_ (mem_univ b))
      · simp [sold, e, xb]
      · intro c _
        split
        · exact h.nonneg _
        · exact le_rfl
    · have ne (i : I) : held r i ≠ b := by
        rintro rfl
        exact hb (held_block r i e)
      simp [sold, e, certain, ne, hb]

private theorem only_one {K : Type} [Fintype K] {f : K → ℝ}
    (nn : ∀ k, 0 ≤ f k) (tot : ∑ k, f k ≤ 1) {i j : K}
    (hi : 1 ≤ f i) (hj : 1 ≤ f j) : i = j := by
  by_contra ne
  have h := (add_le_sum (f := f) (fun k _ => nn k) (mem_univ i) (mem_univ j) ne).trans tot
  linarith

/-- For finite buyers and goods, every zero-one CAP1 allocation agrees
with an assignment on every nonempty bundle. -/
theorem recover (h : Fractional y) (bit : Binary y) :
    ∃ r : Assignment I G, ∀ i b, b ≠ ∅ → y (i,b) = certain r (i,b) := by
  classical
  let uses (x : G) (i : I) := ∃ b, y (i,b) = 1 ∧ x ∈ b
  let r : Assignment I G := fun x => if e : ∃ i, uses x i then some e.choose else none
  have same (x : G) {i j : I} (a : uses x i) (b : uses x j) : i = j := by
    let q (k : I) (c : Finset G) := if x ∈ c then y (k,c) else 0
    have nn (k : I) (c : Finset G) : 0 ≤ q k c := by
      unfold q
      split
      · exact h.nonneg _
      · exact le_rfl
    have used (k : I) (u : uses x k) : 1 ≤ ∑ c, q k c := by
      obtain ⟨c, hc, xc⟩ := u
      simpa only [q, xc, ite_true, hc] using
        (single_le_sum (f := q k) (fun c _ => nn k c) (mem_univ c))
    exact only_one (f := fun k => ∑ c, q k c) (fun k => sum_nonneg fun c _ => nn k c)
      (h.goods x) (used i a) (used j b)
  have gets (x : G) (i : I) : x ∈ held r i ↔ uses x i := by
    rw [mem_held]
    unfold r
    split <;> rename_i e
    · rw [Option.some.injEq]
      exact ⟨fun eq => eq ▸ e.choose_spec, fun u => same x e.choose_spec u⟩
    · exact iff_of_false (by simp) (fun u => e ⟨i,u⟩)
  have full (i : I) (b : Finset G) (one : y (i,b) = 1) : held r i = b := by
    ext x
    rw [gets]
    refine ⟨?_, fun xb => ⟨b,one,xb⟩⟩
    rintro ⟨c, hc, xc⟩
    have eq : c = b := only_one (f := fun d => y (i,d)) (fun d => h.nonneg _)
      (h.buyers i) hc.ge one.ge
    exact eq ▸ xc
  refine ⟨r, fun i b ne => ?_⟩
  by_cases eq : held r i = b
  · obtain ⟨x, xb⟩ := ne_empty_iff_nonempty.mp ne
    obtain ⟨c, hc, _⟩ := (gets x i).mp (eq.symm ▸ xb)
    have one : y (i,b) = 1 := ((full i c hc).symm.trans eq) ▸ hc
    simp [certain, eq, one]
  · have zero := (bit (i,b)).resolve_right (fun k => eq (full i b k))
    simp [certain, eq, zero]

/-- For finite buyers and goods with zero value for the empty bundle, any zero-one allocation
respecting the unit limits on buyers and goods has welfare at most that of the best whole
assignment. -/
theorem integer_le (empty : ∀ i, v i ∅ = 0) (h : Fractional y) (bit : Binary y) :
    LP.dot (worth v) y ≤ value held v univ := by
  obtain ⟨r, eq⟩ := recover h bit
  refine le_trans (le_of_eq ?_) (assignment_le held v univ r)
  rw [← certain_value]
  apply sum_congr rfl
  rintro ⟨i,b⟩ _
  by_cases ne : b = ∅
  · simp [ne, worth, empty]
  · rw [eq i b ne]

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, the
best zero-one CAP1 allocation with at most one bundle per buyer and one buyer per good attains
exactly the best whole-assignment welfare with unsold goods allowed. -/
theorem cap1_integer (empty : ∀ i, v i ∅ = 0) :
    IsGreatest {w | ∃ y, Fractional y ∧ Binary y ∧ LP.dot (worth v) y = w}
      (value held v univ) := by
  obtain ⟨r, hr⟩ := attains held v univ
  refine ⟨⟨certain r, certain_feasible r, ?_, (certain_value v r).trans hr.symm⟩, ?_⟩
  · intro k
    unfold certain
    split <;> simp
  · rintro _ ⟨y, h, bit, rfl⟩
    exact integer_le empty h bit

/-- For finitely many buyers and goods with real bundle values and zero value for nothing, the
best zero-one CAP2 sale of distinct blocks from one partition into nonempty bundles, at most one
per buyer, attains exactly the best whole-assignment welfare with unsold goods allowed. -/
theorem cap2_integer (empty : ∀ i, v i ∅ = 0) :
    IsGreatest {w | ∃ y z, Feasible y z ∧ Binary y ∧ Binary z ∧ LP.dot (worth v) y = w}
      (value held v univ) := by
  obtain ⟨r, hr⟩ := attains held v univ
  refine ⟨⟨_, _, lift_assignment r, sold_binary r, point_binary _, (sold_value empty r).trans hr.symm⟩,
    ?_⟩
  rintro _ ⟨y,z,h,bit,_,rfl⟩
  exact integer_le empty h.cap1 bit

end
end Vohra.Partitions
