module

public import Vohra.Regret.Basic

@[expose] public section

/-! Chapters 3–4. A closed formula for the least possible largest deviation.
Adding e to the price bound of every edge adds k e to a k-edge walk.
The first n rows suffice precisely when the last row cannot improve them. -/

namespace Vohra.Regret
open IC Checker Finset
variable {n : ℕ}

abbrev Layers (n : ℕ) := Fin (n+1) → Fin n → ℚ

def Exact (U : Input n) (D : Layers n) : Prop :=
  ∀ k i, D k i = cost U k.val i

def slope (D : Layers n) (i k : Fin n) : ℚ :=
  (D k.castSucc i - D (Fin.last n) i) / ((n:ℚ) - k.val)

def target [NeZero n] (D : Layers n) : ℚ :=
  univ.sup' univ_nonempty fun i => univ.inf' ⟨i,mem_univ i⟩ (slope D i)

def charge (D : Layers n) (e : ℚ) (i : Fin n) : ℚ :=
  univ.inf' ⟨i,mem_univ i⟩ fun k : Fin n => D k.castSucc i + k.val * e

def Stable (U : Input n) (e : ℝ) : Prop :=
  ∀ i, ∃ k : Fin n, adjusted U e k.val i ≤ adjusted U e n i

variable {U : Input n} {D : Layers n}

theorem slope_le (hd : Exact U D) (i k : Fin n) (e : ℝ) :
    (slope D i k : ℝ) ≤ e ↔ adjusted U e k.val i ≤ adjusted U e n i := by
  have pos : 0 < (n : ℝ) - k.val := sub_pos.mpr (by exact_mod_cast k.isLt)
  unfold slope
  rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,hd,hd,
    Fin.val_castSucc,Fin.val_last,div_le_iff₀ pos]
  unfold adjusted
  constructor <;> intro h <;> linarith

theorem target_le [NeZero n] (hd : Exact U D) (e : ℝ) :
    (target D : ℝ) ≤ e ↔ Stable U e := by
  let m (i : Fin n) := univ.inf' ⟨i,mem_univ i⟩ (slope D i)
  constructor
  · intro h i
    obtain ⟨k,_,he⟩ := exists_mem_eq_inf' (s := univ) ⟨i,mem_univ i⟩ (slope D i)
    have hi : m i ≤ target D := le_sup' m (mem_univ i)
    rw [show m i = slope D i k from he] at hi
    exact ⟨k,(slope_le hd i k e).mp (((Rat.cast_le (K := ℝ)).mpr hi).trans h)⟩
  intro h
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty m
  obtain ⟨k,hk⟩ := h i
  have le : m i ≤ slope D i k := inf'_le _ (mem_univ k)
  rw [show target D = m i from hi]
  exact ((Rat.cast_le (K := ℝ)).mpr le).trans ((slope_le hd i k e).mpr hk)

theorem charge_le (hd : Exact U D) (e : ℚ) (i k : Fin n) :
    (charge D e i : ℝ) ≤ adjusted U e k.val i := by
  have ho : charge D e i ≤ D k.castSucc i + k.val * e :=
    inf'_le (fun k : Fin n => D k.castSucc i + k.val * e) (mem_univ k)
  rw [hd] at ho
  simpa only [Fin.val_castSucc,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,adjusted] using
    (Rat.cast_le (K := ℝ)).mpr ho

theorem charge_eq (hd : Exact U D) (e : ℚ) (i : Fin n) :
    ∃ k : Fin n, (charge D e i : ℝ) = adjusted U e k.val i := by
  obtain ⟨k,_,he⟩ := exists_mem_eq_inf' (s := univ) ⟨i,mem_univ i⟩
    (fun k : Fin n => D k.castSucc i + k.val * e)
  exact ⟨k,by rw [show charge D e i = _ from he,hd,Fin.val_castSucc,
    Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]; rfl⟩

end Vohra.Regret
