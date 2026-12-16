module

public import Vohra.Voluntary.Revenue
public import Vohra.Efficiency.Groves

@[expose] public section

/-! Sections 4.2 and 5.1. A direct rule on the full product of finite
report spaces. The declared outcomes are exactly the feasible options. -/

namespace Vohra.Profiles
open Function
variable {m n k : ℕ}

abbrev Profile (m n : ℕ) := Fin m → Fin n
abbrev Charges (m n : ℕ) := Fin m → Profile m n → ℚ
abbrev Values (m n k : ℕ) := Fin m → Fin n → Fin k → ℚ

structure Market (m n k : ℕ) where
  value : Values m n k
  give : Profile m n → Fin k

def profiles : (m n : ℕ) → List (Profile m n)
  | 0, _ => [Fin.elim0]
  | m + 1, n => (List.finRange n).flatMap fun t =>
      (profiles m n).map (fun r => Fin.cons t r)

/-- For any finite number of agents sharing a finite report set, the enumeration includes
every possible report profile. -/
@[simp] theorem mem_profiles (r : Profile m n) : r ∈ profiles m n := by
  induction m with
  | zero =>
    rw [profiles, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    rw [profiles,List.mem_flatMap]
    exact ⟨r 0,List.mem_finRange _,List.mem_map.mpr ⟨Fin.tail r,ih _,Fin.cons_self_tail r⟩⟩

noncomputable def Market.realValue (M : Market m n k) (i : Fin m) (t : Fin n) (a : Fin k) : ℝ :=
  M.value i t a

noncomputable def realCharges (p : Charges m n) (i : Fin m) (r : Profile m n) : ℝ := p i r

def Participates (M : Market m n k) (p : Fin m → Profile m n → ℝ) : Prop :=
  ∀ i r, 0 ≤ M.realValue i (r i) (M.give r) - p i r

def Market.input (M : Market m n k) (i : Fin m) (r : Profile m n) : Checker.Input n :=
  IC.table (M.value i) (fun s => M.give (update r i s))

def schedule (p : Charges m n) (i : Fin m) (r : Profile m n) (s : Fin n) : ℚ :=
  p i (update r i s)

theorem Market.real_input (M : Market m n k) (i : Fin m) (r : Profile m n) :
    Checker.realTable (M.input i r) = IC.slice M.realValue M.give i r := rfl

@[simp] theorem Market.input_update (M : Market m n k) (i : Fin m) (r : Profile m n) (s : Fin n) :
    M.input i (update r i s) = M.input i r := by
  simp [input]

end Vohra.Profiles
