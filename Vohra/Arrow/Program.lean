module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Chapter 2. Each admissible profile supplies one ballot per voter with a given
strict ranking. Only variables for coalitions realized by ballots are used.
The three coalitions from a profile encode the six cells of Figure 2.1. -/

namespace Vohra.Arrow

structure Ranking (A : Type) where
  pref : A → A → Prop
  irrefl : ∀ a, ¬pref a a
  trans : ∀ {a b c}, pref a b → pref b c → pref a c
  total : ∀ {a b}, a ≠ b → pref a b ∨ pref b a

variable {A R I : Type} {x y z : A}

theorem Ranking.asymm (r : Ranking A) (h : r.pref x y) : ¬r.pref y x :=
  fun k => r.irrefl x (r.trans h k)

theorem Ranking.reverse (r : Ranking A) (h : x ≠ y) : r.pref y x ↔ ¬ r.pref x y :=
  ⟨fun k => r.asymm k, (r.total h).resolve_left⟩

@[ext] theorem Ranking.ext {r s : Ranking A} (h : ∀ a b, r.pref a b ↔ s.pref a b) : r = s := by
  have he : r.pref = s.pref := funext fun a => funext fun b => propext (h a b)
  cases r
  cases s
  congr

def votes (b : R → Ranking A) (P : I → R) (x y : A) := {i | (b (P i)).pref x y}

theorem votes_reverse (b : R → Ranking A) (P : I → R) (h : x ≠ y) :
    votes b P y x = (votes b P x y)ᶜ := Set.ext fun i => (b (P i)).reverse h

abbrev Decisions (I A : Type) := A → A → Set I → ℕ

namespace Domain

structure Arrovian (b : R → I → Ranking A) (F : R → Ranking A) : Prop where
  unanimous : ∀ (P : R) (x y : A), x ≠ y → (∀ i, (b P i).pref x y) → (F P).pref x y
  independent : ∀ P Q x y, votes id (b P) x y = votes id (b Q) x y → ((F P).pref x y ↔ (F Q).pref x y)

/-- The integer constraints on all realizable coalitions. The opposite-pair equation
forces both entries to be 0 or 1. Each profile groups the voters into six orders
on a triple, exactly the allowed partitions in (2.3). -/
structure IP (b : R → I → Ranking A) (d : Decisions I A) : Prop where
  unanimous : ∀ (P : R) x y, x ≠ y → (∀ i, (b P i).pref x y) →
    d x y (votes id (b P) x y) = 1
  complement : ∀ (P : R) x y, x ≠ y →
    d x y (votes id (b P) x y) + d y x (votes id (b P) y x) = 1
  triangle : ∀ (P : R) x y z, x ≠ y → y ≠ z → x ≠ z →
    d x y (votes id (b P) x y) + d y z (votes id (b P) y z) + d z x (votes id (b P) z x) ≤ 2

def Represents (b : R → I → Ranking A) (d : Decisions I A) (F : R → Ranking A) : Prop :=
  ∀ P x y, x ≠ y → ((F P).pref x y ↔ d x y (votes id (b P) x y) = 1)

variable {b : R → I → Ranking A} {d : Decisions I A} {F : R → Ranking A}

open Classical in
noncomputable def encode (b : R → I → Ranking A) (F : R → Ranking A) :
    Decisions I A :=
  fun x y S => if ∃ P, votes id (b P) x y = S ∧ (F P).pref x y then 1 else 0

theorem encode_eq (h : Arrovian b F) (P : R) (x y : A) [Decidable ((F P).pref x y)] :
    encode b F x y (votes id (b P) x y) = if (F P).pref x y then 1 else 0 := by
  classical
  by_cases k : (F P).pref x y
  · rw [ite_eq_left k, encode, ite_eq_left ⟨P, rfl, k⟩]
  · rw [ite_eq_right k, encode, ite_eq_right]
    rintro ⟨Q, e, a⟩
    exact k ((h.independent Q P x y e).mp a)

/-- On any set of strict voter profiles, a strict social ranking that respects unanimity and
uses only each pair’s own votes yields a 0–1 table indexed by the pair and its exact
supporters that reproduces every comparison, picks one side per pair and rules out cycles of
three. -/
theorem Arrovian.toIP (h : Arrovian b F) : IP b (encode b F) ∧ Represents b (encode b F) F := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro P x y e a
    simp [encode_eq h, h.unanimous P x y e a]
  · intro P x y e
    simp only [encode_eq h, (F P).reverse e]
    split <;> simp_all
  · intro P x y z _ _ _
    simp only [encode_eq h]
    by_cases hxy : (F P).pref x y
    · by_cases hyz : (F P).pref y z
      · simp [hxy, hyz, (F P).asymm ((F P).trans hxy hyz)]
      · simp only [ite_eq_left hxy, ite_eq_right hyz]
        split <;> decide
    · simp only [ite_eq_right hxy]
      split <;> split <;> decide
  · intro P x y _
    simp [encode_eq h]

def IP.rule (h : IP b d) (P : R) : Ranking A where
  pref x y := x ≠ y ∧ d x y (votes id (b P) x y) = 1
  irrefl _ k := k.1 rfl
  total := by
    intro x y e
    have := h.complement P x y e
    by_cases k : d x y (votes id (b P) x y) = 1
    · exact .inl ⟨e, k⟩
    · exact .inr ⟨e.symm, by omega⟩
  trans := by
    rintro x y z ⟨e, a⟩ ⟨f, c⟩
    have g : x ≠ z := by
      rintro rfl
      have := h.complement P x y e
      omega
    have := h.triangle P x y z e f g
    have := h.complement P x z g
    exact ⟨g, by omega⟩

/-- On any set of strict voter profiles, a table of nonnegative integers indexed by pair and
exact supporters that respects unanimity, picks exactly one side per pair and rules out
three-way cycles on each allowed profile defines a strict social ranking using only each
pair’s own votes. -/
theorem IP.toArrovian (h : IP b d) : Arrovian b h.rule ∧ Represents b d h.rule := by
  refine ⟨⟨fun P x y e a => ⟨e, h.unanimous P x y e a⟩, ?_⟩, ?_⟩
  · intro P Q x y e
    simp only [IP.rule, e]
  · intro P x y e
    exact ⟨And.right, fun a => ⟨e, a⟩⟩

/-- On any set of strict voter profiles, including linked ballots, a strict social ranking
respects unanimity and uses only each pair’s own votes exactly when a 0–1 table by pair and
exact supporters reproduces it and respects unanimity, picks one side per pair and avoids
three-way cycles on each allowed profile (2.1.5). -/
theorem program_iff : Arrovian b F ↔ ∃ d, IP b d ∧ Represents b d F := by
  refine ⟨fun h => ⟨_, h.toIP⟩, ?_⟩
  rintro ⟨d, h, k⟩
  have e : F = h.rule := by
    funext P
    apply Ranking.ext
    intro x y
    by_cases a : x = y
    · subst y
      simp [(F P).irrefl, (h.rule P).irrefl]
    · exact (k P x y a).trans (h.toArrovian.2 P x y a).symm
  exact e.symm ▸ h.toArrovian.1

end Domain

def joint (b : R → Ranking A) (P : I → R) : I → Ranking A := fun i => b (P i)

@[simp] theorem joint_id (P : I → Ranking A) : joint id P = P := rfl

abbrev Arrovian (b : R → Ranking A) (F : (I → R) → Ranking A) :=
  Domain.Arrovian (joint b) F

abbrev IP (b : R → Ranking A) (d : Decisions I A) := Domain.IP (joint b) d

abbrev Represents (b : R → Ranking A) (d : Decisions I A) (F : (I → R) → Ranking A) :=
  Domain.Represents (joint b) d F

variable {b : R → Ranking A} {d : Decisions I A} {F : (I → R) → Ranking A}

/-- When voters may freely combine strict ballots from one common set, a strict social ranking
respects unanimity and uses only each pair’s own votes exactly when a 0–1 table by pair and
exact supporters represents it and respects unanimity, picks one side per pair and avoids
three-way cycles on all allowed profiles (2.1.3). -/
theorem program_iff : Arrovian b F ↔ ∃ d, IP b d ∧ Represents b d F :=
  Domain.program_iff

end Vohra.Arrow
