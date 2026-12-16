module

public import Vohra.Ascending.Step

@[expose] public section

/-! Theorem 5.4.3. We allow any choices of minimally undersupplied
coalitions. A policy can further select among them, as in Theorem 5.4.4. -/

namespace Vohra.Ascending
open Finset Efficiency.Packages
noncomputable section

abbrev Policy (I B : Type) := (I → B → ℝ) → Finset I → Prop

variable {I A B : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [DecidableEq I] [DecidableEq B]

inductive Path (m : A → I → B) (e : B) (v : I → B → ℝ) (rule : Policy I B)
    (start : I → B → ℝ) : ℕ → (I → B → ℝ) → Prop
  | refl : Path m e v rule start 0 start
  | step {n p K} : Path m e v rule start n p → MinimalShortage m e v p K → rule p K →
      Path m e v rule start (n + 1) (adjust v p K)

def Finished (m : A → I → B) (e : B) (v : I → B → ℝ) (rule : Policy I B)
    (p : I → B → ℝ) (a : A) :=
  (∃ n, Path m e v rule 0 n p) ∧ Clears m v p a

def CanChoose (m : A → I → B) (e : B) (v : I → B → ℝ) (rule : Policy I B) :=
  ∀ p, Prices e v p → Overdemand m e v p → ∃ K, MinimalShortage m e v p K ∧ rule p K

def unrestricted : Policy I B := fun _ _ => True

variable {m : A → I → B} {e : B} {v p q r : I → B → ℝ} {a : A} {n t : ℕ}
  {rule : Policy I B}

omit [DecidableEq B] in
theorem unrestricted_choice : CanChoose m e v unrestricted := by
  intro p _ h
  obtain ⟨K, hK⟩ := h.minimal
  exact ⟨K, hK, trivial⟩

theorem Path.trans (h : Path m e v rule p n q) (j : Path m e v rule q t r) :
    Path m e v rule p (n+t) r := by
  induction j with
  | refl => exact h
  | step _ u chosen ih => exact ih.step u chosen

/-- Every sequence of minimal-shortage adjustments raises prices weakly. -/
theorem Path.mono (h : Path m e v rule p n q) : p ≤ q := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => exact ih.trans (ascending _ _ _)

/-- Starting with nonnegative integral prices supported on demand,
minimal-shortage adjustments preserve these properties and a free empty
bundle on a normalized nonnegative integer market. -/
theorem Path.prices (env : Market m e v) (hp : Prices e v p) (h : Path m e v rule p n q) :
    Prices e v q := by
  induction h with
  | refl => exact hp
  | step _ u _ ih => exact ih.advance env.values env.integer u.active

/-- Over any number of rounds at integral prices and values, each
bidder keeps every initially demanded bundle in their demand set. -/
theorem Path.demand (env : Market m e v) (hp : Prices e v p) (h : Path m e v rule p n q)
    (i : I) : Ascending.demand v p i ⊆ Ascending.demand v q i := by
  induction h with
  | refl => exact Subset.refl _
  | step path _ _ ih => exact ih.trans (demand_mono env.integer (path.prices env hp).integer _ i)

/-- (Theorem 5.4.3) In a finite bundle market with at least one assignment, freedom to discard
any buyer’s bundle and nonnegative integer values (zero for nothing), unit raises from zero on
every demanded bundle of a minimally undersupplied group keep the overdemand problem feasible
and leave a shortage exactly while no revenue maximizer gives everyone a best bundle by value
minus price. -/
theorem overdemand_until (env : Market m e v) (h : Path m e v rule 0 n p) :
    (∃ y δ z, OD m e v p y δ z) ∧
    (Overdemand m e v p ↔ ¬∃ a, Clears m v p a) ∧
    (Overdemand m e v p ↔ ∃ K, MinimalShortage m e v p K) := by
  have hp := h.prices env (initial _ _)
  have ok := hp.compatible env.discard
  exact ⟨od_iff.mpr ok, ⟨fun od => mt (canServe_active env.values hp.normal).mpr od.2,
    fun no => ⟨ok, mt (canServe_active env.values hp.normal).mp no⟩⟩,
    ⟨Overdemand.minimal, fun ⟨_, short⟩ => short.overdemand ok⟩⟩

theorem Path.total (env : Market m e v) (hp : Prices e v p) (h : Path m e v rule p n q) :
    bound m v q + n = bound m v p := by
  induction h with
  | refl => simp
  | step path short _ ih =>
    rw [progress env (path.prices env hp) short, Nat.cast_add, Nat.cast_one]
    linarith

/-- All adjustment sequences from normalized integral prices supported
on demand have length bounded by the initial gap in the DP3 objective. -/
theorem Path.length (env : Market m e v) (hp : Prices e v p) (h : Path m e v rule p n q) :
    (n : ℝ) ≤ bound m v p - value m v univ := by
  linarith [weak m env.values (h.prices env hp).normal, h.total env hp]

/-- Every unfinished path can continue to an efficient terminal
assignment under any policy that permits some minimal shortage at each step. -/
theorem complete (env : Market m e v) (choice : CanChoose m e v rule) (hp : Prices e v p) :
    ∃ t q a, Path m e v rule p t q ∧ Clears m v q a ∧
      (t : ℝ) = bound m v p - value m v univ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (bound m v p - value m v univ)
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [weak m env.values hp.normal]
  | succ n ih =>
    by_cases stop : ∃ a, Clears m v p a
    · obtain ⟨a, ha⟩ := stop
      refine ⟨0, p, a, .refl, ha, ?_⟩
      rw [(clears_iff env.values hp.normal).mp ⟨a, ha⟩, sub_self, Nat.cast_zero]
    have od : Overdemand m e v p :=
      ⟨hp.compatible env.discard, mt (canServe_active env.values hp.normal).mp stop⟩
    obtain ⟨K, hK, sel⟩ := choice _ hp od
    have eq := progress env hp hK
    have hl : bound m v (adjust v p K) - value m v univ < n := by
      rw [Nat.cast_succ] at hn
      linarith
    obtain ⟨t, q, a, path, done, len⟩ :=
      ih (hp.advance env.values env.integer hK.active) hl
    have first : Path m e v rule p 1 (adjust v p K) := Path.refl.step hK sel
    refine ⟨1+t, q, a, first.trans path, done, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem Finished.prices (env : Market m e v) (h : Finished m e v rule p a) :
    Prices e v p := by
  obtain ⟨n, path⟩ := h.1
  exact path.prices env (initial _ _)

/-- In a finite bundle market with at least one assignment, freedom to discard any buyer’s
bundle and nonnegative integer values (zero for nothing), every run clearing after unit raises
from zero on every demanded bundle of a minimally undersupplied group maximizes welfare and
minimizes maximum receipts plus buyers’ best net payoffs. -/
theorem Finished.optimal (env : Market m e v) (h : Finished m e v rule p a) :
    value m v univ = ∑ i, v i (m a i) ∧ Optimal m v (surplus v p) (revenue m p) p :=
  h.2.optimal env.values (h.prices env).normal

/-- (Theorem 5.4.3) In a finite bundle market with at least one assignment, freedom to discard
any buyer’s bundle and nonnegative integer values (zero for nothing), if a rule always permits
unit raises from zero on every demanded bundle of a minimally undersupplied group whenever
needed, clearing is efficient and the number of rounds equals the sum of individual maximum
values minus maximum total welfare. -/
theorem termination (env : Market m e v) (choice : CanChoose m e v rule) :
    ∃ n p a, Path m e v rule 0 n p ∧ Clears m v p a ∧
      value m v univ = ∑ i, v i (m a i) ∧
      (n : ℝ) = (∑ i, surplus v 0 i) - value m v univ ∧
      ∀ t q, Path m e v rule 0 t q → t ≤ n ∧ (t = n ↔ ∃ z, Clears m v q z) := by
  obtain ⟨n, p, a, h, done, len⟩ := complete env choice (initial _ _)
  have zero : revenue m 0 = 0 := by
    obtain ⟨z, hz⟩ := attains m (0 : I → B → ℝ) univ
    simpa [revenue] using hz
  refine ⟨n, p, a, h, done, (done.optimal env.values (h.prices env (initial _ _)).normal).1,
    by simpa [bound, zero] using len, ?_⟩
  intro t q path
  have hp := path.prices env (initial _ _)
  have eq := path.total env (initial _ _)
  have le : (t : ℝ) ≤ n := (path.length env (initial _ _)).trans_eq len.symm
  refine ⟨by exact_mod_cast le, ?_⟩
  rw [clears_iff env.values hp.normal, ← Nat.cast_inj (R := ℝ)]
  constructor <;> intro k <;> linarith

end
end Vohra.Ascending
