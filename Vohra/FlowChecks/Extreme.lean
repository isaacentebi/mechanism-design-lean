module

public import Vohra.Network.Duality
public import Vohra.FlowChecks.Cycles

@[expose] public section

/-! Page 33. A simple path supports no nonzero signed circulation. -/

namespace Vohra.Network.Flow
open Quiver Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s t : V} {x : Flow V}

section
attribute [local instance] complete
variable {E : V → V → Prop}

private theorem circulation_on_path (p : Route s t) (hn : p.vertices.Nodup)
    (hb : balance x = 0) (hs : ∀ i j, incidence p i j = 0 → x i j = 0) : x = 0 := by
  induction p with
  | nil => exact funext fun i => funext fun j => hs i j (by simp)
  | @cons a b p e ih =>
    rw [Path.vertices_cons, List.nodup_concat] at hn
    have hba : b ≠ a := by rintro rfl; exact hn.1 p.end_mem_vertices
    have hin (i : V) (hi : i ≠ a) : x i b = 0 :=
      hs i b (by simp [inc_zero_of_notMem p i b hn.1, pulse, hi])
    have hdrop : b ∉ p.vertices.dropLast := fun h => hn.1 (List.dropLast_subset _ h)
    have hout (j : V) : x b j = 0 :=
      hs b j (by simp [no_departure p b j hdrop, pulse, hba])
    have hlast : x a b = 0 := by
      have h := congrFun hb b
      rw [balance, sum_eq_single a (fun i _ hi => hin i hi) (by simp)] at h
      simpa [hout] using h
    apply ih hn.2
    intro i j hij
    by_cases h : i = a ∧ j = b
    · rwa [h.1, h.2]
    exact hs i j (by simp [pulse, hij, h])

/-- In a finite directed network with no capacity limits, sending one unit along any path
of allowed arcs with no repeated vertex and zero elsewhere gives an extreme point of the
nonnegative real flows with those endpoint balances. -/
theorem path_extreme (p : Route s t) (hn : p.vertices.Nodup)
    (hE : ∀ i j, ¬ E i j → incidence p i j = 0) :
    incidence p ∈ (unitPoly E s t).extremePoints ℝ := by
  refine ⟨⟨fun i j => inc_nn p i j, balance_inc p, hE⟩, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, _, h⟩
  apply sub_eq_zero.mp
  apply circulation_on_path p hn (by rw [balance_sub, hy.2.1, balance_inc, sub_self])
  intro i j hij
  have he : a * y i j + b * z i j = 0 := (congrFun (congrFun h i) j).trans hij
  have hzero := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hy.1 i j))
    (mul_nonneg hb.le (hz.1 i j))).mp he
  simp [hij, (mul_eq_zero.mp hzero.1).resolve_left ha.ne']

/-- In a finite directed network with no capacity limits and distinct source and sink, a
flow is an extreme point of the nonnegative real unit flows exactly when it sends one unit
along a simple source-to-sink path of allowed arcs and zero elsewhere. -/
theorem extreme_iff_path (hst : s ≠ t) :
    x ∈ (unitPoly E s t).extremePoints ℝ ↔
      ∃ p : Route s t, p.vertices.Nodup ∧ (∀ i j, ¬ E i j → incidence p i j = 0) ∧
        x = incidence p := by
  constructor
  · intro he
    obtain ⟨p, hn, rfl⟩ := extreme_path hst he
    exact ⟨p, hn, he.1.2.2, rfl⟩
  · rintro ⟨p, hn, hE, rfl⟩
    exact path_extreme p hn hE

end

variable [Quiver.{0} V]

omit [Fintype V] [DecidableEq V] in
private theorem vertices_forget (p : Path s t) :
    @Path.vertices V (complete V) s t (forget p) = p.vertices := by
  induction p with
  | nil => rfl
  | @cons a b p _ ih => exact congrArg (fun vs : List V => vs.concat b) ih

omit [Fintype V] in
private theorem lift_route (p : Route s t)
    (hE : ∀ i j, ¬ arcs V i j → incidence p i j = 0) :
    ∃ q : Path s t, forget q = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b p e ih =>
    have hab : arcs V a b := by
      by_contra hn
      exact (last_pos p e).ne' (hE a b hn)
    obtain ⟨f⟩ := hab
    obtain ⟨q, rfl⟩ := ih (fun i j he => by
      have hn : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact he ⟨f⟩
      simpa [pulse, hn] using hE i j he)
    exact ⟨q.cons f, rfl⟩

/-- In a finite directed graph without capacity limits, sending one unit along any directed
path with no repeated vertices and zero elsewhere gives an extreme point of the nonnegative
real flows with those endpoint balances. -/
theorem simple_path_extreme (p : Path s t) (hn : p.vertices.Nodup) :
    incidence (forget p) ∈ (unitPoly (arcs V) s t).extremePoints ℝ :=
  path_extreme _ (by rw [vertices_forget]; exact hn) (forget_zero p)

/-- For distinct endpoints in a finite directed graph without capacity limits, a
nonnegative real unit flow is extreme exactly when it sends one unit along a directed path
with no repeated vertex and zero on all other arcs. -/
theorem extreme_iff_simple_path (hst : s ≠ t) :
    x ∈ (unitPoly (arcs V) s t).extremePoints ℝ ↔
      ∃ p : Path s t, p.vertices.Nodup ∧ x = incidence (forget p) := by
  constructor
  · intro he
    obtain ⟨p, hn, hE, rfl⟩ := (extreme_iff_path hst).mp he
    obtain ⟨q, rfl⟩ := lift_route p hE
    exact ⟨q, by rwa [vertices_forget] at hn, rfl⟩
  · rintro ⟨p, hn, rfl⟩
    exact simple_path_extreme p hn

end Vohra.Network.Flow
