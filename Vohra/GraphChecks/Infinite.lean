module

public import Vohra.GraphChecks.Reversed
public import Vohra.GraphChecks.Prices
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-! Pages 35–37. A single reachable sink may have no real lower bound
on walk costs in an infinite acyclic graph. In a strongly connected graph
the infimum can exist without being the length of any finite walk. -/

namespace Vohra.GraphChecks
open Network Quiver Finset
noncomputable section

namespace Unbounded

inductive Vertex | source | via (n : ℕ) | sink
open Vertex

inductive Arc : Vertex → Vertex → Type
  | start (n : ℕ) : Arc source (via n)
  | finish (n : ℕ) : Arc (via n) sink

instance : Quiver Vertex := ⟨Arc⟩

def size : Vertex → ℝ
  | via n => n
  | _ => 0

def w (i _ : Vertex) := -size i

def route (n : ℕ) : Path source sink :=
  .cons (.cons .nil (Arc.start n)) (Arc.finish n)

/-- A network with a source, a sink and one distinct intermediate vertex for every
nonnegative integer has countably infinitely many vertices. -/
theorem countably_infinite : Countable Vertex ∧ Infinite Vertex := by
  let enumerate : ℕ → Vertex
    | 0 => source
    | 1 => sink
    | n + 2 => via n
  have onto : Function.Surjective enumerate := by
    intro i
    cases i with
    | source => exact ⟨0,rfl⟩
    | sink => exact ⟨1,rfl⟩
    | via n => exact ⟨n+2,rfl⟩
  have injective : Function.Injective via := by intro m n e; cases e; rfl
  exact ⟨onto.countable, Infinite.of_injective via injective⟩

private def stage : Vertex → ℕ
  | source => 0
  | via _ => 1
  | sink => 2

private theorem forward {i j : Vertex} (e : i ⟶ j) : stage i < stage j := by
  cases e <;> simp [stage]

private theorem ordered {i j : Vertex} (p : Path i j) : stage i ≤ stage j := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (forward e).le

/-- In the network consisting solely of two-arc routes from a source through one
intermediate vertex per nonnegative integer to a sink, every closed directed walk has
length zero. -/
theorem acyclic (i : Vertex) (p : Path i i) : p.length = 0 := by
  cases p with
  | nil => rfl
  | cons q e => exact ((forward e).not_ge (ordered q)).elim

/-- If the only arcs go from the source to each nonnegative integer n at cost zero and from
n to the sink at cost −n, any finite selection of the price-rise bounds given by these
costs admits real vertex prices. -/
theorem finite_prices (D : Finset (Vertex × Vertex)) :
    ∃ u : Vertex → ℝ, ∀ ⦃i j⦄, (i,j) ∈ D → (i ⟶ j) → u j - u i ≤ w i j := by
  let B := ∑ e ∈ D, size e.1
  let u : Vertex → ℝ
    | sink => -B
    | _ => 0
  have nn (i : Vertex) : 0 ≤ size i := by cases i <;> simp [size]
  refine ⟨u, ?_⟩
  intro i j h e
  have le : size i ≤ B := single_le_sum (f := fun e => size e.1) (fun _ _ => nn _) h
  cases e <;> simp [u,w,size] at le ⊢
  exact le

/-- If the only arcs go from the source to each nonnegative integer n at cost zero and from
n to the sink at cost −n, then for every real bound there is a simple source-to-sink path
costing less than that bound. -/
theorem arbitrarily_low (b : ℝ) :
    ∃ p : Path source sink, p.vertices.Nodup ∧ cost w p < b := by
  obtain ⟨n,h⟩ := exists_nat_gt (-b)
  refine ⟨route n, by simp [route], ?_⟩
  simp [route, w, size]
  linarith

/-- With only arcs from a source to each nonnegative integer n at cost zero and from n to a
sink at cost −n, the source reaches all vertices and no cycle costs less than zero, yet
walk costs to the sink have no real infimum, the price-rise upper bounds are infeasible and
negating costs gives infeasible lower bounds despite no positive cycle. -/
theorem failure :
    (∀ i, Nonempty (Path source i)) ∧ NoNegative w ∧
    (¬∃ b, IsGLB (lengths w source sink) b) ∧ (¬∃ u, Potential w u) ∧
    NoPositive (-w) ∧ (¬∃ u, Lower (-w) u) := by
  have safe : NoNegative w := by
    intro i p
    have eq := (Path.length_eq_zero_iff p).mp (acyclic i p)
    simp [eq]
  have low : ¬BddBelow (lengths w source sink) := by
    rintro ⟨b,hb⟩
    obtain ⟨p,_,lt⟩ := arbitrarily_low b
    exact lt.not_ge (hb (show cost w p ∈ lengths w source sink from ⟨p,rfl⟩))
  have no : ¬∃ u, Potential w u := by
    rintro ⟨u,hu⟩
    exact low (lower_bound hu source sink)
  refine ⟨?_, safe, ?_, no, by simpa [noPositive_iff] using safe, ?_⟩
  · intro i
    cases i with
    | source => exact ⟨.nil⟩
    | via n => exact ⟨.cons .nil (Arc.start n)⟩
    | sink => exact ⟨route 0⟩
  · rintro ⟨b,hb⟩
    exact low ⟨b,hb.1⟩
  · simpa [lower_exists] using no

end Unbounded

namespace Unattained

inductive Vertex | source | via (x : ℝ) | sink | back
open Vertex

inductive Arc : Vertex → Vertex → Type
  | start (x : ℝ) : Arc source (via x)
  | finish (x : ℝ) : Arc (via x) sink
  | return₁ : Arc sink back
  | return₂ : Arc back source

instance : Quiver Vertex := ⟨Arc⟩

def positive (x : ℝ) := if 0 < x then x else 1

def w : Vertex → Vertex → ℝ
  | source, via x => positive x
  | via x, sink => positive x
  | _, _ => 1

def route (x : ℝ) : Path source sink :=
  .cons (.cons .nil (Arc.start x)) (Arc.finish x)

def out : (v : Vertex) → Path source v
  | source => .nil
  | via x => .cons .nil (Arc.start x)
  | sink => route 1
  | back => .cons (route 1) Arc.return₁

def home : (v : Vertex) → Path v source
  | source => .nil
  | via x => .cons (.cons (.cons .nil (Arc.finish x)) Arc.return₁) Arc.return₂
  | sink => .cons (.cons .nil Arc.return₁) Arc.return₂
  | back => .cons .nil Arc.return₂

theorem connected : Connected Vertex := fun i j => ⟨(home i).comp (out j)⟩

theorem positive_arcs {i j : Vertex} (e : i ⟶ j) : 0 < w i j := by
  cases e <;> simp [w, positive] <;> split <;> simp_all

theorem zero_prices : Potential w (fun _ => 0) := by
  intro i j e
  exact (sub_self (0:ℝ)).trans_le (positive_arcs e).le

theorem positive_routes (p : Path source sink) : 0 < cost w p := by
  cases p with
  | cons q e =>
    have h : 0 ≤ cost w q := by simpa using zero_prices.bound q
    rw [cost_cons]
    exact add_pos_of_nonneg_of_pos h (positive_arcs e)

/-- In the directed graph with a two-arc route via each real x costing x per step for
positive x and one otherwise, plus two unit-cost return arcs, every positive tolerance
exceeds the cost of some simple source-to-sink path of positive cost. -/
theorem cheap (ε : ℝ) (he : 0 < ε) :
    ∃ p : Path source sink, p.vertices.Nodup ∧ 0 < cost w p ∧ cost w p < ε := by
  have pos : 0 < ε/4 := by linarith
  refine ⟨route (ε/4), by simp [route], positive_routes _, ?_⟩
  simp [route,w,positive,pos]
  linarith

/-- With only two-arc routes via each real x costing x per step for positive x and one
otherwise and a two-arc return costing one per step, the graph is uncountable and strongly
connected, all arc costs are positive, and the unattained infimum of source-to-sink walk
costs is zero, the greatest sink price with the source at zero and price rises bounded by
arc costs. -/
theorem no_shortest :
    Uncountable Vertex ∧ Connected Vertex ∧ (∀ i j : Vertex, (i ⟶ j) → 0 < w i j) ∧
    ¬Nonempty (sink ⟶ source) ∧ NoNegative w ∧
    IsGLB (lengths w source sink) 0 ∧ IsGreatest (prices w source sink) 0 ∧
    (¬∃ p : Path source sink, ∀ q : Path source sink, cost w p ≤ cost w q) := by
  have inf : IsGLB (lengths w source sink) 0 := by
    constructor
    · rintro _ ⟨p,rfl⟩
      exact (positive_routes p).le
    · intro ε hε
      by_contra! h
      obtain ⟨p,_,_,hp⟩ := cheap ε h
      exact hp.not_ge (hε (show cost w p ∈ lengths w source sink from ⟨p,rfl⟩))
  have hu : Function.Injective via := by intro x y h; cases h; rfl
  have missing : ¬Nonempty (sink ⟶ source) := by rintro ⟨e⟩; cases e
  refine ⟨hu.uncountable, connected, fun _ _ e => positive_arcs e,
    missing, zero_prices.noNegative, inf, ?_, ?_⟩
  · have eq : dist w source sink = 0 := inf.sInf_eq
    exact eq ▸ greatest_price ⟨_,zero_prices⟩ (connected source sink)
  · rintro ⟨p,best⟩
    obtain ⟨q,_,_,hq⟩ := cheap _ (positive_routes p)
    exact hq.not_ge (best q)

end Unattained
end
end Vohra.GraphChecks
