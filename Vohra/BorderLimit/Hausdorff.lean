module

public import Vohra.BorderLimit.L1

@[expose] public section

/-! Page 134. Give the inclusion and limit their meaning in one common
metric space. The second version allows different densities and interim
schedules, using the maximum over the bidders' L¹ distances. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Filter
open Vohra.Continuous (Law)
open scoped Topology
noncomputable section

section Common

variable (F : Law 0 1) (m : ℕ)

/-- The book's continuous monotone Border region in L¹. -/
def Q := rep F '' common F m

/-- The finite monotone Border polytope embedded in the same L¹ space. -/
def Qgrid (n : ℕ) := (fun a => rep F (embed a)) '' commonGrid F m n

variable [NeZero m] (hf : F.Positive)
include hf

/-- For at least one bidder and a common density positive almost everywhere on the unit interval, the embedded finite monotone Border polytope lies in the continuous region. -/
theorem Qgrid_subset (n : ℕ) : Qgrid F m n ⊆ Q F m := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨embed a,common_embed F m hf ha,rfl⟩

/-- For at least one bidder and a common unit-interval density positive almost everywhere, every feasible monotone L¹ schedule has a feasible grid approximation within half the largest bin mass. -/
theorem Q_approx (n : ℕ) (x : Point F) (hx : x ∈ Q F m) :
    ∃ y ∈ Qgrid F m n, dist x y ≤ largest F n / 2 := by
  obtain ⟨A,hA,rfl⟩ := hx
  exact ⟨_,⟨_,common_average F m hf hA n,rfl⟩,dist_average F hf hA.1 n⟩

/-- For at least one bidder and a common unit-interval density positive almost everywhere, the Hausdorff distance in L¹ between the continuous and grid regions is at most half the largest bin mass. -/
theorem hausdorff_le (n : ℕ) :
    Metric.hausdorffDist (Q F m) (Qgrid F m n) ≤ largest F n / 2 := by
  have hn := div_nonneg (largest_nonneg F n) zero_le_two
  exact Metric.hausdorffDist_le_of_mem_dist hn (Q_approx F m hf n)
    (fun x hx => ⟨x,Qgrid_subset F m hf n hx,(dist_self x).trans_le hn⟩)

/-- With a positive number of independent bidders and a common density positive almost everywhere on the unit interval, the finite monotone Border regions converge in L¹ Hausdorff distance to the continuous one. -/
theorem hausdorff_tendsto :
    Tendsto (fun n => Metric.hausdorffDist (Q F m) (Qgrid F m n)) atTop (𝓝 0) := by
  have h := (largest_tendsto F).div_const 2
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => Metric.hausdorffDist_nonneg) (hausdorff_le F m hf)

end Common

section Different

variable {I : Type} (F : I → Law 0 1)

abbrev Space := ∀ i, Point (F i)

def represent (A : I → ℝ → ℝ) : Space F := fun i => rep (F i) (A i)

variable [Fintype I]

def full := represent F '' region F

def fullGrid (hf : ∀ i, (F i).Positive) (n : ℕ) :=
  (fun a => represent F (embedAll a)) '' grid F hf n

variable (hf : ∀ i, (F i).Positive)

/-- For finite independent bidders with unit-interval densities positive almost everywhere, each embedded monotone grid vector lies in the continuous Border region. -/
theorem fullGrid_subset (n : ℕ) : fullGrid F hf n ⊆ full F := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨embedAll a,embed_feasible ha,rfl⟩

/-- For finite independent bidders with unit-interval densities positive almost everywhere, one feasible grid approximation simultaneously achieves L¹ error at most half each bidder's largest bin mass. -/
theorem full_approx (n : ℕ) (x : Space F) (hx : x ∈ full F) :
    ∃ y ∈ fullGrid F hf n, ∀ i, dist (x i) (y i) ≤ largest (F i) n / 2 := by
  obtain ⟨A,hA,rfl⟩ := hx
  exact ⟨_,⟨_,average_feasible hf hA n,rfl⟩,fun i => dist_average (F i) (hf i) (hA.1 i) n⟩

/-- For finite independent bidders with unit-interval densities positive almost everywhere, half any common upper bound on bin masses bounds the Hausdorff distance in the maximum of the bidders' L¹ metrics. -/
theorem full_hausdorff_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, largest (F i) n ≤ r) :
    Metric.hausdorffDist (full F) (fullGrid F hf n) ≤ r / 2 := by
  refine Metric.hausdorffDist_le_of_mem_dist (div_nonneg hr zero_le_two) ?_
    (fun x hx => ⟨x,fullGrid_subset F hf n hx,(dist_self x).trans_le (div_nonneg hr zero_le_two)⟩)
  intro x hx
  obtain ⟨y,hy,e⟩ := full_approx F hf n x hx
  exact ⟨y,hy,(dist_pi_le_iff (div_nonneg hr zero_le_two)).mpr
    fun i => (e i).trans (div_le_div_of_nonneg_right (h i) zero_le_two)⟩

/-- For any finite family of independent unit-interval bidders with densities positive almost everywhere, the monotone grid regions converge in Hausdorff distance for the maximum of their L¹ metrics. -/
theorem full_hausdorff_tendsto :
    Tendsto (fun n => Metric.hausdorffDist (full F) (fullGrid F hf n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ n in atTop, ∀ i, largest (F i) n ≤ ε :=
    eventually_all.mpr fun i => (largest_tendsto (F i)).eventually (ge_mem_nhds hε)
  filter_upwards [h] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (full_hausdorff_le F hf n hε.le hn).trans_lt (half_lt_self hε)

end Different
end
end Vohra.BorderLimit
