module

public import Vohra.Continuous.GridPayments
public import Vohra.Border.Independent

@[expose] public section

/-! Page 134. On the n+1 equal bins use exactly the mass of each bin
under the bidder's law. The preimages extend beyond [0,1] at the two
outer bins, where each such law has zero mass. -/

namespace Vohra.BorderLimit
open MeasureTheory Set Function Filter Vohra.Continuous.Grid
open Vohra.Continuous (Law)
noncomputable section

abbrev Bin (n : ℕ) := Fin (n+1)
variable {n : ℕ}

def cell (k : Bin n) := {t : ℝ | index n t = k}
def cells (s : Finset (Bin n)) := ⋃ k ∈ s, cell k

def embed (a : Bin n → ℝ) : ℝ → ℝ := a ∘ index n

def mass (F : Law 0 1) (n : ℕ) (k : Bin n) := F.μ.real (cell k)

def average (F : Law 0 1) (n : ℕ) (A : ℝ → ℝ) (k : Bin n) :=
  (∫ t in cell k, A t ∂F.μ) / mass F n k

def largest (F : Law 0 1) (n : ℕ) := Finset.univ.sup' Finset.univ_nonempty (mass F n)

theorem low_in (k : Bin n) : low k ∈ Icc (0 : ℝ) 1 :=
  ⟨low_nonneg k,(low_lt k).le.trans (high_le k)⟩

theorem high_in (k : Bin n) : high k ∈ Icc (0 : ℝ) 1 :=
  ⟨(low_nonneg k).trans (low_lt k).le,high_le k⟩

theorem cell_measurable (k : Bin n) : MeasurableSet (cell k) := measurable_cell k

theorem cells_measurable (s : Finset (Bin n)) : MeasurableSet (cells s) :=
  s.measurableSet_biUnion (fun k _ => measurable_cell k)

theorem cells_disjoint (s : Finset (Bin n)) : (s : Set (Bin n)).PairwiseDisjoint cell := by
  rw [Set.pairwiseDisjoint_iff]
  rintro i _ j _ ⟨t,hi,hj⟩
  exact (show index n t = i from hi).symm.trans hj

theorem all_cells (n : ℕ) : cells (Finset.univ : Finset (Bin n)) = univ := by
  ext t
  simp [cells,cell]

variable (F : Law 0 1)

theorem mass_positive (hf : F.Positive) (k : Bin n) : 0 < mass F n k := mass_pos F hf k

theorem mass_le_largest (k : Bin n) : mass F n k ≤ largest F n :=
  Finset.le_sup' _ (Finset.mem_univ _)

theorem largest_nonneg (n : ℕ) : 0 ≤ largest F n :=
  measureReal_nonneg.trans (mass_le_largest F (0 : Bin n))

theorem cells_mass (s : Finset (Bin n)) : F.μ.real (cells s) = ∑ k ∈ s, mass F n k :=
  measureReal_biUnion_finset (cells_disjoint s) (fun k _ => measurable_cell k)

theorem mass_total (n : ℕ) : ∑ k, mass F n k = 1 := by
  rw [← cells_mass,all_cells,probReal_univ]

theorem outside_cells (s : Finset (Bin n)) :
    Border.outside (mass F n) s = 1 - F.μ.real (cells s) := by
  rw [Border.outside,cells_mass,eq_sub_iff_add_eq,Finset.sum_compl_add_sum,mass_total]

theorem cells_integral {A : ℝ → ℝ} (hi : Integrable A F.μ) (s : Finset (Bin n)) :
    (∫ t in cells s, A t ∂F.μ) = ∑ k ∈ s, ∫ t in cell k, A t ∂F.μ :=
  integral_biUnion_finset s (fun k _ => measurable_cell k) (cells_disjoint s)
    (fun _ _ => hi.integrableOn)

theorem split_integral {A : ℝ → ℝ} (hi : Integrable A F.μ) (n : ℕ) :
    (∫ t, A t ∂F.μ) = ∑ k : Bin n, ∫ t in cell k, A t ∂F.μ := by
  rw [← cells_integral F hi,all_cells,setIntegral_univ]

theorem average_mul (hf : F.Positive) (A : ℝ → ℝ) (k : Bin n) :
    mass F n k * average F n A k = ∫ t in cell k, A t ∂F.μ :=
  mul_div_cancel₀ _ (mass_positive F hf k).ne'

/-- For any integrable interim schedule and a unit-interval density positive almost everywhere, averaging on bins preserves the promised winning mass on every union of bins. -/
theorem mass_average (hf : F.Positive) {A : ℝ → ℝ} (hi : Integrable A F.μ)
    (s : Finset (Bin n)) :
    Border.mass (mass F n) (average F n A) s = ∫ t in cells s, A t ∂F.μ := by
  rw [Border.mass,cells_integral F hi]
  exact Finset.sum_congr rfl fun k _ => average_mul F hf A k

theorem embed_on (a : Bin n → ℝ) {k : Bin n} {t : ℝ} (ht : t ∈ cell k) :
    embed a t = a k := congrArg a ht

theorem integral_embed (a : Bin n → ℝ) (k : Bin n) :
    (∫ t in cell k, embed a t ∂F.μ) = mass F n k * a k := by
  have he : EqOn (embed a) (fun _ => a k) (cell k) := fun _ h => embed_on a h
  rw [setIntegral_congr_fun (cell_measurable _) he,setIntegral_const,smul_eq_mul]
  rfl

/-- Under a unit-interval density positive almost everywhere the averages of a step schedule recover its finite entries exactly, so the step embedding loses no coordinates. -/
theorem average_embed (hf : F.Positive) (a : Bin n → ℝ) : average F n (embed a) = a := by
  funext k
  apply mul_left_cancel₀ (mass_positive F hf k).ne'
  rw [average_mul F hf,integral_embed]

end
end Vohra.BorderLimit
