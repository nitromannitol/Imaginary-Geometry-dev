import IGBlueprint.Lib.N14_1Hahn

/-!
# Node 14.1, uniqueness: one order for all records (step U7)

IG.tex 6894-6898. If the reference outputs `B_i(X, ·)` of any two longer left records overlap,
then the Hahn set `F` cannot have one record whose output is carried by `F` and another whose
output is carried by `Fᶜ`. So one of the two orders gives the bound of `hahn_step` for every
label at once.

* `one_side`: the reference outputs all charge `Fᶜ`, or they all charge `F`.
* `le_of_weighted`: cancelling a weight that is positive on a set carrying the measure.
* **`one_order`**: `(∀ i, E^ν_i ≤ (C/c)² A^π_i) ∨ (∀ i, E^π_i ≤ (C/c)² A^ν_i)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Overlap forces one side of the Hahn set.** -/
theorem one_side {ι : Type} (B : ι → Kernel X Y) {R : Set X}
    (hov : ∀ i i', ∀ x ∈ R, ∀ x' ∈ R, ¬ (B i x ⟂ₘ B i' x')) {F : Set Y} (hF : MeasurableSet F) :
    (∀ i, ∀ x ∈ R, 0 < B i x Fᶜ) ∨ (∀ i, ∀ x ∈ R, 0 < B i x F) := by
  by_cases h1 : ∀ i, ∀ x ∈ R, 0 < B i x Fᶜ
  · exact Or.inl h1
  right
  intro i' x' hx'
  push_neg at h1
  obtain ⟨i, x, hx, h0⟩ := h1
  refine pos_iff_ne_zero.2 fun h2 => hov i i' x hx x' hx'
    ⟨Fᶜ, hF.compl, le_antisymm h0 (zero_le), by rw [compl_compl]; exact h2⟩

/-- **Cancelling a weight positive on a carrying set.** -/
theorem le_of_weighted {E A : Measure X} {g : X → ℝ≥0∞} (hg : Measurable g)
    (hgt : ∀ x, g x ≠ ∞) {R : Set X} (hE : E Rᶜ = 0) (hpos : ∀ x ∈ R, 0 < g x) {a : ℝ≥0∞}
    (h : E.withDensity g ≤ a • A.withDensity g) : E ≤ a • A := by
  have h1 := restrict_le_of_withDensity_le hg hgt h
  have hE' : E.restrict {x | 0 < g x} = E := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE] with x hx
    exact hpos x (not_not.1 hx)
  rw [hE'] at h1
  refine h1.trans (Measure.le_iff'.2 fun s => ?_)
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

/-- **One order for all labels** (step U7). For each label `i` and each law `σ ∈ {ν, π}`, the
forward bounds `c E^σ_i ⊗ B_i ≤ P^σ_i ≤ C A^σ_i ⊗ B_i` and the backward bounds
`c (D^σ ⊗ C'_i)^swap ≤ P^σ_i ≤ C (D^σ ⊗ C'_i)^swap` hold. The outputs `B_i(X, ·)` of records
`X ∈ R` overlap pairwise, and `F` is a Hahn set for `D^ν - D^π`. -/
theorem one_order {ι : Type} {Eν Eπ Aν Aπ : ι → Measure X} {Dν Dπ : Measure Y}
    {Pν Pπ : ι → Measure (X × Y)} [∀ i, SFinite (Eν i)] [∀ i, SFinite (Eπ i)]
    [∀ i, SFinite (Aν i)] [∀ i, SFinite (Aπ i)] [SFinite Dν] [SFinite Dπ]
    (B : ι → Kernel X Y) [∀ i, IsFiniteKernel (B i)] (C' : ι → Kernel Y X)
    [∀ i, IsSFiniteKernel (C' i)] {c C : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (fν : ∀ i, c • (Eν i ⊗ₘ B i) ≤ Pν i ∧ Pν i ≤ C • (Aν i ⊗ₘ B i))
    (fπ : ∀ i, c • (Eπ i ⊗ₘ B i) ≤ Pπ i ∧ Pπ i ≤ C • (Aπ i ⊗ₘ B i))
    (bν : ∀ i, c • (Dν ⊗ₘ C' i).map Prod.swap ≤ Pν i ∧ Pν i ≤ C • (Dν ⊗ₘ C' i).map Prod.swap)
    (bπ : ∀ i, c • (Dπ ⊗ₘ C' i).map Prod.swap ≤ Pπ i ∧ Pπ i ≤ C • (Dπ ⊗ₘ C' i).map Prod.swap)
    {R : Set X} (hov : ∀ i i', ∀ x ∈ R, ∀ x' ∈ R, ¬ (B i x ⟂ₘ B i' x'))
    (hEν : ∀ i, Eν i Rᶜ = 0) (hEπ : ∀ i, Eπ i Rᶜ = 0)
    {F : Set Y} (hF : MeasurableSet F) (hFν : Dν.restrict Fᶜ ≤ Dπ.restrict Fᶜ)
    (hFπ : Dπ.restrict F ≤ Dν.restrict F) :
    (∀ i, Eν i ≤ (C / c) ^ 2 • Aπ i) ∨ (∀ i, Eπ i ≤ (C / c) ^ 2 • Aν i) := by
  rcases one_side B hov hF with h | h
  · left
    intro i
    have hs := hahn_step (B i) (C' i) hc hc' (fν i).1 (bν i).2 (bπ i).1 (fπ i).2 hF hFν
    exact le_of_weighted ((B i).measurable_coe hF.compl) (fun x => measure_ne_top _ _)
      (hEν i) (h i) hs
  · right
    intro i
    have hFπ' : Dπ.restrict Fᶜᶜ ≤ Dν.restrict Fᶜᶜ := by rw [compl_compl]; exact hFπ
    have hs := hahn_step (B i) (C' i) hc hc' (fπ i).1 (bπ i).2 (bν i).1 (fν i).2 hF.compl hFπ'
    simp only [compl_compl] at hs
    exact le_of_weighted ((B i).measurable_coe hF) (fun x => measure_ne_top _ _)
      (hEπ i) (h i) hs

end IGBlueprint.Lib.N14_1
