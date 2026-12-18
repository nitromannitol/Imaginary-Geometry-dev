import IGBlueprint.Lib.N14_1RecordComparison
import IGBlueprint.Ends

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A common positive probability law excludes singularity. -/
theorem not_singular_of_commonPart {X : Type} [MeasurableSpace X] {ν π : Measure X}
    (h : CommonPart ν π) : ¬ ν ⟂ₘ π := by
  obtain ⟨μ,hμ,hν,hπ⟩ := h
  letI := hμ
  rintro ⟨S,hS,hνS,hπS⟩
  have h0 := hν hνS
  have h1 := hπ hπS
  have h2 : μ univ = 0 := by
    rw [← union_compl_self S,measure_union disjoint_compl_right hS.compl,h0,h1,zero_add]
  exact one_ne_zero (measure_univ.symm.trans h2)

/-- If two reference output measures have a common opening law and their
conditional continuations overlap almost surely under that law, the joint
opening-and-continuation laws overlap. The initial two opening marginals need
only dominate the common probability law. -/
theorem not_singular_compProd_of_commonOpening {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν π : Measure X} [IsProbabilityMeasure μ] [SFinite ν] [SFinite π]
    (hν : μ ≪ ν) (hπ : μ ≪ π)
    (K K' : Kernel X Y) [IsSFiniteKernel K] [IsSFiniteKernel K']
    (hcont : ∀ᵐ x ∂μ, ¬ K x ⟂ₘ K' x) :
    ¬ (ν ⊗ₘ K) ⟂ₘ (π ⊗ₘ K') := by
  rintro ⟨S,hS,hνS,hπS⟩
  have hA : ∀ᵐ x ∂ν, ∀ᵐ y ∂K x, (x,y) ∉ S :=
    (Measure.ae_compProd_iff (p := fun z => z ∉ S) hS.compl).1
      (measure_eq_zero_iff_ae_notMem.1 hνS)
  have hB : ∀ᵐ x ∂π, ∀ᵐ y ∂K' x, (x,y) ∉ Sᶜ :=
    (Measure.ae_compProd_iff (p := fun z => z ∉ Sᶜ) hS.compl.compl).1
      (measure_eq_zero_iff_ae_notMem.1 hπS)
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hν.ae_le hA,hπ.ae_le hB,hcont] with x ha hb hc
    exact hc ⟨Prod.mk x ⁻¹' S,hS.preimage measurable_prodMk_left,
      measure_eq_zero_iff_ae_notMem.2 ha,measure_eq_zero_iff_ae_notMem.2 hb⟩
  have hzero : μ = 0 := by simpa using hfalse
  have he := congrArg (fun Q : Measure X => Q univ) hzero
  simp at he

end IGBlueprint.Lib.N14_1
