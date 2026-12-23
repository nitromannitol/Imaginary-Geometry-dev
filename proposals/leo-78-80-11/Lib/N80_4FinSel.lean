import IGBlueprint.Lib.N29_12FinSelect
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-!
# Node 80.4: a measurable choice of a coupling

`exists_coupling_kernel`: if almost every point `a` has a probability law on `Y` with the two images `κ₁ a` and `κ₂ a`, then one Markov
kernel does it at almost every point (selection of Jankov and von Neumann in the standard Borel space of the probability laws).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N80_4Fin

/-- Two measurable probability laws agree on a measurable set. -/
theorem measurableSet_eq_law {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {F G : X → ProbabilityMeasure Z} (hF : Measurable F) (hG : Measurable G) : MeasurableSet {x | F x = G x} := by
  have : StandardBorelSpace (ProbabilityMeasure Z) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  let _i := upgradeStandardBorel (ProbabilityMeasure Z)
  exact measurableSet_eq_fun hF hG

/-- **A measurable choice of a coupling.** -/
theorem exists_coupling_kernel {A Y Z W : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] (ν : Measure A) [SFinite ν] {f : Y → Z} (hf : Measurable f) {g : Y → W}
    (hg : Measurable g) (κ₁ : Kernel A Z) [IsMarkovKernel κ₁] (κ₂ : Kernel A W) [IsMarkovKernel κ₂]
    (h : ∀ᵐ a ∂ν, ∃ Γ : Measure Y, IsProbabilityMeasure Γ ∧ Γ.map f = κ₁ a ∧ Γ.map g = κ₂ a) :
    ∃ Γ : Kernel A Y, IsMarkovKernel Γ ∧ ∀ᵐ a ∂ν, (Γ a).map f = κ₁ a ∧ (Γ a).map g = κ₂ a := by
  have : StandardBorelSpace (ProbabilityMeasure Y) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  have : Nonempty (ProbabilityMeasure Y) := ⟨⟨Measure.dirac (Classical.arbitrary Y), inferInstance⟩⟩
  let pf : ProbabilityMeasure Y → ProbabilityMeasure Z := fun Γ =>
    ⟨(Γ : Measure Y).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance⟩
  let pg : ProbabilityMeasure Y → ProbabilityMeasure W := fun Γ =>
    ⟨(Γ : Measure Y).map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance⟩
  have hpf : Measurable pf := ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk
  have hpg : Measurable pg := ((Measure.measurable_map g hg).comp measurable_subtype_coe).subtype_mk
  let k₁ : A → ProbabilityMeasure Z := fun a => ⟨κ₁ a, inferInstance⟩
  let k₂ : A → ProbabilityMeasure W := fun a => ⟨κ₂ a, inferInstance⟩
  have hk₁ : Measurable k₁ := κ₁.measurable.subtype_mk
  have hk₂ : Measurable k₂ := κ₂.measurable.subtype_mk
  let R : Set (A × ProbabilityMeasure Y) := {x | pf x.2 = k₁ x.1} ∩ {x | pg x.2 = k₂ x.1}
  have hR : MeasurableSet R := (measurableSet_eq_law (hpf.comp measurable_snd) (hk₁.comp measurable_fst)).inter
    (measurableSet_eq_law (hpg.comp measurable_snd) (hk₂.comp measurable_fst))
  let _i := upgradeStandardBorel A
  let _j := upgradeStandardBorel (ProbabilityMeasure Y)
  obtain ⟨G, hG, hsel⟩ := N29_12Fin.exists_selection hR.analyticSet ν.toFinite
  rw [ae_toFinite] at hsel
  refine ⟨⟨fun a => (G a : Measure Y), measurable_subtype_coe.comp hG⟩, ⟨fun a => (G a).2⟩, ?_⟩
  filter_upwards [hsel, h] with a ha h1
  obtain ⟨Γ, hΓ, e1, e2⟩ := h1
  obtain ⟨h2, h3⟩ := ha ⟨⟨Γ, hΓ⟩, Subtype.ext e1, Subtype.ext e2⟩
  exact ⟨congrArg Subtype.val h2, congrArg Subtype.val h3⟩

end IGBlueprint.Lib.N80_4Fin

#print axioms IGBlueprint.Lib.N80_4Fin.exists_coupling_kernel
