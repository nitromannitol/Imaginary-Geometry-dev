import IGBlueprint.Lib.CondKernelAe

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N15_4

/-- Positive conditional hit probability at almost every successful stopped
record implies positive original probability. The successful-record set
may be any positive outer-measure set; the conclusion follows by transferring
an assumed unconditional null event to the conditional kernels. -/
theorem positive_from_stopped {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A E : Set Ω} (hA : 0<P A)
    (h : ∀ᵐ ω₀ ∂P,ω₀∈A → 0<condExpKernel (mΩ:=mΩ) P m ω₀ E) : 0<P E := by
  by_contra! hn
  have hE : P E=0 := le_antisymm hn bot_le
  have hν := CondKernelAe.ae_ae_condExpKernel (P := P) (mΩ:=mΩ) (m := m)
    (measure_eq_zero_iff_ae_notMem.1 hE)
  have hA' : ∀ᵐ ω ∂P,ω∉A := by
    filter_upwards [h,hν] with ω hω hν hmem
    exact (hω hmem).ne' (measure_eq_zero_iff_ae_notMem.2 hν)
  exact hA.ne' (measure_eq_zero_iff_ae_notMem.2 hA')

end IGBlueprint.Lib.N15_4
