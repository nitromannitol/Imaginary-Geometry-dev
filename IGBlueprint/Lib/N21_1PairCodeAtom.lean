import IGBlueprint.Lib.N21_1PairCode
import Mathlib.Probability.Kernel.Integral

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

variable {E : Type*} [MeasurableSpace E]

/-- A total measurable real-coordinate reading of a kernel, using a
bounded continuous transform so that even kernels off the Dirac set
have a finite integral. -/
def kernelReadReal {C : Type*} [MeasurableSpace C] (κ : Kernel E C) (f : C → ℝ) (e : E) : ℝ :=
  Real.tan (∫ y, Real.arctan (f y) ∂κ e)

theorem measurable_kernelReadReal {C : Type*} [MeasurableSpace C] (κ : Kernel E C)
    [IsSFiniteKernel κ] {f : C → ℝ} (hf : Measurable f) : Measurable (kernelReadReal κ f) := by
  have hm : Measurable (fun e => ∫ y, Real.arctan (f y) ∂κ e) :=
    ((Real.continuous_arctan.measurable.comp hf).stronglyMeasurable.integral_kernel).measurable
  have ht : Measurable Real.tan := by
    have he : Real.tan=(fun x => Real.sin x/Real.cos x) := funext fun x => Real.tan_eq_sin_div_cos x
    rw [he]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact ht.comp hm

theorem kernelReadReal_dirac {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C] {κ : Kernel E C}
    {f : C → ℝ} (hf : Measurable f) {e : E} {c : C} (h : κ e=Measure.dirac c) :
    kernelReadReal κ f e=f c := by
  unfold kernelReadReal
  rw [h,integral_dirac,Real.tan_arctan]

/-- Read all countably many path code coordinates and the lifetime. On a
Dirac kernel this recovers the unique atom exactly. -/
def radialKernelRead (κ : Kernel E RadialCode) (e : E) : RadialCode :=
  (fun n k => kernelReadReal κ (fun c => c.1 n k) e,
    (fun i n k => kernelReadReal κ (fun c => c.2.1 i n k) e,
      ∫⁻ c, c.2.2 ∂κ e))

theorem measurable_radialKernelRead (κ : Kernel E RadialCode) [IsSFiniteKernel κ] :
    Measurable (radialKernelRead κ) := by
  refine (Measurable.of_eval fun n => Measurable.of_eval fun k => measurable_kernelReadReal κ ?_).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun n => Measurable.of_eval fun k =>
       measurable_kernelReadReal κ ?_).prodMk (measurable_snd.snd.lintegral_kernel))
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_fst)
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd.fst))

theorem radialKernelRead_dirac {κ : Kernel E RadialCode} {e : E} {c : RadialCode}
    (h : κ e=Measure.dirac c) : radialKernelRead κ e=c := by
  refine Prod.ext (funext fun n => funext fun k => ?_) (Prod.ext (funext fun i => funext fun n => funext fun k => ?_) ?_)
  · exact kernelReadReal_dirac ((measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_fst)) h
  · exact kernelReadReal_dirac ((measurable_pi_apply k).comp ((measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd.fst))) h
  · change (∫⁻ c', c'.2.2 ∂κ e)=c.2.2
    rw [h,lintegral_dirac' _ measurable_snd.snd]

/-- A probability law whose independent pair is concentrated on its
diagonal is a point mass. -/
theorem exists_dirac_of_independent_equal {C : Type*} [MeasurableSpace C] [MeasurableEq C]
    [MeasurableSingletonClass C] {ν : Measure C} [IsProbabilityMeasure ν]
    (h : ∀ᵐ p ∂ν.prod ν, p.1=p.2) : ∃ y, ν=Measure.dirac y := by
  have hh := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd)).1 h
  obtain ⟨y,hy⟩ := hh.exists
  refine ⟨y,?_⟩
  have hmem : ∀ᵐ z ∂ν, z ∈ ({y}:Set C) := hy.mono fun z hz => Set.mem_singleton_iff.2 hz.symm
  have hn : ν ({y}:Set C)ᶜ=0 := ae_iff.1 hmem
  have hsingle : ν {y}=1 := by rw [measure_of_measure_compl_eq_zero hn,measure_univ]
  ext S hS
  by_cases hS' : y ∈ S
  · rw [Measure.dirac_apply' _ hS,Set.indicator_of_mem hS']; simp only [Pi.one_apply]
    have hle : ν S ≤ ν univ := measure_mono (subset_univ S)
    rw [measure_univ] at hle
    exact le_antisymm hle (hsingle ▸ measure_mono (singleton_subset_iff.2 hS'))
  · rw [Measure.dirac_apply' _ hS,Set.indicator_of_notMem hS']
    have hsub : S ⊆ ({y}:Set C)ᶜ := by intro z hz he; exact hS' (he ▸ hz)
    exact measure_mono_null hsub hn

end IGBlueprint.Lib.N21_1Pair
