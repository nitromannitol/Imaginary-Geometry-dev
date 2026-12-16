import IGBlueprint.Laws
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 77.5: recovery from conditional constancy

The measure-theoretic step of the corollary (IG.tex, "measurable from the two stubs and middle
winding integer up to completion"). Let `R` be a finite measure on a standard Borel space and `G`
an a.e.-measurable map, and disintegrate `R` along `G` by `condDistrib id G R`. Then:

* `recovers_of_ae_const`: if a measurable `F` is a.s. constant under almost every conditional law,
  then `F` is a measurable function of `G` almost surely, i.e. `Recovers R G F`.
* `ae_condDistrib_of_ae`: an almost sure measurable property under `R` holds almost surely under
  almost every conditional law.
* `recovers_condDistrib`: a measurable function recovered from a measurable coordinate under `R`
  is recovered from it under almost every conditional law. (This passes `commonVariable` to the
  conditional laws.)
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N77_5Cond

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- A value read off a law which is a point mass almost surely. -/
theorem integral_eq_of_ae_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (h : ∀ᵐ y ∂μ, y = c) : ∫ y, y ∂μ = c := by
  rw [integral_congr_ae h]
  simp

/-- **Recovery from point-mass conditional laws.** -/
theorem recovers_of_ae_dirac {R : Measure Ω} [IsFiniteMeasure R] {G : Ω → Z}
    (hG : AEMeasurable G R) {F : Ω → ℝ} (hF : AEMeasurable F R)
    (h : ∀ᵐ z ∂R.map G, ∃ c : ℝ, ∀ᵐ y ∂(condDistrib F G R z), y = c) :
    Recovers R G F := by
  set κ := condDistrib F G R with hκ
  set f : Z → ℝ := fun z => ∫ y, y ∂κ z with hfdef
  have hf : Measurable f :=
    (stronglyMeasurable_id.integral_kernel (κ := κ)).measurable
  have hae : ∀ᵐ z ∂R.map G, κ z {y | y ≠ f z} = 0 := by
    filter_upwards [h] with z ⟨c, hc⟩
    have hfz : f z = c := integral_eq_of_ae_eq hc
    rw [hfz]
    exact ae_iff.1 hc
  have hS : MeasurableSet {p : Z × ℝ | p.2 ≠ f p.1} :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  have h0 : ((R.map G) ⊗ₘ κ) {p : Z × ℝ | p.2 ≠ f p.1} = 0 := by
    rw [Measure.compProd_apply hS]
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    filter_upwards [hae] with z hz
    exact hz
  rw [hκ, compProd_map_condDistrib hG hF] at h0
  rw [Measure.map_apply_of_aemeasurable (hG.prodMk hF) hS] at h0
  refine ⟨hG, f, hf, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  exact fun h' => hω h'.symm

section Std

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- **Recovery from conditional constancy.** -/
theorem recovers_of_ae_const {R : Measure Ω} [IsFiniteMeasure R] {G : Ω → Z}
    (hG : AEMeasurable G R) {F : Ω → ℝ} (hF : Measurable F)
    (h : ∀ᵐ z ∂R.map G, ∃ c : ℝ, ∀ᵐ ω ∂(condDistrib id G R z), F ω = c) :
    Recovers R G F := by
  have hcomp := condDistrib_comp (μ := R) (Y := id) hG aemeasurable_id hF
  refine recovers_of_ae_dirac hG hF.aemeasurable ?_
  filter_upwards [h, hcomp] with z ⟨c, hc⟩ hz
  refine ⟨c, ?_⟩
  rw [show F = F ∘ id from rfl, hz, Kernel.map_apply _ hF]
  exact (ae_map_iff hF.aemeasurable (measurableSet_eq_fun measurable_id measurable_const)).2 hc

/-- An almost sure measurable property passes to almost every conditional law. -/
theorem ae_condDistrib_of_ae {R : Measure Ω} [IsFiniteMeasure R] {G : Ω → Z}
    (hG : AEMeasurable G R) {S : Set Ω} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂R, ω ∈ S) :
    ∀ᵐ z ∂R.map G, ∀ᵐ ω ∂(condDistrib id G R z), ω ∈ S := by
  have hT : MeasurableSet {p : Z × Ω | p.2 ∉ S} := measurable_snd hS.compl
  have h0 : ((R.map G) ⊗ₘ condDistrib id G R) {p : Z × Ω | p.2 ∉ S} = 0 := by
    rw [compProd_map_condDistrib hG aemeasurable_id,
      Measure.map_apply_of_aemeasurable (hG.prodMk aemeasurable_id) hT]
    exact ae_iff.1 h
  rw [Measure.compProd_apply hT] at h0
  have hmeas : Measurable fun z => condDistrib id G R z (Prod.mk z ⁻¹' {p : Z × Ω | p.2 ∉ S}) :=
    (condDistrib id G R).measurable_kernel_prodMk_left hT
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h0] with z hz
  exact ae_iff.2 hz

/-- Recovery from a measurable coordinate passes to almost every conditional law. -/
theorem recovers_condDistrib {X : Type} [MeasurableSpace X]
    {R : Measure Ω} [IsFiniteMeasure R] {G : Ω → Z} (hG : AEMeasurable G R)
    {Y : Ω → X} (hY : Measurable Y) {F : Ω → ℝ} (hF : Measurable F) (h : Recovers R Y F) :
    ∀ᵐ z ∂R.map G, Recovers (condDistrib id G R z) Y F := by
  obtain ⟨-, f, hf, hfF⟩ := h
  have hS : MeasurableSet {ω | f (Y ω) = F ω} := measurableSet_eq_fun (hf.comp hY) hF
  filter_upwards [ae_condDistrib_of_ae hG hS hfF] with z hz
  exact ⟨hY.aemeasurable, f, hf, hz⟩

/-- An almost sure bound passes to almost every conditional law. -/
theorem bound_condDistrib {R : Measure Ω} [IsFiniteMeasure R] {G : Ω → Z}
    (hG : AEMeasurable G R) {F : Ω → ℝ} (hF : Measurable F) {M : ℝ}
    (h : ∀ᵐ ω ∂R, |F ω| ≤ M) :
    ∀ᵐ z ∂R.map G, ∀ᵐ ω ∂(condDistrib id G R z), |F ω| ≤ M :=
  ae_condDistrib_of_ae hG (measurableSet_le (continuous_abs.measurable.comp hF) measurable_const) h

end Std

end IGBlueprint.Lib.N77_5Cond
