import IGBlueprint.Lib.N42_1ActiveTests
import IGBlueprint.Lib.N42_1ComponentPair
import IGBlueprint.Lib.N42_1ActiveTransfer
import IGBlueprint.Lib.N42_1RefinedMean
import IGBlueprint.Lib.N42_1HalfplaneCov
import IGBlueprint.Lib.N42_1ReplayLocal
import IGBlueprint.Lib.N42_1PassiveMean
import IGBlueprint.Lib.N21_2KernelMean

/-! Under a fixed prior record, an actual active-field observation has
the conditional Gaussian law on the physical surviving region. The
old passive components are handled on the same ambient field law. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal

namespace IGBlueprint.Lib.N42_1AmbientFiber

open N42_1ActiveTests N42_1ActiveTransfer N42_1ComponentPair N42_1ComponentExtend
open N42_1RefinedMean N42_1HalfplaneCov N42_1ReplayLocal N42_1PassiveMean
open N42_1GaussianKernel N42_1HarmonicTransfer N21_2
open InteractingSLE.LocalSets

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)
  {C D : Window} (hCH : C≤hWin) (hDH : D≤hWin) (hDis : Disjoint (points C) (points D))
  (hOld : ∀ φ : HTest,P.map (fun g=>g φ)=gaussianReal (M φ)
    (greenCov (points C∪points D) φ φ).toNNReal)
  {f : ℂ→ℂ} (hf : IsConformalBijection f hWin C) {b : ℂ→ℝ} (hb : ContinuousOn b H)
  {R : Type} [MeasurableSpace R] {Z : HField→R} (hZ : Measurable Z)
  {V : HField→Set ℂ} {N : HField→HField}

local notation "T" => (pullAdd hWin f b : HField→HField)
local notation "E" => (Z∘T)

/-- The normalized field is measurable and depends only on the active
restriction, even when the original field is conditioned on old data. -/
include hCH hf hb hZ in
theorem active_measurable : Measurable T ∧ observed E≤observed (restrictField (U:=hWin) C) := by
  have hT := measurable_active_restriction hCH hf.1 hf.2.injOn hf.2.mapsTo hb
  exact ⟨hT.mono (N25_2.measurable_restrictField hCH).comap_le le_rfl,(hZ.comp hT).comap_le⟩

/-- Use the closed realized active law and the exact chart to obtain
all physical ambient scalar conditionals, simultaneously on one event. -/
include M hCH hDH hDis hOld hf hb hZ in
theorem ambient_scalar
    (hV : ∀ᵐ g∂P.map T,IsOpen (V g) ∧ V g⊆H)
    (hG : GreenGiven (P.map T) (readSigma (P.map T) Z) id N V) :
    ∀ᵐ g∂P,∀ φ : HTest,
      (condDistrib id E P (E g)).map (fun g=>g φ)=gaussianReal
        (kernelMean hWin (condDistrib id E P) (E g) φ)
        (greenCov (f '' V (T g)∪points D) φ φ).toNNReal := by
  obtain ⟨hT,hE⟩ := active_measurable hCH hf hb hZ
  have hEm : Measurable E := hZ.comp hT
  have hImage : ∀ᵐ g∂P,IsOpen (f '' V (T g)) ∧ f '' V (T g)⊆points C := by
    filter_upwards [ae_of_ae_map hT.aemeasurable hV] with g hg
    exact ⟨QuantumZipper.CA.isOpen_image_of_injOn' hg.1 (hf.1.mono hg.2) (hf.2.injOn.mono hg.2),
      image_subset_iff.2 (fun z hz=>hf.2.mapsTo (hg.2 hz))⟩
  have hNew : ∀ᵐ g∂P,IsOpen (f '' V (T g)∪points D) ∧ f '' V (T g)∪points D⊆H :=
    hImage.mono fun g hg=>⟨hg.1.union D.isOpen,union_subset (hg.2.trans hCH) hDH⟩
  have hχ : ∀ φ : HTest,condExp (observed E) P (fun g=>cis (g φ-M φ))=ᵐ[P]
      fun g=>charGaussian (condExp (observed E) P (fun y=>y φ-M φ) g)
        (greenCov (f '' V (T g)∪points D) φ φ) := by
    apply all_ambient_after_active M C D hCH hDH hDis hOld hE hImage
    intro φ hφ
    obtain ⟨ψ,c,he,hCov⟩ := transport_test hCH hf hb φ hφ
    have hS := physical_scalar hT hZ he hV hG
    have hS' : ∀ᵐ g∂P,(condDistrib id E P (E g)).map (fun y=>y φ)=
        gaussianReal (N (T g) ψ-c) (greenCov (f '' V (T g)) φ φ).toNNReal := by
      filter_upwards [hS,ae_of_ae_map hT.aemeasurable hV] with g hg hv
      rw [hCov _ hv.1 hv.2]
      exact hg
    have hI := (centered_moments M (C.isOpen.union D.isOpen) (union_subset hCH hDH) hOld φ).1.integrable one_le_two
    have hv := hImage.mono fun g hg=>zeroGFFTestCov_self_nonneg hg.1 (hg.2.trans hCH) φ
    exact centered_char_of_scalar hEm φ (M φ) hI hv hS'
  exact all_of_centered hEm M hNew hχ (fun h=>tendsto_halfplane_greenCov_zero h)

end IGBlueprint.Lib.N42_1AmbientFiber

#print axioms IGBlueprint.Lib.N42_1AmbientFiber.active_measurable
#print axioms IGBlueprint.Lib.N42_1AmbientFiber.ambient_scalar
