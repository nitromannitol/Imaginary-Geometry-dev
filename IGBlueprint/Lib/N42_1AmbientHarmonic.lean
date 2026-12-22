import IGBlueprint.Lib.N42_1AmbientFiber
import IGBlueprint.Lib.N42_1MeanTransport

/-! The harmonic conditional mean belongs to the same ambient kernel
whose scalar covariance was proved in AmbientFiber. The active mean
is the inverse affine chart read of the actual normalized mean, and
the passive harmonic mean survives the active-only observation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric InteractingSLE
open scoped NNReal ENNReal Classical
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal

namespace IGBlueprint.Lib.N42_1AmbientHarmonic

open N42_1ActiveTests N42_1ActiveTransfer N42_1ComponentExtend N42_1AmbientFiber
open N42_1GaussianKernel N42_1HalfplaneCov N42_1HarmonicTransfer
open N42_1MeanTransport N42_1PassiveMean N21_2 N4_6FieldCompose

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)
  {C D : Window} (hCH : C≤hWin) (hDH : D≤hWin) (hDis : Disjoint (points C) (points D))
  (hOld : ∀ φ : HTest,P.map (fun g=>g φ)=gaussianReal (M φ)
    (greenCov (points C∪points D) φ φ).toNNReal)
  {f : ℂ→ℂ} (hf : IsConformalBijection f hWin C) {b : ℂ→ℝ} (hb : ContinuousOn b H)
  {R : Type} [MeasurableSpace R] {Z : HField→R} (hZ : Measurable Z)
  {V : HField→Set ℂ} {N : HField→HField}

local notation "T" => (pullAdd hWin f b : HField→HField)
local notation "E" => (Z∘T)
local notation "K" => (condDistrib id E P)
local notation "A" => (fun g : HField=>kernelMean hWin K (E g))

include hCH hf hb hZ in
/-- The same ambient kernel's mean reads the exact active mean after
applying the original conformal chart with its original correction. -/
theorem active_mean
    (hV : ∀ᵐ g∂P.map T,IsOpen (V g) ∧ V g⊆H)
    (hG : GreenGiven (P.map T) (readSigma (P.map T) Z) id N V)
    (hScalar : ∀ᵐ g∂P,∀ φ : HTest,(K (E g)).map (fun y=>y φ)=gaussianReal (A g φ)
      (greenCov (f '' V (T g)∪points D) φ φ).toNNReal) :
    ∀ᵐ g∂P,T (A g)=N (T g) := by
  obtain ⟨hT,_⟩ := active_measurable hCH hf hb hZ
  letI : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff (hT.aemeasurable (μ:=P))).2 inferInstance
  have hN := kernel_scalar_laws hZ (measurable_id.aemeasurable (μ:=P.map T)) hV hG
    (fun h=>tendsto_halfplane_greenCov_zero h)
  have hK := condDistrib_map_active (P:=P) hT hZ
  filter_upwards [hScalar,hK,ae_of_ae_map hT.aemeasurable hN] with g hS hK hN
  have hInt (φ : HTest) := integral_of_scalar_law (K (E g)) (A g) φ _ (hS φ)
  symm
  apply mean_read hf.1 hf.2.injOn (hf.2.mapsTo.mono_right hCH) hb (K (E g)) (A g) (N (T g)) hInt
  intro φ
  have he := (integral_of_scalar_law (condDistrib id Z (P.map T) (Z (T g))) (N (T g)) φ _ (hN φ)).2
  rw [←he,←hK,integral_map hT.aemeasurable (measurable_distOn_apply φ).aestronglyMeasurable]
  rfl

include M hCH hDH hOld hf hb hZ in
/-- The canonical distributional mean agrees with the centered
conditional expectation used for the surviving passive field. -/
theorem centered_mean
    (hScalar : ∀ᵐ g∂P,∀ φ : HTest,(K (E g)).map (fun y=>y φ)=gaussianReal (A g φ)
      (greenCov (f '' V (T g)∪points D) φ φ).toNNReal) (φ : HTest) :
    (fun g=>A g φ)=ᵐ[P] fun g=>M φ+P[fun y=>y φ-M φ|observed E] g := by
  obtain ⟨hT,_⟩ := active_measurable hCH hf hb hZ
  have hEm : Measurable E := hZ.comp hT
  have hI := (centered_moments M (C.isOpen.union D.isOpen) (union_subset hCH hDH) hOld φ).1.integrable one_le_two
  have hm := condExp_ae_eq_integral_condDistrib hEm measurable_id.aemeasurable
    ((measurable_distOn_apply φ).sub_const _).stronglyMeasurable hI
  filter_upwards [hScalar,hm] with g hs hg
  obtain ⟨hi,he⟩ := integral_of_scalar_law (K (E g)) (A g) φ _ (hs φ)
  change P[fun y=>y φ-M φ|observed E] g=∫ y,y φ-M φ∂K (E g) at hg
  rw [hg,integral_sub hi (integrable_const _),he,integral_const]
  simp

include M hCH hDH hDis hOld hf hb hZ in
/-- Both active and passive harmonic parts hold for the same canonical
mean, on the exact surviving physical open set. -/
theorem ambient_harmonic
    (hbH : Harmonic H b) (hMD : IsHarmonicDistOn M (points D))
    (hV : ∀ᵐ g∂P.map T,IsOpen (V g) ∧ V g⊆H)
    (hG : GreenGiven (P.map T) (readSigma (P.map T) Z) id N V)
    (hH : ∀ᵐ g∂P.map T,IsHarmonicDistOn (N g) (V g)) :
    ∀ᵐ g∂P,IsHarmonicDistOn (A g) (f '' V (T g)∪points D) := by
  obtain ⟨hT,hE⟩ := active_measurable hCH hf hb hZ
  have hScalar := ambient_scalar M hCH hDH hDis hOld hf hb hZ hV hG
  have hMean := active_mean hCH hf hb hZ hV hG hScalar
  let g := Function.invFunOn f H
  have hg : IsConformalBijection g C hWin := inverse_conformal hf
  have hInv : ∀ z∈points C,f (g z)=z := fun z hz=> (Function.invFunOn_pos (hf.2.surjOn hz)).2
  have hB : ContinuousOn (fun z=> -b (g z)) (points C) := (hb.comp hg.1.continuousOn hg.2.mapsTo).neg
  have hBH : Harmonic (points C) (fun z=> -b (g z)) := by
    intro z hz
    exact (QuantumZipper.Thm18Asm.LWFar.pocket_harmonicAt_comp
      (hg.1.analyticAt (C.isOpen.mem_nhds hz)) (hbH _ (hg.2.mapsTo hz))).neg
  apply harmonic_refined M hCH hDH hDis hOld hE hMD
    (centered_mean M hCH hDH hOld hf hb hZ hScalar)
  filter_upwards [hMean,ae_of_ae_map hT.aemeasurable hV,ae_of_ae_map hT.aemeasurable hH] with y hy hv hh
  let W := f '' V (T y)
  have hWC : W⊆points C := image_subset_iff.2 fun z hz=>hf.2.mapsTo (hv.2 hz)
  have hWV : MapsTo g W (V (T y)) := by
    rintro _ ⟨z,hz,rfl⟩
    have hinv : Function.invFunOn f H (f z)=z := hf.2.injOn.leftInvOn_invFunOn (hv.2 hz)
    change Function.invFunOn f H (f z)∈_
    rw [hinv]
    exact hz
  have hRead : restrictField C (A y)=pullAdd C g (fun z=> -b (g z)) (N (T y)) :=
    inverse_read hCH hf.1 hf.2.injOn (hf.2.mapsTo.mono_right hCH) hb hg.1 hg.2.injOn hg.2.mapsTo hInv _ _ hy.symm
  refine ⟨QuantumZipper.CA.isOpen_image_of_injOn' hv.1 (hf.1.mono hv.2) (hf.2.injOn.mono hv.2),hWC,?_⟩
  exact harmonic_transfer hCH hg.1 hg.2.injOn hg.2.mapsTo hB hWC hWV (fun z hz=>hBH z (hWC hz)) hh hRead

end IGBlueprint.Lib.N42_1AmbientHarmonic

