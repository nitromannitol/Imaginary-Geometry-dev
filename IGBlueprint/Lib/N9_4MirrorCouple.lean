import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N42_1Sampler
import InteractingSLE.Spec.Sec7.FlowReflectCoupling

/-!
# Node 9.4: the mirror `z ↦ -conj z` of the coupled stage and field

The coupled law of the swapped word is the mirror image of the coupled law of the word, and the
canonical sampled stage commutes with the mirror for almost every field.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N15_3 IGBlueprint.Lib.N2_3
open InteractingSLE.Sec7.FlowReflect (reflField reflField_reflField measurable_reflField)

theorem coupling_cast {a : ℝ} {nL nL' nR nR' : ℕ} (hL : nL = nL') (hR : nR = nR')
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hc : InteractingSLE.IsOptionalHullCoupling a xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling a (fun i => xL (Fin.cast hL.symm i))
      (fun i => xR (Fin.cast hR.symm i)) (fun i => ρL (Fin.cast hL.symm i))
      (fun i => ρR (Fin.cast hR.symm i)) P 𝓕 W (fun i => VL (Fin.cast hL.symm i))
      (fun i => VR (Fin.cast hR.symm i)) B ζ h := by
  subst hL hR
  exact hc

theorem coupling_eq {a : ℝ} {nL nR : ℕ} {xL xL' ρL ρL' : Fin nL → ℝ} {xR xR' ρR ρR' : Fin nR → ℝ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W W' : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ} {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ ζ' : Ω → ℝ≥0∞} {h h' : Ω → HField}
    (h1 : xL = xL') (h2 : xR = xR') (h3 : ρL = ρL') (h4 : ρR = ρR') (h5 : W = W')
    (h6 : VL = VL') (h7 : VR = VR') (h8 : ζ = ζ') (h9 : h = h')
    (hc : InteractingSLE.IsOptionalHullCoupling a xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling a xL' xR' ρL' ρR' P 𝓕 W' VL' VR' B ζ' h' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact hc

/-- The mirror of a stage together with its field. -/
noncomputable def reflPair (a : Stage × HField) : Stage × HField := (reflStage a.1, reflField a.2)

theorem measurable_reflPair : Measurable reflPair :=
  (measurable_reflStage.comp measurable_fst).prodMk (measurable_reflField.comp measurable_snd)

/-- **The coupled law of the swapped word is the mirror image.** -/
theorem coupled_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    coupled k w.swap = (coupled k w).map reflPair := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hT⟩, hae⟩, -, hlaw⟩ := N4_1.coupled_spec hk hw
  have hsw := ordered_swap hw
  have hhm : Measurable h := hC.2.1
  refine isCoupledLaw_unique hk hsw (N4_1.coupled_spec hk hsw) ⟨e, reflStage ∘ X, reflField ∘ h,
    ⟨measurable_reflStage.comp hXm, ⟨F, -B, hP, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · have h2 := coupling_cast (len_swap_left w).symm (len_swap_right w).symm
      (InteractingSLE.Sec7.FlowReflect.IsOptionalHullCoupling.reflect hC)
    refine coupling_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2
    · funext i; rw [xL_swap]
    · funext i; rw [xR_swap]
    · funext i; rw [ρL_swap]
    · funext i; rw [ρR_swap]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · filter_upwards [hT] with ω hω
    exact InteractingSLE.LP.isGeneratingTrace_reflect hω
  · filter_upwards [hae] with ω hω
    exact ⟨frozen_swap hω.1, generated_refl hω.2⟩
  · exact ((measurable_reflStage.comp hXm).prodMk (measurable_reflField.comp hhm)).aemeasurable
  · rw [← hlaw, Measure.map_map measurable_reflPair (hXm.prodMk hhm)]
    rfl

theorem field_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    w.swap.field k = (w.field k).map reflField := by
  rw [← N4_1.coupled_snd' hk (ordered_swap hw), coupled_swap hk hw,
    Measure.map_map measurable_snd measurable_reflPair, ← N4_1.coupled_snd' hk hw,
    Measure.map_map measurable_reflField measurable_snd]
  rfl

theorem ae_good_coupled {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w, N2_3.Good p.1 := by
  obtain ⟨e, X, h, F, B, -, hXm, hC, hreg, hlaw⟩ := isCoupledLaw_data (N4_1.coupled_spec hk hw)
  have hhm : Measurable h := hC.2.1
  have hm : MeasurableSet {p : Stage × HField | N2_3.Good p.1} := measurable_fst N2_3.measurableSet_good
  rw [hlaw, ae_map_iff (hXm.prodMk hhm).aemeasurable hm]
  exact hreg.mono fun ω hω => good_of_regular hω

/-- **The sampled stage commutes with the mirror** for almost every field. -/
theorem sampleStage_swap {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ h ∂w.field k,
      sampleStage (k, w.swap, reflField h) = reflStage (sampleStage (k, w, h)) := by
  have hsamp := N42_1Sampler.sampler_sampleStage
  have hsw : w.swap.ready := IGBlueprint.Lib.N5_4.swap_ready w hw
  have h1 : ∀ᵐ p ∂coupled k w, sampleStage (k, w, p.2) = p.1 := hsamp.2 k hk w hw
  have h2 : ∀ᵐ p ∂coupled k w, sampleStage (k, w.swap, reflField p.2) = reflStage p.1 := by
    have h := hsamp.2 k hk w.swap hsw
    rw [coupled_swap hk.1 hw.1] at h
    exact ae_of_ae_map measurable_reflPair.aemeasurable h
  have h3 := ae_good_coupled hk.1 hw.1
  have h4 : ∀ᵐ p ∂coupled k w, N2_3.Good (reflStage p.1) := by
    have h := ae_good_coupled hk.1 (ordered_swap hw.1)
    rw [coupled_swap hk.1 hw.1] at h
    exact ae_of_ae_map measurable_reflPair.aemeasurable h
  set a : HField → Stage := fun h => sampleStage (k, w.swap, reflField h) with ha
  set b : HField → Stage := fun h => reflStage (sampleStage (k, w, h)) with hb
  have ham : Measurable a := hsamp.1.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_reflField))
  have hbm : Measurable b := measurable_reflStage.comp (hsamp.1.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  set E : Set HField := {h | code (a h) = code (b h) ∧ N2_3.Good (a h) ∧ N2_3.Good (b h)} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_code.comp ham) (measurable_code.comp hbm)).inter
      ((ham N2_3.measurableSet_good).inter (hbm N2_3.measurableSet_good))
  have hEae : ∀ᵐ p ∂coupled k w, p.2 ∈ E := by
    filter_upwards [h1, h2, h3, h4] with p p1 p2 p3 p4
    have e1 : a p.2 = reflStage p.1 := p2
    have e2 : b p.2 = reflStage p.1 := by simp only [hb, p1]
    exact ⟨by rw [e1, e2], e1 ▸ p4, e2 ▸ p4⟩
  have hfin : ∀ᵐ h ∂w.field k, h ∈ E := by
    rw [← N4_1.coupled_snd' hk.1 hw.1]
    exact (ae_map_iff measurable_snd.aemeasurable hEm).2 hEae
  filter_upwards [hfin] with h hh
  obtain ⟨hc, ga, gb⟩ := hh
  calc a h = decode (code (a h)) := (decode_code ga).symm
    _ = decode (code (b h)) := by rw [hc]
    _ = b h := decode_code gb

end IGBlueprint.Lib.N9_4Mirror
