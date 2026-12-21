import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N2_3Couple
import InteractingSLE.Spec.Sec7.Lemma725RefFullDil

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib InteractingSLE
open N61_1 InteractingSLE.Sec7.Dilation InteractingSLE.Sec7.Lemma725RefFull

private theorem coupling_reindex {k : ℝ} {nL nR mL mR : ℕ} (hL : nL = mL) (hR : nR = mR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {H : Ω → HField}
    (h : IsOptionalHullCoupling k xL xR ρL ρR P F W VL VR B ζ H) :
    IsOptionalHullCoupling k (fun i => xL (Fin.cast hL.symm i)) (fun i => xR (Fin.cast hR.symm i))
      (fun i => ρL (Fin.cast hL.symm i)) (fun i => ρR (Fin.cast hR.symm i))
      P F W (fun i => VL (Fin.cast hL.symm i)) (fun i => VR (Fin.cast hR.symm i)) B ζ H := by
  subst hL hR
  exact h

/-- Dilation transports the entire actual coupled stage and field law. -/
theorem coupled_dilation {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {c : ℝ≥0} (hc : c ≠ 0) :
    (coupled k w).map (fun x => (sdil c x.1,dilField (inv_pos.2 (sqrt_pos_of_ne hc)) x.2)) =
      coupled k (wdil (√(c : ℝ))⁻¹ w) := by
  have ha : 0 < (√(c : ℝ))⁻¹ := inv_pos.2 (sqrt_pos_of_ne hc)
  let v := wdil (√(c : ℝ))⁻¹ w
  obtain ⟨e,X,H,⟨hXm,⟨F,B,hP,hC,hG⟩,hgood⟩,hLaw,he⟩ := N4_1.coupled_spec hk hw
  let Z := fun ω => sdil c (X ω)
  let G := fun ω => dilField ha (H ω)
  have hZm := (measurable_sdil hc).comp hXm
  have hGm := (measurable_dilField ha).comp hC.2.1
  have hC' := coupling_reindex (length_left (√(c : ℝ))⁻¹ w) (length_right (√(c : ℝ))⁻¹ w)
    (InteractingSLE.Sec7.Lemma725RefFull.IsOptionalHullCoupling.dilate hc hC)
  have hC'' : SignedCoupling k v e.law (dilFiltration c F) Z (dilProc c B) G := by
    refine ⟨hP,?_,?_⟩
    · unfold v
      rw [xL_wdil,xR_wdil,ρL_wdil,ρR_wdil]
      exact hC'
    · filter_upwards [hgood] with ω h
      exact (generated_sdil hc h.2).1
  have hcompleted : CompletedCoupling k v e.law Z G := by
    refine ⟨hZm,⟨_,_,hC''⟩,?_⟩
    filter_upwards [hgood] with ω h
    exact ⟨frozen_sdil hc h.1,generated_sdil hc h.2⟩
  have hL : IsCoupledLaw k v (e.law.map fun ω => (Z ω,G ω)) :=
    ⟨e,Z,G,hcompleted,(hZm.prodMk hGm).aemeasurable,rfl⟩
  have hEq := N2_3.isCoupledLaw_unique hk (ordered_wdil ha hw) hL (N4_1.coupled_spec hk (ordered_wdil ha hw))
  change _ = coupled k v
  have hm : Measurable (fun x : Stage × HField => (sdil c x.1,dilField ha x.2)) :=
    (measurable_sdil hc).prodMap (measurable_dilField ha)
  rw [←hEq,←he,Measure.map_map hm (hXm.prodMk hC.2.1)]
  rfl

/-- The paired path-field law is covariant under a positive real dilation. -/
theorem paired_dilation {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {c : ℝ≥0} (hc : c ≠ 0) :
    (paired k w).map (fun x => (x.1.map (dilation (√(c : ℝ))⁻¹),dilField (inv_pos.2 (sqrt_pos_of_ne hc)) x.2)) =
      paired k (wdil (√(c : ℝ))⁻¹ w) := by
  have ha : 0 < (√(c : ℝ))⁻¹ := inv_pos.2 (sqrt_pos_of_ne hc)
  have h1 := N4_1.aemeasurable_pathPair hk hw
  have hd : Measurable (fun x : Stage × HField => (sdil c x.1,dilField ha x.2)) :=
    (measurable_sdil hc).prodMap (measurable_dilField ha)
  have h2 := N4_1.aemeasurable_pathPair hk (ordered_wdil ha hw)
  have h3 : Measurable (fun x : Curve × HField => (x.1.map (dilation (√(c : ℝ))⁻¹),dilField ha x.2)) :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable.prodMap (measurable_dilField ha)
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable h3.aemeasurable h1,←coupled_dilation hk hw hc]
  rw [←coupled_dilation hk hw hc] at h2
  rw [AEMeasurable.map_map_of_aemeasurable h2 hd.aemeasurable]
  obtain ⟨e,X,H,⟨_,_,hgood⟩,hLaw,he⟩ := N4_1.coupled_spec hk hw
  have hm₁ := h3.aemeasurable.comp_aemeasurable h1
  have hm₂ := h2.comp_aemeasurable hd.aemeasurable
  rw [←he] at hm₁ hm₂ ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm₁ hLaw,AEMeasurable.map_map_of_aemeasurable hm₂ hLaw]
  refine Measure.map_congr ?_
  filter_upwards [hgood] with ω h
  exact Prod.ext (path_sdil hc h.2).symm rfl

end IGBlueprint.Lib.N5_3
