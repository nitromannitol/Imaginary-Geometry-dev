import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N37_3Opening
import InteractingSLE.Spec.Sec7.Lemma725RefFullDil

/-! # Dilation of the coupled law

The image of the coupled law of a word under a dilation is the coupled law of the dilated word. For
an adjacent word this is the same word. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N61_1
open InteractingSLE.Sec7.Dilation (dilPath dilProc dilFiltration)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

theorem coupling_reindex {κ : ℝ} {nL nR mL mR : ℕ} (hL : nL = mL) (hR : nR = mR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling κ (fun i => xL (Fin.cast hL.symm i))
      (fun i => xR (Fin.cast hR.symm i)) (fun i => ρL (Fin.cast hL.symm i))
      (fun i => ρR (Fin.cast hR.symm i)) P 𝓕 W (fun i => VL (Fin.cast hL.symm i))
      (fun i => VR (Fin.cast hR.symm i)) B ζ h := by
  subst hL hR
  exact hC

/-- **The dilated coupled law.** -/
theorem coupled_dil {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {c : ℝ≥0} (hc : c ≠ 0)
    (hk : 0 < (√(c : ℝ))⁻¹) :
    (coupled q w).map (fun p => (sdil c p.1, dilField hk p.2)) =
      coupled q (wdil (√(c : ℝ))⁻¹ w) := by
  obtain ⟨e, X, h, ⟨hX, ⟨F, B, hP, hC, hg⟩, hae⟩, -, hlaw⟩ := N37_3.coupled_spec hq hw
  have hhm : Measurable h := hC.2.1
  have hXh : Measurable fun ω => (X ω, h ω) := hX.prodMk hhm
  have hS : Measurable (fun p : Stage × HField => (sdil c p.1, dilField hk p.2)) :=
    ((measurable_sdil hc).comp measurable_fst).prodMk ((measurable_dilField hk).comp measurable_snd)
  have hC' := coupling_reindex (length_left (√(c : ℝ))⁻¹ w) (length_right (√(c : ℝ))⁻¹ w)
    (InteractingSLE.Sec7.Lemma725RefFull.IsOptionalHullCoupling.dilate hc hC)
  refine (n2_3.1 q hq _ (ordered_wdil hk hw)).1.unique
    ⟨e, fun ω => sdil c (X ω), fun ω => dilField hk (h ω), ⟨(measurable_sdil hc).comp hX,
      ⟨dilFiltration c F, dilProc c B, hP, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    (N37_3.coupled_spec hq (ordered_wdil hk hw))
  · rw [xL_wdil, xR_wdil, ρL_wdil, ρR_wdil]
    exact hC'
  · filter_upwards [hae] with ω h
    exact (generated_sdil hc h.2).1
  · filter_upwards [hae] with ω h
    exact ⟨frozen_sdil hc h.1, generated_sdil hc h.2⟩
  · exact (hS.comp hXh).aemeasurable
  · rw [← hlaw, Measure.map_map hS hXh]
    rfl

/-- **The dilated pair law.** -/
theorem paired_dil {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {k : ℝ} (hk : 0 < k) :
    (paired q w).map (fun p => (p.1.map (dilation k), dilField hk p.2)) =
      paired q (wdil k w) := by
  obtain ⟨c, hc, hck⟩ : ∃ c : ℝ≥0, c ≠ 0 ∧ (√(c : ℝ))⁻¹ = k := by
    refine ⟨⟨k⁻¹ ^ 2, sq_nonneg _⟩, ?_, ?_⟩
    · intro h
      have := congrArg NNReal.toReal h
      have h2 : k⁻¹ ^ 2 = 0 := this
      have : k⁻¹ ≠ 0 := inv_ne_zero hk.ne'
      exact this (pow_eq_zero_iff two_ne_zero |>.1 h2)
    · show (√(k⁻¹ ^ 2))⁻¹ = k
      rw [Real.sqrt_sq (inv_nonneg.2 hk.le), inv_inv]
  subst hck
  have hD : Measurable (fun p : Curve × HField =>
      (p.1.map (dilation (√(c : ℝ))⁻¹), dilField hk p.2)) :=
    ((measurable_cmap (continuous_dilation hk.ne')).comp measurable_fst).prodMk
      ((measurable_dilField hk).comp measurable_snd)
  have hS : Measurable (fun p : Stage × HField => (sdil c p.1, dilField hk p.2)) :=
    ((measurable_sdil hc).comp measurable_fst).prodMk ((measurable_dilField hk).comp measurable_snd)
  have hp := N37_3.aemeasurable_pathPair hq hw
  have hp' := N37_3.aemeasurable_pathPair hq (ordered_wdil hk hw)
  unfold paired
  rw [← coupled_dil hq hw hc hk] at hp' ⊢
  obtain ⟨e, X, h, ⟨hX, ⟨F, B, hP, hC, hg⟩, hae⟩, hm, hlaw⟩ := N37_3.coupled_spec hq hw
  have hhm : Measurable h := hC.2.1
  have hXh : Measurable fun ω => (X ω, h ω) := hX.prodMk hhm
  rw [← hlaw] at hp hp' ⊢
  rw [Measure.map_map hS hXh] at hp' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hD.aemeasurable hp,
    AEMeasurable.map_map_of_aemeasurable (hD.comp_aemeasurable hp) hXh.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hp' (hS.comp hXh).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hae] with ω ha
  show ((X ω).path.map _, _) = ((sdil c (X ω)).path, _)
  rw [path_sdil hc ha.2]
  rfl

theorem wdil_adjacent (k l r : ℝ) : wdil k (Word.adjacent l r) = Word.adjacent l r := by
  simp [wdil, Word.adjacent]

end IGBlueprint.Lib.ExtWangWuLevel
