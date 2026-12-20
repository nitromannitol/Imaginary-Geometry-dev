import IGBlueprint.Lib.N5_3PairedDilation
import IGBlueprint.Lib.N5_3PocketField

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull InteractingSLE.Sec7.Dilation

/-- The actual graph associated with a dilated force word is the spatial
dilation of the original field graph, with the correspondingly dilated
field, almost surely for the original field law. -/
theorem graphPath_dilation {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ H ∂w.field k, graphPath k (N61_1.wdil a w) (dilField ha H) =
      (graphPath k w H).map (dilation a) := by
  let c : ℝ≥0 := ⟨a⁻¹^2,sq_nonneg _⟩
  have hc : c ≠ 0 := by
    rw [ne_eq,←NNReal.coe_eq_zero]
    show a⁻¹^2 ≠ 0
    positivity
  have hscale : (√(c : ℝ))⁻¹ = a := by
    show (√(a⁻¹^2))⁻¹ = a
    rw [Real.sqrt_sq (inv_nonneg.2 ha.le),inv_inv]
  have hpair := paired_dilation hk hw hc
  have hf : (fun x : Curve × HField =>
    (x.1.map (dilation (√(c : ℝ))⁻¹),dilField (inv_pos.2 (sqrt_pos_of_ne hc)) x.2)) =
    (fun x => (x.1.map (dilation a),dilField ha x.2)) := by
    have he {r s : ℝ} (h : r = s) (hr : 0 < r) (hs : 0 < s) : dilField hr = dilField hs := by subst s; rfl
    funext x
    apply Prod.ext
    · change x.1.map (dilation (√(c : ℝ))⁻¹) = x.1.map (dilation a)
      rw [hscale]
    · exact congrFun (he hscale (inv_pos.2 (sqrt_pos_of_ne hc)) ha) x.2
  rw [hf,hscale] at hpair
  have hg₁ : FieldGraph k w (graphPath k w) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk hw)
  have hg₂ : FieldGraph k (N61_1.wdil a w) (graphPath k (N61_1.wdil a w)) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk (N61_1.ordered_wdil ha hw))
  have hmap : Measurable (fun x : Curve × HField => (x.1.map (dilation a),dilField ha x.2)) :=
    (N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable.prodMap (measurable_dilField ha)
  have h₂ := hg₂.2
  rw [←hpair] at h₂
  have h₂' := ae_of_ae_map hmap.aemeasurable h₂
  have he : ∀ᵐ p ∂paired k w, graphPath k (N61_1.wdil a w) (dilField ha p.2) =
      (graphPath k w p.2).map (dilation a) := by
    filter_upwards [hg₁.2,h₂'] with p hp hq
    change graphPath k (N61_1.wdil a w) (dilField ha p.2) = p.1.map (dilation a) at hq
    rw [hp,hq]
  rw [←N4_1.paired_snd' hk hw]
  have hm : MeasurableSet {H : HField | graphPath k (N61_1.wdil a w) (dilField ha H) =
      (graphPath k w H).map (dilation a)} :=
    measurableSet_eq_fun (hg₂.1.comp (measurable_dilField ha))
      ((N17_2Chart.continuous_mapCurve (N61_1.continuous_dilation ha.ne')).measurable.comp hg₁.1)
  exact (ae_map_iff measurable_snd.aemeasurable hm).2 he

end IGBlueprint.Lib.N5_3
