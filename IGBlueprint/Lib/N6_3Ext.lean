import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N6_3Inv

/-!
# Node 6.3: the folded zipping chart is the explicit unzipping chart

On a generated stage of infinite lifetime the unzipping map has a continuous extension
(`N6_3Inv.ext_inv_stage`). So `zipChart`, the extension chosen by `Classical.epsilon`, is
determined on the closed upper half, and the folded zipping chart is the explicit chart
`N6_3Inv.uzChart` of the driver (`foldChart_zipChart`). The reading `foldRead` of 6.3 is then
explicit in the driver (`foldRead_eq_uz`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

/-- The unzipping map of a generated stage of infinite lifetime has a continuous extension. -/
theorem ext_unzip {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt (a.unzip t z) := by
  obtain ⟨f, hf, hfz⟩ := N6_3Inv.ext_inv_stage hW hw0 hg hl ht
  exact ⟨f, hf.continuousOn, hfz⟩

/-- `hext` along a run: almost surely, on an infinite lifetime. -/
theorem ext_unzip_runs {K : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs K w e.law X) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt ((X ω).unzip t z) := by
  filter_upwards [N6_3Inv.ext_inv_runs hR ht] with ω h hl
  obtain ⟨f, hf, hfz⟩ := h hl
  exact ⟨f, hf.continuousOn, hfz⟩

/-- **The folded zipping chart is the explicit unzipping chart.** -/
theorem foldChart_zipChart {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    foldChart (a.zipChart t) = N6_3Inv.uzChart a.toDrive.realDriver t := by
  have hs := Classical.epsilon_spec (ext_unzip hW hw0 hg hl ht)
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  exact N6_3Inv.comp_foldS_eq (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ) hcW hW0
    (NNReal.coe_pos.2 ht) hs.1 hs.2

/-- **The reading of 6.3 is explicit in the driver.** -/
theorem foldRead_eq_uz {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) (x : Curve) :
    foldRead t a x = x.rev.map (N6_3Inv.uzChart a.toDrive.realDriver t) := by
  show x.rev.map (foldChart (a.zipChart t)) = _
  rw [foldChart_zipChart hW hw0 hg hl ht]

end IGBlueprint.Lib.N6_3
