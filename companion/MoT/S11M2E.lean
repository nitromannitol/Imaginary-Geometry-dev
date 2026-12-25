import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.Anc3Def
import MoT.SrfGroup

/-!
# 11.M2 and 11.Y: the rule of additions in the fixed chart, read from `EdgeRule`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc

theorem chart_id {J : Set ℝ} (hJ : IsOpen J) : EdgeChart id hWin hWin J J id :=
  ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩,
    fun x hx => ⟨hx, (continuous_id.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds⟩⟩

/-- `ν_{h+u} = e^{γu/2} ν_h` on every Borel set. -/
theorem rule_id {γ : ℝ} {J : Set ℝ} (hJ : IsOpen J) {h : HField} (H : EdgeRule γ hWin J h) (h0 : qLenOn γ J h Jᶜ = 0)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine J)) {B : Set ℝ} (hB : MeasurableSet B) :
    qLenOn γ J (h + regular hWin u) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂qLenOn γ J h := by
  obtain ⟨h1, -, h3⟩ := H u hu hWin id J id (chart_id hJ)
  rw [chg_id] at h1
  simp only [chg_id, edgeLen_half, image_id] at h3
  have h1' : qLenOn γ J (h + regular hWin u) Jᶜ = 0 := by have := h1.1; rwa [edgeLen_half] at this
  have h4 := h3 (B ∩ J) inter_subset_right (hB.inter hJ.measurableSet)
  have e1 : qLenOn γ J (h + regular hWin u) B = qLenOn γ J (h + regular hWin u) (B ∩ J) := by
    rw [inter_comm]; exact (Measure.measure_inter_eq_of_ae h1').symm
  rw [e1, h4]
  refine setLIntegral_congr ?_
  exact inter_ae_eq_left_of_ae_eq_univ (eventuallyEq_univ.2 h0)

/-- A constant. -/
theorem rule_const {γ : ℝ} {J : Set ℝ} (hJ : IsOpen J) {h : HField} (H : EdgeRule γ hWin J h) (h0 : qLenOn γ J h Jᶜ = 0)
    (c : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    qLenOn γ J (shift h c) B = ENNReal.ofReal (Real.exp (γ / 2 * c)) * qLenOn γ J h B := by
  rw [shift, rule_id hJ H h0 continuousOn_const hB, setLIntegral_const]

end MoT.S11M2
