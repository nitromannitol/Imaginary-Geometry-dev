import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_FaceInverse

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

def faceMap (F : ℂ → ℂ) (p : ℂ) (U : Set ℂ) : Prop :=
  F 0 = p ∧ ContinuousOn F (closure IGBlueprint.H) ∧ InjOn F (closure IGBlueprint.H) ∧
    DifferentiableOn ℂ F IGBlueprint.H ∧
    (∀ w ∈ closure IGBlueprint.H, F w ∈ closure U ∧ (F w ∈ U ↔ 0 < w.im)) ∧
    ∀ z : ℕ → ℂ, Tendsto z atTop (𝓝 p) → (∀ᶠ n in atTop, z n ∈ U) →
      ∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 0) ∧
        (∀ n, 0 < (w n).im) ∧ ∀ᶠ n in atTop, F (w n) = z n

theorem FaceMap {Γ U : Set ℂ} {p b : ℂ} (hJ : JordanMap.IsJordanCurve Γ) (hU : jordanIn Γ = U)
    (ha : p ∈ Γ) (hb : b ∈ Γ) (hn : p ≠ b) :
    ∃ F, faceMap F p U := by
  have h := N25_6.exists_two_ended_jordan_chart hJ ha hb hn
  simp only [hU] at h
  obtain ⟨G, hGc, hGi, hGim, hG0, -, hGconf⟩ := h
  obtain ⟨hfin, hfc, hfi⟩ := N5_4.coord_on_closed_half hGc hGi hGim
  have hcl : closure IGBlueprint.H = QuantumZipper.Hbar := Complex.closure_setOfPred_lt_im 0
  have h0H : (0 : ℂ) ∈ QuantumZipper.Hbar := show (0 : ℝ) ≤ (0 : ℂ).im by simp
  have hF0 : localCoord G 0 = p := OnePoint.coe_injective ((hfin 0 h0H).symm.trans hG0)
  have himg : ∀ w ∈ QuantumZipper.Hbar, localCoord G w ∈ closure U := fun w hw => by
    have hm : G (pt w) ∈ pt '' closure U :=
      hGim ▸ mem_image_of_mem G (N4_5.pt_mem_closure_half hw)
    rw [hfin w hw] at hm
    obtain ⟨v, hv, he⟩ := hm
    have he' : v = localCoord G w := OnePoint.coe_injective he
    exact he' ▸ hv
  have hHbar : ∀ w : ℂ, 0 < w.im → w ∈ QuantumZipper.Hbar := fun w hw => show 0 ≤ w.im from hw.le
  refine ⟨localCoord G, hF0, hcl ▸ hfc, hcl ▸ hfi, hGconf.1, fun w hw => ?_, fun z hz hzU => ?_⟩
  · rw [hcl] at hw
    refine ⟨himg w hw, fun h => ?_, fun h => hGconf.2.mapsTo h⟩
    obtain ⟨v, hv, he⟩ := hGconf.2.surjOn h
    have hv' : 0 < v.im := hv
    have : v = w := hfi (hHbar v hv') hw he
    exact this ▸ hv'
  · have hex : ∀ n, ∃ w : ℂ, 0 < w.im ∧ (z n ∈ U → localCoord G w = z n) := fun n => by
      by_cases h : z n ∈ U
      · obtain ⟨v, hv, he⟩ := hGconf.2.surjOn h
        exact ⟨v, hv, fun _ => he⟩
      · exact ⟨Complex.I, by simp, fun h' => absurd h' h⟩
    choose w hw hwF using hex
    have heq : ∀ᶠ n in atTop, localCoord G (w n) = z n := hzU.mono fun n hn => hwF n hn
    refine ⟨w, ?_, hw, heq⟩
    refine FaceInverse (p := p) hGc hGi hG0 (Eventually.of_forall hw) ?_
    refine ((OnePoint.continuous_coe.tendsto p).comp hz).congr' (heq.mono fun n hn => ?_)
    show pt (z n) = G (pt (w n))
    rw [hfin _ (hHbar _ (hw n)), hn]

end IGBlueprint.Lib.N27_1
