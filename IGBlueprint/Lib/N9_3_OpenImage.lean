import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass

/-! 9.3/25. A live chart is conformal onto a region of the half-plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem isRegion_half : IsRegion half := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const Complex.continuous_im), ?_⟩
  exact ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩).image _
    OnePoint.continuous_coe.continuousOn

theorem isOpen_H' : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im

/-- An injective holomorphic function on the half-plane is open. -/
theorem isOpen_image_H {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ QuantumZipper.H)
    (hi : InjOn φ QuantumZipper.H) {W : Set ℂ} (hW : IsOpen W) (hs : W ⊆ QuantumZipper.H) :
    IsOpen (φ '' W) := by
  rcases (hd.analyticOnNhd isOpen_H').is_constant_or_isOpen
    (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
  · have h1 : Complex.I ∈ QuantumZipper.H := by simp [QuantumZipper.H]
    have h2 : 2 * Complex.I ∈ QuantumZipper.H := by simp [QuantumZipper.H]
    have h3 := hi h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    exact absurd (congrArg Complex.im h3) (by norm_num)
  · exact h W hs hW

theorem OpenImage {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hg : N7_3Geometry.CursorGeom k s u h c) (hd : c.done = false) :
    (∃ V : Region, Extended c.chart half V ∧ V ⊆ half) ∧
    MapsTo c.chart (closure half) (closure half) ∧
    MapsTo c.chart (closure s.physicalRay) (closure s.physicalRay) := by
  obtain ⟨y, α, _, hc, hm, hdiff, hinj, himg, _, _, _, _, hfwd, _⟩ := hg.chart_spec hd
  have hfin : ∀ z ∈ QuantumZipper.H, c.chart (pt z) = pt (localCoord c.chart z) := fun z hz =>
    (N17_2Chart.pt_value (hg.finite_on_cl hd z (le_of_lt hz))).symm
  have himage : c.chart '' half = pt '' (localCoord c.chart '' QuantumZipper.H) := by
    show c.chart '' (pt '' QuantumZipper.H) = _
    rw [image_image, image_image]
    exact image_congr hfin
  have hsub : localCoord c.chart '' QuantumZipper.H ⊆ QuantumZipper.H := by
    rw [himg]; exact sdiff_subset
  have hVs : c.chart '' half ⊆ half := by
    rw [himage]; exact image_mono hsub
  have hhalf : half ⊆ closure half := subset_closure
  refine ⟨⟨c.chart '' half, ⟨⟨isRegion_half, ⟨?_, isRegion_half.2.image _ (hc.mono hhalf)⟩,
    ?_, hc.mono hhalf, ?_⟩, hc⟩, hVs⟩, hm, ?_⟩
  · rw [himage]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_H hdiff hinj isOpen_H' Subset.rfl)
  · refine InjOn.bijOn_image ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    exact congrArg pt (hinj hz hw (congrArg value hzw))
  · rintro z ⟨w, hw, hwz⟩ _
    have : w = z := OnePoint.coe_injective hwz
    exact hdiff.differentiableAt (isOpen_H'.mem_nhds (this ▸ hw))
  · have hray : closure s.physicalRay ⊆ closure half :=
      closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact N4_5J.realPt_mem_closure x) isClosed_closure
    refine MapsTo.closure_of_continuousOn ?_ (hc.mono hray)
    rintro _ ⟨x, hx, rfl⟩
    exact hfwd x hx

end IGBlueprint.Lib.N9_3
