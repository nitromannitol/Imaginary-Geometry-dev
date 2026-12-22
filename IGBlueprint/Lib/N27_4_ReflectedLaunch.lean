import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4_FlatLift

/-!
# Node 27.4: the reflected chart is a valid launch (card 44)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem reflected_launch {W : Word} (hw : W.ready) {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (Metric.ball 0 4)) (hi : InjOn G (Metric.ball 0 4))
    (hp : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ))
    (h0 : G 0 = 0) (hH : MapsTo G (halfDisk 4) H)
    (hr : ∀ x ∈ Ioo (-4 : ℝ) 4, (G x).im = 0)
    (hm : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-4) 4)) :
    ∃ α : ℂ → ℝ, Lift (Metric.ball 0 4) G α ∧ (∀ x ∈ Ioo (-4 : ℝ) 4, α x = 0) ∧
      (∀ z ∈ halfDisk 2, α z = vertDerivArgLift (deriv G) z) ∧
      (Launch.mk W (pt ∘ G ∘ value) α).valid (N6_3Nest.semiNest 1) := by
  obtain ⟨α, hl, hreal, hvert⟩ := flat_lift hd hi hp
  refine ⟨α, hl, hreal, hvert, ?_⟩
  have hcap : (N6_3Nest.semiNest 1).outer.inside = hCap 3 := by
    change hCap (3 * 1) = hCap 3
    rw [mul_one]
  have hflat : (N6_3Nest.semiNest 1).outer.flat = Icc (-3 : ℝ) 3 := by
    change Icc (-(3 * 1) : ℝ) (3 * 1) = Icc (-3 : ℝ) 3
    rw [mul_one]
  have hop : IsOpen (halfDisk 3) := N26_2.isOpen_halfDisk 3
  have hU : onSphere (hCap 3) = pt '' halfDisk 3 := N6_3Nest.onSphere_hCap 3
  have hpts : points (hCap 3) = halfDisk 3 := hop.interior_eq
  have h34 : closure (halfDisk 3) ⊆ Metric.ball (0 : ℂ) 4 :=
    (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by norm_num))
  have hsub : halfDisk 3 ⊆ Metric.ball (0 : ℂ) 4 := subset_closure.trans h34
  have hcpt : IsCompact (closure (halfDisk 3)) :=
    (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  have hclU : closure (onSphere (hCap 3)) ⊆ pt '' closure (halfDisk 3) := by
    rw [hU]
    exact closure_minimal (image_mono subset_closure)
      (hcpt.image OnePoint.continuous_coe).isClosed
  have hcoord : localCoord (pt ∘ G ∘ value) = G := rfl
  have hinj : ∀ a b : ℂ, pt a = pt b → a = b := fun a b h => OnePoint.coe_injective h
  unfold Launch.valid
  dsimp only
  rw [hcap, hflat, hpts, hcoord]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pt (G 0) = pt 0
    rw [h0]
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := hclU hs
    have h1 : ContinuousAt value (pt z) := SphereRiemann.continuousAt_value z
    have h2 : ContinuousAt G (value (pt z)) :=
      hd.continuousOn.continuousAt (isOpen_ball.mem_nhds (h34 hz))
    exact (OnePoint.continuous_coe.continuousAt.comp (h2.comp h1)).continuousWithinAt
  · intro s hs t ht he
    obtain ⟨a, ha, rfl⟩ := hclU hs
    obtain ⟨b, hb, rfl⟩ := hclU ht
    have h1 : G a = G b := hinj _ _ he
    rw [hi (h34 ha) (h34 hb) h1]
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨G z, hH (show z ∈ halfDisk 4 from ⟨hz.1, hsub hz⟩), rfl⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨z, _, rfl⟩ := hclU hs
    exact OnePoint.coe_ne_infty _ he
  · exact hd.mono hsub
  · exact ⟨hl.1.mono hsub, fun z hz => hl.2 z (hsub hz)⟩
  · refine hm.mono fun x hx => ?_
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    have hx4 : x ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    change pt (G x) = pt (((G x).re : ℝ) : ℂ)
    exact congrArg pt (Complex.ext (by simp) (by simpa using hr x hx4))

end IGBlueprint.Lib.N27_4
