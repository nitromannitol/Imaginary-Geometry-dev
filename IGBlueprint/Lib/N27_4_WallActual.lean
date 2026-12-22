import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N27_4_RefSample
import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_WallIdentify
import IGBlueprint.Lib.N27_4_WallLaunch
import IGBlueprint.Lib.N27_4_WallLift
import IGBlueprint.Lib.N27_4_WallOrigin
import IGBlueprint.Lib.N27_4_WallTest

/-! The launch after a cut is valid and is read by the transition map (Node 27.4, card 161). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem wall_actual {N : Nest} (hN : N.valid) {r : ℝ} (hr : 0 < r)
    (hn : N.outer.flat ⊆ Ioo (-r) r) {a : Stage} (ha : InnerStage a)
    {s : ℝ≥0} (hs : 0 < s) (hh : IsHPHull (fillH (a.track s)))
    {f F : ℂ → ℂ} {α : ℂ → ℝ} {x : ℝ} (hd : DifferentiableOn ℂ f H)
    (hi : InjOn f H) (hl : Lift H f α) (hf : MapsTo f H (H \ fillH (a.track s)))
    (hc : ContinuousOn F QuantumZipper.Hbar) (he : EqOn F f H)
    (ht : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (a.η s)))
    (hb : WallTest r (cutTransition a s f x)) {w : Word} (hw : (a.reword w s).ready) :
    let T := cutTransition a s f x
    let L := postCutLaunch w a s f F α x
    L.valid N ∧ EqOn (localCoord L.embed) T H ∧
      ∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (T u)) (𝓝[H] (value z)) (𝓝 (L.embed z)) := by
  intro T L
  obtain ⟨t1, t2, t3, t4⟩ := cutTransition_analytic hh hd hi hl hf x
  have t5 := cutTransition_zero ha hs hf ht
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩, w2, w3⟩ :=
    wall_launch hN hr hn t1 t2 t3 t4 t5 hb hw
  have hU := closure_outer_subset hN
  have e : EqOn (postCutEmbed a s F x) (wallEmbed (cutTransition a s f x)) (closure half) :=
    wall_identify hh hc he hf t5
  have e0 := e.mono hU
  have el : EqOn (localCoord (postCutEmbed a s F x))
      (localCoord (wallEmbed (cutTransition a s f x))) (points N.outer.inside) := fun z hz =>
    congrArg value (e0 (subset_closure ⟨z, hz, rfl⟩))
  have ew : ∀ y : ℝ, L.wall y =
      (Launch.mk (a.reword w s) (wallEmbed (cutTransition a s f x)) (postCutArg a s f α x)).wall y :=
    fun y => congrArg (fun p => (value p).re) (e (N19_2.realPt_mem_closure y))
  refine ⟨⟨v1, ?_, v3.congr e0, v4.congr e0.symm, fun p hp => ?_, ?_, v7.congr el,
    ⟨v8.1, fun z hz => ?_⟩, fun y hy y' hy' h => ?_, fun y hy => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · exact (e (N14_1.mem_closure_half_of_im Complex.zero_im.ge)).trans v2
  · change postCutEmbed a s F x p ∈ half
    rw [e0 (subset_closure hp)]
    exact v5 hp
  · change pole ∉ postCutEmbed a s F x '' closure (onSphere N.outer.inside)
    rw [e0.image_eq]
    exact v6
  · change ArgOf (postCutArg a s f α x z) (deriv (localCoord (postCutEmbed a s F x)) z)
    rw [(Filter.eventuallyEq_of_mem (N.outer.inside.isOpen.mem_nhds hz) el).deriv_eq]
    exact v8.2 z hz
  · have h1 := v9 hy hy' h
    rw [ew y, ew y']
    exact h1
  · exact (e (N19_2.realPt_mem_closure y)).trans ((v10 y hy).trans (congrArg realPt (ew y).symm))
  · exact (congrArg value (e (subset_closure ⟨z, hz, rfl⟩))).trans (w2 hz)
  · refine ⟨(w3 z hz).1, ?_⟩
    change Tendsto (fun u => pt (T u)) (𝓝[H] (value z)) (𝓝 (postCutEmbed a s F x z))
    rw [e0 hz]
    exact (w3 z hz).2

end IGBlueprint.Lib.N27_4
