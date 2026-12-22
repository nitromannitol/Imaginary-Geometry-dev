import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_WallTest

/-! A conformal map with real values on an interval gives a valid launch (Node 27.4, card 155). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem wall_launch {N : Nest} (hN : N.valid) {r : ℝ} (hr : 0 < r)
    (hn : N.outer.flat ⊆ Ioo (-r) r) {F : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hh : MapsTo F H H)
    (hl : Lift H F α) (ht : Tendsto F (𝓝[H] (0 : ℂ)) (𝓝 0))
    (hb : WallTest r F) {w : Word} (hw : w.ready) :
    let L := Launch.mk w (wallEmbed F) α
    L.valid N ∧ EqOn (localCoord L.embed) F H ∧
      ∀ z ∈ closure (onSphere N.outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (F u)) (𝓝[H] (value z)) (𝓝 (L.embed z)) := by
  intro L
  have hlim := wallTest_limit hd.continuousOn hh hb
  have hext : ∀ x ∈ Ioo (-r) r, ∃ δ > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧ EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H) := by
    intro x hx
    have hxr : |x| < r := abs_lt.2 ⟨hx.1, hx.2⟩
    have hδ : 0 < r - |x| := sub_pos.2 hxr
    obtain ⟨G, g1, g2, g3⟩ := N62_4.reflection_of_im_limit (P := F) (x := x) hδ
      (hd.mono inter_subset_right) (fun y hy => by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at hy
        have h1 : |y| < r := by
          have h2 := abs_sub_abs_le_abs_sub y x
          linarith
        exact hlim y ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩)
    exact ⟨r - |x|, hδ, G, g1, g2, g3, fun z hz => by rw [g2 hz]; exact hh hz.2,
      (hi.mono inter_subset_right).congr g2.symm⟩
  obtain ⟨v1, v2, -, v4⟩ :=
    N4_6LaunchGeometry.reflected_launch_valid hN hd hi hh hl hn hext ht hw
  exact ⟨v1, v2, v4⟩

end IGBlueprint.Lib.N27_4
