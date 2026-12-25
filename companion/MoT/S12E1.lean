import MoT.S12E1I
import MoT.S12E1J

/-!
# 12-E1: two configurations with the same chains: the maps of the arcs which preserve length agree on intersections

text §12.2, proof of Lemma 12.2, `paper/parts/16-inverse.tex` lines 183 to 215. Deterministic.
"The same data" is `x.sides γ = y.sides γ`, the hypothesis of `anc_12_2`. More than the plan asks: the
components correspond (`PieceMatch`), with the values of `φ` on their boundaries, which is what 12-E2 pastes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc

namespace MoT.S12E1

/-- **12-E1.** Two configurations of §12.2 with the same two ordered chains. The maps of the chord and of the two
real rays which preserve the lengths agree on the intersections: they are one homeomorphism `φ` of the union of the
three arcs, ends included. The components correspond, and on their boundaries `φ` is the change of charts. -/
theorem arcs_match {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} (hx : Weldable γ R x)
    (hy : Weldable γ R' y) (h : x.sides γ = y.sides γ) :
    ∃ (φ : SphereMap) (τ ρ : ℝ → ℝ), ArcMatch x y φ τ ρ ∧ PieceMatch γ x y φ := by
  have hl := exists_lists hx hy h
  have hX := arc_all hx none
  have hY := arc_all hy none
  have hT := total_eq hx hy hl none
  refine ⟨glue x y, sh x y none, rho x y, ?_, fun s => ?_⟩
  · exact
      { cont := glue_cont hx hy hl
        bij := glue_bij hx hy hl
        zero := glue_zero hx hy hl
        top := glue_top hx hy hl
        time_mono := sh_mono hx hy hl none
        time_cont := shift_cont hX hY hT
        time_onto := shift_onto hX hY hT
        chord := fun t ht => glue_run hx hy hl none ht
        seam := fun t ht => by
          have h1 := (shift_spec hX hY hT ht).2
          rw [len, len, N_chord, N_chord] at h1
          exact h1
        real_mono := rho_mono hx hy hl
        real_cont := (rho_mono hx hy hl).monotone.continuous_of_surjective (rho_onto hx hy hl)
        real_onto := rho_onto hx hy hl
        real_zero := rho_zero hx hy hl
        real := rho_glue hx hy hl
        ray := fun s a ha => rho_ray hx hy hl s ha
        seam_map := glue_seam hx hy hl
        ray_map := rho_map hx hy hl }
  · obtain ⟨J, P, Q, hL⟩ := hl s
    exact ⟨J, P, Q, fun m hm => ⟨hL.left m hm, hL.right m hm, hL.field m hm, glue_piece hx hy hl hL hm⟩,
      hL.allL, hL.allR, hL.injL, hL.injR⟩

end MoT.S12E1
