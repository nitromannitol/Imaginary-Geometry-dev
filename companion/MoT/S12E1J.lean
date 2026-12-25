import MoT.S12E1H

/-!
# 12-E1, part J: the map on the boundary of a piece, and the measure on the chord
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open scoped ENNReal

namespace MoT.S12E1

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {s : Side}

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hl : ∀ s, ∃ J P Q, Lists γ x y s J P Q)
include hx hy hl

/-- On the whole boundary of a piece the map of the arcs is the change of charts. -/
theorem glue_piece {J : Set ℕ} {P Q : ℕ → Piece} (h : Lists γ x y s J P Q) {m : ℕ} (hm : m ∈ J) (r : ℝ) :
    glue x y ((P m).F (realPt r)) = (Q m).F (realPt r) := by
  have hp := h.left m hm
  have hq := h.right m hm
  have bank : ∀ t : Side, ∀ r > 0, glue x y ((P m).F (realPt (t.sign * r))) = (Q m).F (realPt (t.sign * r)) := by
    intro t r hr
    obtain ⟨p0, -, p2, -, -, pi, pf⟩ := (hp.2 t).2
    obtain ⟨-, -, -, -, -, -, qf⟩ := (hq.2 t).2
    rw [wall_eq] at pf qf
    have hu : (P m).u t r ∈ Ioo ((P m).a t) ((P m).b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
    rw [pf r hr, qf r hr, glue_run hx hy hl _ ⟨p0.trans hu.1.le, hu.2.le.trans p2⟩, sh_bank hx hy hl h hm t hr]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have := bank .left (-r) (neg_pos.2 hr)
    simpa [Side.sign] using this
  · have hz : realPt 0 = pt 0 := by simp [realPt]
    rw [hz, (piece_in hp).1.2.1, (piece_in hq).1.2.1]
    have h1 := (sh_marks hx hy hl h hm s.opp).1
    rw [arc_opp] at h1
    rw [← h1]
    exact glue_run hx hy hl none ((contact_a hp).1 _)
  · have := bank .right r hr
    simpa [Side.sign] using this

/-- The measures on the chords correspond. -/
theorem glue_seam : x.seam.map (localCoord (glue x y)) = y.seam := by
  have hr : ∀ {R : Measure ℂ → HField} {x : Weld}, Weldable γ R x →
      (N x none).restrict ((G x none).run '' Ioo 0 1) = x.seam.map pt := fun {R x} hx => by
    refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_)
    have := N_chord x (x.c.openTrace)ᶜ
    exact this.trans hx.seam_on
  obtain ⟨h1, h2⟩ := glue_measure hx hy hl none
  rw [hr hx] at h1 h2
  rw [hr hy] at h1
  have hv : Measurable value := Lib.N1_1.measurable_value
  have hp : Measurable pt := emb_pt.measurable
  have e := congrArg (Measure.map value) h1
  rw [AEMeasurable.map_map_of_aemeasurable hv.aemeasurable h2,
    AEMeasurable.map_map_of_aemeasurable (hv.comp_aemeasurable h2) hp.aemeasurable, Measure.map_map hv hp] at e
  exact e.trans Measure.map_id

end MoT.S12E1
