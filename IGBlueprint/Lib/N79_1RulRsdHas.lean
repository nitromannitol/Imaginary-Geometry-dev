import IGBlueprint.Lib.N79_1RulRsdHgt

/-!
# Node 79.1, `SidesStep`: almost every field has the heights at its local rays

`ae_wall`: a local ray stays in the open strip, and the field of the cut has the heights of a flow line at it (`Wall`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet IGBlueprint.Lib.N79_1RulCal

variable {p : PairParameters} {I : AnnularCut} {c z : ℂ} {δ η ε : ℝ}

theorem ae_wall (hp : p.good) (hI : I.marked) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h).trace ⊆ I.strip ∧
      Wall p I s (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) h := by
  have hq : flowing p.q := hp.1
  obtain ⟨F, hF⟩ := (IGBlueprint.n28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.2.1
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  obtain ⟨ρ, G, hρ, b, -⟩ := exists_beside hp hI hη h2 h3 hU hη h2 h3 hU ⟨c, mem_ball_self (hη.trans h2), mem_ball_self (hη.trans h2)⟩
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty (Fld I.window) := ⟨0⟩
  rw [← b.law.2]
  refine N79_1Angle.ae_map_of_ae measurable_fst ?_
  have hz0 : (0 : ℂ) ∈ ball (c - z) δ := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hU' : ball c η ⊆ I.openStrip := (ball_subset_ball h2.le).trans hU
  filter_upwards [ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_class hq (ae_sees hq hF (AnnularCut.pathAngle p s) z)
    (fun g n hg => hg.shift hq n) b.meas b.ac, ae_good_of_ac hq hF (AnnularCut.pathAngle p s) (AnnularCut.pathAngle p s) z z b.meas b.ac, b.eq]
    with ω e S hG he
  obtain ⟨i, hi⟩ := hG.has₁
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z ω.1).run t ∈ pt '' closedBall c δ := fun t ht => by
    have h4 := N79_1Angle.seen_mem (S.1.ridge z) hz0 le_rfl zero_lt_one le_rfl t ht
    rw [e, N79_1.around_disc, ← N1_1.part_zero_one (N79_1Plane.seen _ _ _)]
    exact h4
  refine ⟨?_, wall_of_sees hp hI h1 (by linarith) hU' S hi he e hin⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨w, hw, hw'⟩ := hin t ht
  exact ⟨w, hU' (closedBall_subset_ball h1 hw), hw'⟩

end IGBlueprint.Lib.N79_1Rul.Rsd
