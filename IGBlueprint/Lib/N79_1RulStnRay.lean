import IGBlueprint.Lib.N79_1RulMetRay
import IGBlueprint.Lib.N79_1RulStnRid
import IGBlueprint.Lib.N79_1RulStnRun

/-!
# Node 79.1: the lines ride on the ray of the plane field, with near turns

The lemmas `ae_near`, `ae_ride`, `ae_ride_copy` of `N79_1RulMetRay` from the local calibration, for lines which land and lines which stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulStn

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N79_1Pos (subarc_eq part_time)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {c z : ℂ} {δ η ε : ℝ} {F : WPField (sd p.q).r → PlaneRay}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld I.window} {G : Ω → PlaneField}

/-- The pieces of the lines on a local ray stay in the larger disc. -/
theorem run_near (hp : p.good) (hI : I.marked) (s : Bool) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, Run p I h s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h) →
        ∀ u ∈ Ioo a b, N79_1Cross.ext A u ∈ ball c ε := by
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
  filter_upwards [ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b, ae_of_class hq (ae_ray hq hF (AnnularCut.pathAngle p s) z)
    (fun g n hg => by rw [ray_shift]; exact hg) b.meas b.ac] with ω e hn A hA a' b' ha hab hb hs u hu
  rw [e] at hs
  obtain ⟨hS, -, M, g⟩ := hA.facts hI.2.2.2.1
  obtain ⟨x, y, x1, x2, x3, x4⟩ := subarc_eq hS ha.le hab hb.le hs
  obtain ⟨k, k0, k1, -, km, kr, -⟩ := part_time hS ha.le hab hb.le
  have hu' := Ioo_subset_Icc_self hu
  have hk : k u ∈ Icc (0:ℝ) 1 := ⟨k0 ▸ km.monotoneOn ⟨le_rfl, hab.le⟩ hu' hu.1.le, k1 ▸ km.monotoneOn hu' ⟨hab.le, le_rfl⟩ hu.2.le⟩
  rw [N79_1.around_disc] at x4
  obtain ⟨w, hw, hw'⟩ := N79_1Angle.seen_mem (hn.ridge z) hz0 x1 x2 x3 (k u) hk
  rw [x4, kr u hu', ← g.pt_ext ⟨(ha.trans hu.1).le, (hu.2.trans hb).le⟩] at hw'
  rw [← OnePoint.coe_injective hw']
  exact closedBall_subset_ball (h1.trans h2) hw

/-- **With the calibration a line rides on the ray of the plane field.** -/
theorem run_ride (hC : CalRun) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated)
    (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hF : PlaneVersion (sd p.q) F)
    [IsProbabilityMeasure P] (b : Beside p I (win (ball c η)) P h G) :
    ∀ᵐ ω ∂P, ∀ A : Curve, Run p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
        ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∃ f : ℝ → ℝ, NearRide (full p s 0 A) (lay F (AnnularCut.pathAngle p s) z (G ω) i) a b f := by
  have hq : flowing p.q := hp.1
  filter_upwards [hC p hp hL I hI hs s c z δ η ε hz h1 h2 h3 hU F hF Ω P h G b, ae_seen (s := s) hp hI hz h1 h2 h3 hU hF b,
    ae_of_class hq (ae_ray hq hF (AnnularCut.pathAngle p s) z) (fun g n hg => by rw [ray_shift]; exact hg) b.meas b.ac]
    with ω hc e hn A hA a' b' ha hab hb hs i hi
  obtain ⟨hS, -, M, g⟩ := hA.facts hI.2.2.2.1
  obtain ⟨f, f1, f2, f3⟩ := exists_clock (z := z) g hS hn ha hab hb (e ▸ hs)
  refine ⟨f, f1, f2, fun u hu => ?_, hc A hA a' b' ha hab hb hs i hi f f1 f2 f3⟩
  rw [lay_pos hn]
  show _ = deck 0 (N79_1Cross.ext A u)
  rw [deck_zero, (f3 u hu).1]; rfl

/-- **The same for lift `j`**: it rides on a ray of the plane field near its own place, whose angle is raised by `j * p.r`. -/
theorem run_ride_copy (hC : CalRun) (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked)
    (hs : I.separated) (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hF : PlaneVersion (sd p.q) F)
    [IsProbabilityMeasure P] (j : ℤ) (b : Beside p I (win (ball (deck j c) η)) P h G) {φ : ℝ}
    (hφ : φ * (sd p.q).σ = AnnularCut.pathAngle p s * (sd p.q).σ + j * p.r) :
    ∀ᵐ ω ∂P, ∀ A : Curve, Run p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
        ∀ i : ℤ, Turned F φ (deck j z) (G ω) i → ∃ f : ℝ → ℝ, NearRide (full p s j A) (lay F φ (deck j z) (G ω) i) a b f := by
  have hη : ball c η ⊆ I.openStrip := (ball_subset_ball h2.le).trans hU
  filter_upwards [run_ride (s := s) hC hp hL hI hs hz h1 h2 h3 hU hF (b.move hp hI j (by linarith) hη)] with ω hr A hA a' b' ha hab hb hsub i hi
  have hm : moveField ⊤ z (AnnularCut.pathAngle p s * (sd p.q).σ) (moveField ⊤ (deck j 0) (j * p.r) (G ω)) =
      moveField ⊤ (deck j z) (φ * (sd p.q).σ) (G ω) := by
    have hd : z + deck j 0 = deck j z := by unfold deck; ring
    refine N25_2.fld_ext fun ψ => ?_
    rw [moveField_apply (maps_top z), moveField_apply (maps_top _), moveField_apply (maps_top _), mass_bk]
    have : bk (deck j 0) (maps_top _) (bk z (maps_top z) ψ) = bk (deck j z) (maps_top _) ψ := by
      ext w; rw [bk_apply, bk_apply, bk_apply, ← hd]; congr 1; ring
    rw [this, hφ]; ring
  have er : ray F (AnnularCut.pathAngle p s) z (moveField ⊤ (deck j 0) (j * p.r) (G ω)) = ray F φ (deck j z) (G ω) := by
    unfold ray nf; rw [hm]
  obtain ⟨f, r⟩ := hr A hA a' b' ha hab hb hsub i (by unfold Turned at hi ⊢; rw [er, hm]; exact hi)
  refine ⟨f, r.cont, r.mono, fun u hu => ?_, fun t ht => (r.arg t ht).mono fun e h7 h4 => ?_⟩
  · have h7 := r.pos u hu
    unfold lay at h7 ⊢
    rw [er] at h7
    have h8 : ∀ (x : ℂ) (θ t : ℝ), (Passage.fromRay ⊤ x ((ray F φ (deck j z) (G ω)).addIndex i).sequence (sd p.q) θ 0).pos t =
        Complex.exp (deck 0 (Ray.logPath ⊤ ((ray F φ (deck j z) (G ω)).addIndex i).sequence t)) + x := fun x θ t => by
      show Complex.exp (deck 0 (Ray.logPath (around ⊤ x) _ t)) + x = _
      rw [N25_1Fin.around_top rfl]
    rw [h8] at h7 ⊢
    have h9 : deck 0 (N79_1Cross.ext A u) = N79_1Cross.ext A u := deck_zero _
    replace h7 := h7.trans h9
    show _ = deck j (N79_1Cross.ext A u)
    rw [← h7]; unfold deck; ring
  · refine Eq.trans (h7 h4) ?_
    unfold lay
    rw [er]
    unfold Passage.fromRay Passage.logLine Passage.project
    simp only [N25_1Fin.around_top rfl]

end IGBlueprint.Lib.N79_1RulStn
