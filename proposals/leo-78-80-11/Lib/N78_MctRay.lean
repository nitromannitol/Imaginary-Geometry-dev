import IGBlueprint.Lib.N78_MspSpc
import IGBlueprint.Lib.N78_TrlFinAux
import IGBlueprint.Lib.N26_3FinProper
import IGBlueprint.Lib.N22_1CutContinuity

/-!
# Node 78.1, the Markov step: the curve of a seed line is a measurable function of the ray

`rayCurve z`: a measurable map on all rays; `seed_curve`: it is almost surely the limit path of the seed line from `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mct

open IGBlueprint IGBlueprint.E3

/-- The curve of a ray, by the stages of `N78_TrlFinAux`. -/
def rayCurve (z : ℂ) (γ : Ray) : Curve := CurveMeas.limitCurve (E3.stage (exhauster (around hWin z)) z γ)

theorem measurable_rayCurve (z : ℂ) : Measurable (rayCurve z) := E3.measurable_limit_const _ z

theorem prefix_ae {q : ℝ} (hq : flowing q) {w : Word} {z : ℂ} (hz : z ∈ H) {θ : ℝ} {G : HField → Ray} (hG : SeedLine q w z θ G) :
    ∀ᵐ h ∂w.field q, ∀ i, G h i ∈ N22_1.PrefixRegular := by
  have hP : IsProbabilityMeasure (w.field q) := N15_8Fin.isProb_field q w
  have hconn : IsConnected (points hWin) := (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩
  have hU : (Background.proper hWin (w.mean q)).U ≠ ⊤ := N25_6Fin.hWin_ne_top
  have hfit : (Background.proper hWin (w.mean q)).fits (Seed.flow q 0 0) := by
    exact ⟨Or.inl ⟨N6_4Fin.greenian_hWin, N25_6Fin.hWin_ne_top, N78_Msp.mean_harmonic q w, rfl⟩, hconn, fun h => absurd h hU⟩
  have hs : RaySample (Background.proper hWin (w.mean q)) (Seed.flow q 0 0) (w.field q) z θ id G := by
    refine ⟨hz, hG.1.aemeasurable, ?_⟩
    rw [ite_eq_right hU]
    exact hG.2
  have hh : HasLawOn (w.field q) (id : HField → HField) (Background.proper hWin (w.mean q)).law := ⟨aemeasurable_id, Measure.map_id.trans (ite_eq_right hU).symm⟩
  have hS : SameField (Background.proper hWin (w.mean q)) q (w.field q) (fun _ : ℕ => z) (fun _ => θ) id (fun x _ => G x) :=
    ⟨hq, hfit, hP, hh, fun _ => hs⟩
  obtain ⟨c, W, V, m, J, R⟩ := N26_3Fin.exists_properRay IGBlueprint.n22_1 hS hU 0
  have h1 := R.adm
  rw [← R.law.2] at h1
  filter_upwards [ae_of_ae_map R.law.1 h1] with h hh i
  exact N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane (hh i).1 (hh i).2.1) (hh i).2.1.1.1

/-- **The curve of the seed line is a measurable function of the ray.** -/
theorem seed_curve {q : ℝ} (hq : flowing q) {w : Word} {z : ℂ} (hz : z ∈ H) {θ : ℝ} (hG : SeedLine q w z θ (seedLine q w z θ)) :
    ∀ᵐ h ∂w.field q, seedCurve q w z θ h = rayCurve z (seedLine q w z θ h) := by
  filter_upwards [prefix_ae hq hz hG] with h hh
  exact E3.limitPath_eq (fun _ => rfl) hh

end IGBlueprint.Lib.N78_Mct
