import IGBlueprint.Lib.N40_4FinRsd
import IGBlueprint.Lib.N40_4FinBnr
import IGBlueprint.Lib.N25_1FinMove

/-!
# Node 40.4: the domain left by the walls and the run, and the chart of the run

`run_off`: the domain left by the two walls and the past of the run is open, and its complement is a continuum.
`exists_cread`: the chart of the exterior of a ray at `q` is read from its past.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode measurable_rayDecode Pit RayPath)
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {p : Seed} {K θ : ℝ}

/-- The walls are rays, and the domain is the complement of the walls and of the past of the run. -/
structure Ofr (u : StrictPlan) (p : Seed) (q : ℝ) (x : WPField p.r) (a b : PlaneRay) : Prop where
  walls : walls p x = (a.sequence, b.sequence)
  ha : Thr a
  hb : Thr b
  ca : IsClosed (insert 0 (range a.η))
  cb : IsClosed (insert 0 (range b.η))
  hr : Thr (N40_2Rep.run u p (sectorField p x)).e
  off : offRun u p q x = off3 a b (N40_2Rep.run u p (sectorField p x)).e q
  pit : Pit (offRun u p q x)

theorem run_off (hp : p.sector K) {u : StrictPlan} (hu : u.valid) : ∀ᵐ x ∂wpField p.r, ∃ a b, ∀ q : ℚ, Ofr u p q x a b := by
  obtain ⟨γ, e, j, γ₂, S, T, h1, h2, h3, h4⟩ := exists_tri hp hu
  filter_upwards [T.shut, T.fc, ae_all_iff.2 fun q : ℚ => T.pit q (vol_walls S), h4] with x ⟨a1, a2, a3, a4⟩ a5 a6 a7
  refine ⟨e x 0, nu e j x, fun q => ?_⟩
  have h : offRun u p q x = off3 (e x 0) (nu e j x) (run u p (sectorField p x)).e q := by
    unfold offRun
    rw [a7.2]
    exact offL_eq a1 a2 a5 a3 a4
  exact ⟨a7.2, a1, a2, a3, a4, a5, h, by rw [h]; exact a6 q⟩

variable {u : StrictPlan} {q : ℝ} {x : WPField p.r} {a b : PlaneRay}

theorem Ofr.isOpen (h : Ofr u p q x a b) : IsOpen (offRun u p q x) := isClosed_compl_iff.1 h.pit.closed

theorem Ofr.adm (h : Ofr u p q x a b) : LQGMetric.ZBAdmissible h.pit.op := N25_1Fin.adm_of_anch h.pit.anch

theorem Ofr.sub (h : Ofr u p q x a b) : offRun u p q x ⊆ (N40_2Rep.run u p (sectorField p x)).e.outside q := by
  rw [h.off]
  intro z hz ht
  exact hz (Or.inr ht)

/-- The chart of the exterior of a ray, with a point of the punctured disk as the argument. -/
theorem chart_psi {e : PlaneRay} (hg : e.generated) (t : ℝ) {z : ℂ} (hz : z ∈ points punctured) :
    -Complex.I * Complex.log z ∈ H ∧ localCoord (e.inv t) z = bch e t 0 (-Complex.I * Complex.log z) ∧
      Complex.exp (Complex.I * (-Complex.I * Complex.log z)) = z := by
  rw [N21_2Fin.points_punctured] at hz
  have h0 : z ≠ 0 := hz.2
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have e1 : Complex.I * (-Complex.I * Complex.log z) = Complex.log z := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  have h2 : -Complex.I * Complex.log z ∈ H := by
    show 0 < (-Complex.I * Complex.log z).im
    have : (-Complex.I * Complex.log z).im = - Real.log ‖z‖ := by simp [Complex.log_re]
    rw [this]
    have := Real.log_neg (norm_pos_iff.2 h0) h1
    linarith
  have h3 : Complex.exp (Complex.I * (-Complex.I * Complex.log z)) = z := by rw [e1, Complex.exp_log h0]
  refine ⟨h2, ?_, h3⟩
  unfold bch
  rw [show ((0 : ℝ) : ℂ) + -Complex.I * Complex.log z = -Complex.I * Complex.log z by simp]
  have h4 := inv_exp hg (vis_of_pos hg t h2)
  rw [h3] at h4
  show value (e.inv t (pt z)) = _
  rw [h4]
  exact N21_3.value_pt _

/-- **The chart is read from the past.** -/
theorem exists_cread (p : Seed) (t : ℝ) : ∃ f : RayPath → ℂ → ℂ, (∀ z, Measurable fun c => f c z) ∧
    ∀ e : PlaneRay, e.generated → e ∈ N22_1Fin.Good → ∀ z ∈ points punctured,
      f (rayCode (e.absolute t)) z = localCoord (e.inv t) z := by
  classical
  obtain ⟨b, hb, hbe⟩ := exists_brec t 0
  refine ⟨fun c z => b ((rayDecode c).record p.ρ t) (-Complex.I * Complex.log z), fun z => ?_, fun e hg he z hz => ?_⟩
  · exact (measurable_pi_apply _).comp (hb.comp ((N21_3Fin.measurable_record_const p.ρ t).comp measurable_rayDecode))
  · obtain ⟨h1, h2, -⟩ := chart_psi hg t hz
    rw [h2]
    have h3 := record_code he 0 p.ρ t
    have h4 : e.addIndex 0 = e := by
      unfold PlaneRay.addIndex; simp
    rw [h4] at h3
    show b _ _ = _
    rw [h3, hbe e hg p.ρ _ h1]

end IGBlueprint.Lib.N40_4Fin
