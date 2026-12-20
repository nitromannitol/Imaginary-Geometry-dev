import IGBlueprint.Lib.N29_4DenseMean
import IGBlueprint.Lib.N29_4PlaneBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem dense_high_mean_at {a : HalfPath} (ha : a.valid) {q : ℝ} {w : Word} (hw : w.legal)
    (b e : ℝ) {S : Set ℝ≥0} (hS : Dense S) {V : ℝ≥0 → ℝ} (hV : Continuous V)
    {M : ℝ≥0 → HTest → ℝ}
    (hf : ∀ t ∈ S, a.formula q w b t (V t) e (M t))
    {R : ℝ} {z : ℂ} (hR : 0 < R) (hr : 8*R+2 < z.im) {t : ℝ≥0}
    (ht : a.track t ⊆ ball 0 R)
    (hc : ContinuousOn (fun u => M u (highBumpAt z (by linarith)))
      {u | (u : WithTop ℝ≥0) < a.lifetime (highBumpAt z (by linarith)) (highBumpAt z (by linarith))}) :
    M t (highBumpAt z (by linarith)) = a.forceMean q w b t (V t) e z*GFF.bumpMass := by
  let φ := highBumpAt z (by linarith)
  obtain ⟨T,htT,hT⟩ := prefix_in_ball_later ha ht
  have hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R :=
    fillH_subset_closedBall_zero (closure_minimal (hT.trans ball_subset_closedBall) isClosed_closedBall)
  have hsurv := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
    (high_survives_at ha hR hK hr (t := T) le_rfl)
  have hl := (survives_iff_lifetime ha φ φ T).1 ⟨hsurv,hsurv⟩
  have hmc : ContinuousOn (fun u => M u φ) (Iio T) :=
    hc.mono fun u hu => (WithTop.coe_le_coe.2 (show u ≤ T from hu.le)).trans_lt hl
  have hfc := ((high_force_time_continuous_at ha q hw b e hV hR hK (show 8*R < z.im by linarith)).mul
    (continuousOn_const (c := GFF.bumpMass))).mono Iio_subset_Iic_self
  have he : EqOn (fun u => M u φ) (fun u => a.forceMean q w b u (V u) e z*GFF.bumpMass) (Iio T ∩ S) := by
    intro u hu
    have hB := high_survives_at ha hR hK hr hu.1.le
    simpa [φ,highBumpAt] using formula_bump_read ha (hf u hu.2) zero_lt_one hB
  exact dense_eq_on_open isOpen_Iio hS hmc hfc he htT


end IGBlueprint.Lib.N29_4
