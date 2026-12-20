import IGBlueprint.Lib.N21_1DiskRecordRead
import IGBlueprint.Lib.N21_1DiskBracketAt

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (Rec)

/-- The residual Green covariance read from the stopped driver record,
using the exact tested bracket rather than a trace parametrization. -/
def diskRecordCov (φ ψ : DiskTest) (R : Rec) : ℝ :=
  greenCov D φ ψ-∫ u in (0:ℝ)..(R.1:ℝ),
    diskTestPoissonRead φ ((recordCode R).2.1,u.toNNReal)*diskTestPoissonRead ψ ((recordCode R).2.1,u.toNNReal)

theorem measurable_diskRecordCov (φ ψ : DiskTest) : Measurable (diskRecordCov φ ψ) := by
  have h (f : DiskTest) : Measurable fun p : Rec × ℝ => diskTestPoissonRead f ((recordCode p.1).2.1,p.2.toNNReal) :=
    (measurable_diskTestPoissonRead f).comp ((measurable_recordCode.snd.fst.comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact measurable_const.sub (measurable_intervalIntegral_at ((h φ).mul (h ψ)) measurable_fst)

/-- The read covariance agrees with the complete residual of every
certified path at every live finite time. -/
theorem diskRecordCov_eq {N : ℕ} {r : Radial} (a : CircleWord)
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (hcert : radialValidityEvent N r)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞)<r.life) (φ ψ : DiskTest) :
    diskRecordCov φ ψ (r.record a t)=greenCov (r.residual t) φ ψ := by
  have hG := radial_tested_green_of_certificate hc hcert t ht φ ψ
  have hEq : (∫ u in (0:ℝ)..(t:ℝ),diskTestPoissonRead φ ((recordCode (r.record a t)).2.1,u.toNNReal)*
      diskTestPoissonRead ψ ((recordCode (r.record a t)).2.1,u.toNNReal))=
      ∫ u in (0:ℝ)..(t:ℝ),against (r.poisson u.toNNReal) φ*against (r.poisson u.toNNReal) ψ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
    have hut : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hu.2
    change diskTestPoissonRead φ (InteractingSLE.Sec2.Assembly.enc (r.past t).1,u.toNNReal)*
      diskTestPoissonRead ψ (InteractingSLE.Sec2.Assembly.enc (r.past t).1,u.toNNReal)=_
    rw [diskTestPoissonRead_past hc.1 hut φ,diskTestPoissonRead_past hc.1 hut ψ]
  change greenCov D φ ψ-_= _
  rw [show (r.record a t).1=t from rfl,hEq,hG.2]
  ring

end IGBlueprint.Lib.N21_1Pair
