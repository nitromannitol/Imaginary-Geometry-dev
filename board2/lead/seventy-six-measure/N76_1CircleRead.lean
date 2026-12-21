import IGBlueprint.Lib.N76_1ReadBasics
import IGBlueprint.Lib.N76_1CircleKernel

/-! Exact guarded readings of mollified circle averages. The test family
uses the frozen normalization and only reads genuine tests on its
specified closed-ball margin. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N76_1CircleRead

open N76_1ReadBasics N76_1CircleKernel

/-- The frozen mollifier formula, scaled before circle convolution. The
normalizing constant is its actual integral. -/
def scaledBump (ε : ℝ) (u : ℂ) :=
  (if ‖u/(ε:ℂ)‖<1 then Real.exp (-(1-‖u/(ε:ℂ)‖^2)⁻¹) else 0) /
    ((∫ z : ℂ, if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) * ε^2)

theorem scaledBump_smooth (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaledBump ε) := by
  exact (radial_mollifier_smooth.comp (contDiff_id.div_const (ε:ℂ))).div_const _

theorem scaledBump_zero {ε : ℝ} (hε : 0<ε) {z : ℂ} (hz : ε<‖z‖) : scaledBump ε z=0 := by
  unfold scaledBump
  have he : ¬ ‖z/(ε:ℂ)‖<1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,div_lt_iff₀ hε,one_mul]
    exact hz.not_gt
  rw [if_neg he,zero_div]

theorem scaledBump_compact {ε : ℝ} (hε : 0<ε) : HasCompactSupport (scaledBump ε) := by
  apply HasCompactSupport.intro (K:=closedBall (0:ℂ) ε) (isCompact_closedBall _ _)
  intro z hz
  exact scaledBump_zero hε (lt_of_not_ge (fun h=>hz (by simpa using h)))

/-- The actual circle convolution at mollifier radius `ε`. -/
def circleKernel (ε : ℝ) (p : ℂ × ℝ) (w : ℂ) :=
  Real.circleAverage (fun v => scaledBump ε (w-v)) p.1 p.2

theorem circleKernel_smooth {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circleKernel ε p) := smooth_circle_convolution (scaledBump_smooth ε) (scaledBump_compact hε) _ _

theorem circleKernel_support {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) :
    tsupport (circleKernel ε p)⊆closedBall p.1 (|p.2|+ε) := by
  have he : circleKernel ε p = circleKernel ε (p.1,|p.2|) := by
    funext w
    exact (Real.circleAverage_abs_radius (f:=fun v=>scaledBump ε (w-v)) (c:=p.1) (R:=p.2)).symm
  rw [he]
  exact support_circle_convolution (abs_nonneg _) (fun _ h=>scaledBump_zero hε h)

theorem circleKernel_compact {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) : HasCompactSupport (circleKernel ε p) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (circleKernel_support hε p)

theorem measurable_circleKernel (ε : ℝ) (w : ℂ) : Measurable fun p => circleKernel ε p w :=
  measurable_circle_convolution (scaledBump_smooth ε).continuous w

/-- The literal guarded circle test pairing is Borel for every fixed
positive mollifier scale; it makes no assumptions on a field sample. -/
theorem measurable_guarded_circle {U : Window} {ε : ℝ} (hε : 0<ε) :
    Measurable fun p : Fld U × ℂ × ℝ => if 0<p.2.2 ∧ closedBall p.2.1 (p.2.2+ε)⊆points U
      then p.1 (asTest U (circleKernel ε p.2)) else 0 := by
  let E : Set (ℂ × ℝ) := {p | 0<p.2 ∧ closedBall p.1 (p.2+ε)⊆points U}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurable_fst.prodMk (measurable_snd.add_const ε)) (measurableSet_ball_inside U.isOpen))
  have hgood (p : ℂ × ℝ) (hp : p∈E) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circleKernel ε p) ∧ HasCompactSupport (circleKernel ε p) ∧ tsupport (circleKernel ε p)⊆points U := by
    refine ⟨circleKernel_smooth hε p,circleKernel_compact hε p,?_⟩
    have hs := circleKernel_support hε p
    rw [abs_of_pos hp.1] at hs
    exact hs.trans hp.2
  convert measurable_guarded_pairing hE (measurable_circleKernel ε) hgood using 1
  funext p
  by_cases h : 0<p.2.2 ∧ closedBall p.2.1 (p.2.2+ε)⊆points U <;> simp [E,h]

end IGBlueprint.Lib.N76_1CircleRead

#print axioms IGBlueprint.Lib.N76_1CircleRead.scaledBump_smooth
#print axioms IGBlueprint.Lib.N76_1CircleRead.circleKernel_support
#print axioms IGBlueprint.Lib.N76_1CircleRead.measurable_guarded_circle
