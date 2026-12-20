import IGBlueprint.Lib.SemimartZero
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3

def sqrtBump (ε : ℝ) (hε : 0<ε) : ContDiffBump (1 : ℝ) :=
  ⟨1+ε/4,1+ε/2,by positivity,by linarith⟩

def sqrtReg (ε : ℝ) (hε : 0<ε) (y : ℝ) : ℝ := sqrtBump ε hε y*Real.sqrt (y+ε)

theorem contDiff_sqrtReg (ε : ℝ) (hε : 0<ε) : ContDiff ℝ 3 (sqrtReg ε hε) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy:y+ε=0
  · have hfar : (sqrtBump ε hε).rOut < dist y 1 := by
      change 1+ε/2 < |y-1|
      rw [abs_of_neg (by linarith)]
      linarith
    have hnb := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hfar
    have he : sqrtReg ε hε =ᶠ[𝓝 y] fun _=> (0:ℝ) := by
      filter_upwards [hnb] with z hz
      unfold sqrtReg
      have hz' : dist z 1≥(sqrtBump ε hε).rOut := hz.le
      rw [(sqrtBump ε hε).zero_of_le_dist hz',zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((sqrtBump ε hε).contDiff.contDiffAt).mul ((contDiff_id.contDiffAt.add contDiffAt_const).sqrt hy)

theorem sqrtReg_near (ε : ℝ) (hε : 0<ε) {y : ℝ} (hy : y∈Icc 0 2) :
    sqrtReg ε hε =ᶠ[𝓝 y] fun z=>Real.sqrt (z+ε) := by
  have hm : y∈Metric.ball (1:ℝ) (sqrtBump ε hε).rIn := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |y-1|<1+ε/4
    rw [abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  filter_upwards [(sqrtBump ε hε).eventuallyEq_one_of_mem_ball hm] with z hz
  simp [sqrtReg,hz]

theorem sqrtReg_eval_derivs (ε : ℝ) (hε : 0<ε) {y : ℝ} (hy : y∈Icc 0 2) :
    sqrtReg ε hε y=Real.sqrt (y+ε) ∧
    deriv (sqrtReg ε hε) y=1/(2*Real.sqrt (y+ε)) ∧
    deriv (deriv (sqrtReg ε hε)) y= -1/(4*(Real.sqrt (y+ε))^3) := by
  have he := sqrtReg_near ε hε hy
  have hp : 0<y+ε := by linarith [hy.1]
  have hd : HasDerivAt (fun z=>Real.sqrt (z+ε)) (1/(2*Real.sqrt (y+ε))) y := by
    simpa using ((hasDerivAt_id y).add_const ε).sqrt hp.ne'
  refine ⟨he.eq_of_nhds,he.deriv_eq.trans hd.deriv,?_⟩
  rw [he.deriv.deriv_eq]
  have he' : deriv (fun z=>Real.sqrt (z+ε)) =ᶠ[𝓝 y] fun z=>1/(2*Real.sqrt (z+ε)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hp] with z hz
    exact (by simpa using ((hasDerivAt_id z).add_const ε).sqrt hz.ne' : HasDerivAt (fun z=>Real.sqrt (z+ε)) (1/(2*Real.sqrt (z+ε))) z).deriv
  rw [he'.deriv_eq]
  have hh := (hasDerivAt_const y (1:ℝ)).div (hd.const_mul 2) (by positivity)
  have hh' := hh.congr_of_eventuallyEq (show (fun z=>1/(2*Real.sqrt (z+ε))) =ᶠ[𝓝 y] _ from Eventually.of_forall fun z=>rfl)
  rw [hh'.deriv]
  field_simp [(Real.sqrt_pos.2 hp).ne']
  ring

end IGBlueprint.Lib.N21_3
