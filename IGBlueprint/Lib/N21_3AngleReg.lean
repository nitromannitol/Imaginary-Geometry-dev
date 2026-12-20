import IGBlueprint.Lib.N21_3SqrtReg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3

def angleBump (ε : ℝ) (hε : 0<ε) : ContDiffBump (1/2 : ℝ) :=
  ⟨1/2+ε/4,1/2+ε/2,by positivity,by linarith⟩

def angleReg (ε : ℝ) (hε : 0<ε) (y : ℝ) : ℝ := angleBump ε hε y*Real.arccos (1-(y+ε))

theorem contDiff_angleReg {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/4) : ContDiff ℝ 3 (angleReg ε hε) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy:1-(y+ε)=-1 ∨ 1-(y+ε)=1
  · have hfar : (angleBump ε hε).rOut<dist y (1/2) := by
      rw [Real.dist_eq,lt_abs]
      change 1/2+ε/2<y-1/2 ∨ 1/2+ε/2< -(y-1/2)
      rcases hy with h|h
      · left;linarith
      · right;linarith
    have hnb := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hfar
    have he : angleReg ε hε =ᶠ[𝓝 y] fun _=> (0:ℝ) := by
      filter_upwards [hnb] with z hz
      unfold angleReg
      have hz' : dist z (1/2)≥(angleBump ε hε).rOut := hz.le
      rw [(angleBump ε hε).zero_of_le_dist hz',zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · push_neg at hy
    have h₁ : ContDiffAt ℝ 3 Real.arccos (1-(y+ε)) := Real.contDiffAt_arccos hy.1 hy.2
    have h₂ : ContDiffAt ℝ 3 (fun y : ℝ=>1-(y+ε)) y := by fun_prop
    have hh : ContDiffAt ℝ 3 (fun y=>Real.arccos (1-(y+ε))) y := by
      have h := h₁.comp y h₂
      exact h
    exact ((angleBump ε hε).contDiff.contDiffAt).mul hh

theorem angleReg_near (ε : ℝ) (hε : 0<ε) {y : ℝ} (hy : y∈Icc 0 1) :
    angleReg ε hε =ᶠ[𝓝 y] fun z=>Real.arccos (1-(z+ε)) := by
  have hm : y∈Metric.ball (1/2:ℝ) (angleBump ε hε).rIn := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |y-1/2|<1/2+ε/4
    rw [abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  filter_upwards [(angleBump ε hε).eventuallyEq_one_of_mem_ball hm] with z hz
  simp [angleReg,hz]

theorem angleReg_eval_derivs {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/4) {y : ℝ} (hy : y∈Icc 0 1) :
    let z := Real.sqrt ((y+ε)*(2-y-ε))
    angleReg ε hε y=Real.arccos (1-(y+ε)) ∧ deriv (angleReg ε hε) y=1/z ∧
      deriv (deriv (angleReg ε hε)) y=(y+ε-1)/z^3 := by
  intro z
  have he := angleReg_near ε hε hy
  have hp : 0<(y+ε)*(2-y-ε) := mul_pos (by linarith [hy.1]) (by linarith [hy.2])
  have hz : 0<z := Real.sqrt_pos.2 hp
  have hde (v : ℝ) (hv : 0<v+ε) (hv' : v+ε<2) :
      HasDerivAt (fun w=>Real.arccos (1-(w+ε))) (1/Real.sqrt ((v+ε)*(2-v-ε))) v := by
    have h := (Real.hasDerivAt_arccos (show 1-(v+ε)≠ -1 by linarith) (show 1-(v+ε)≠1 by linarith)).comp v ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).add_const ε))
    convert h using 1 <;> try rfl
    simp only [id_eq,sub_eq_add_neg,zero_add,neg_mul,neg_neg,mul_one]
    congr 2
    ring
  have hd := hde y (by linarith [hy.1]) (by linarith [hy.2])
  refine ⟨he.eq_of_nhds,he.deriv_eq.trans hd.deriv,?_⟩
  rw [he.deriv.deriv_eq]
  have he' : deriv (fun w=>Real.arccos (1-(w+ε))) =ᶠ[𝓝 y] fun v=>1/Real.sqrt ((v+ε)*(2-v-ε)) := by
    have hcont : Continuous (fun v : ℝ=>v+ε) := continuous_id.add continuous_const
    have hnb₁ : {v : ℝ| 0<v+ε}∈𝓝 y := (isOpen_lt continuous_const hcont).mem_nhds (show 0<y+ε by linarith [hy.1])
    have hnb₂ : {v : ℝ| v+ε<2}∈𝓝 y := (isOpen_lt hcont continuous_const).mem_nhds (show y+ε<2 by linarith [hy.2])
    filter_upwards [hnb₁,hnb₂] with v hv hv'
    exact (hde v hv hv').deriv
  rw [he'.deriv_eq]
  have hh := ((hasDerivAt_id y).add_const ε).mul ((hasDerivAt_const y (2:ℝ)).sub (hasDerivAt_id y) |>.sub_const ε)
  have hh' := (hasDerivAt_const y (1:ℝ)).div (hh.sqrt hp.ne') hz.ne'
  have hhh := hh'.congr_of_eventuallyEq (show (fun v=>1/Real.sqrt ((v+ε)*(2-v-ε))) =ᶠ[𝓝 y] _ from Eventually.of_forall fun v=>rfl)
  rw [hhh.deriv]
  change _=(y+ε-1)/(Real.sqrt ((y+ε)*(2-y-ε)))^3
  simp [id_eq]
  field_simp [hz.ne', (Real.sqrt_pos.2 hp).ne']
  ring

end IGBlueprint.Lib.N21_3
