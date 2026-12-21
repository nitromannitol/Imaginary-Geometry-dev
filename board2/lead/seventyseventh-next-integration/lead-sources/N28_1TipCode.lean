import IGBlueprint.Lib.N28_1StopKnown
import IGBlueprint.Lib.N28_1RadialRepeat
import IGBlueprint.Lib.N23_1RadialPolarity
import IGBlueprint.Lib.N20_1Uniform

/-! Q011 A. Borel continuous tip readout from the countable driver
observations. The repeat and full-horizon avoidance tests are read
from this same version. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_1TipCode

open N28_1StopKnown

/-- The two coordinate decoders are continuous for every supplied
driver and recover its actual continuous generated tip. -/
def tipCode (W : Angle) : C(ℝ≥0,ℂ) :=
  ⟨fun t => (OneStrong.decP (fun v => (N20_1T.tipM v W).re) t : ℂ) +
    (OneStrong.decP (fun v => (N20_1T.tipM v W).im) t : ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).add
      ((Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).mul continuous_const)⟩

theorem measurable_tipCode : Measurable tipCode := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have hR : Measurable (fun W : Angle => fun v => (N20_1T.tipM v W).re) :=
    measurable_pi_iff.2 fun v => Complex.continuous_re.measurable.comp (N20_1T.measurable_tipM v)
  have hI : Measurable (fun W : Angle => fun v => (N20_1T.tipM v W).im) :=
    measurable_pi_iff.2 fun v => Complex.continuous_im.measurable.comp (N20_1T.measurable_tipM v)
  have hr := (measurable_pi_apply t).comp (OneStrong.measurable_decP.comp hR)
  have hi := (measurable_pi_apply t).comp (OneStrong.measurable_decP.comp hI)
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp hi).mul_const Complex.I)

theorem tipCode_eq {W : Angle} (hW : Continuous W) (hc : Continuous (radialTip W))
    (hg : ∀ t,diskGenerated W t) : (tipCode W : ℝ≥0→ℂ)=radialTip W := by
  have hre : (fun t=>(N20_1T.tipM t W).re)=fun t=>(radialTip W t).re :=
    funext fun t=>congrArg Complex.re (N20_1T.tipM_eq hW (hg t))
  have him : (fun t=>(N20_1T.tipM t W).im)=fun t=>(radialTip W t).im :=
    funext fun t=>congrArg Complex.im (N20_1T.tipM_eq hW (hg t))
  funext t
  change (OneStrong.decP _ t:ℂ)+(OneStrong.decP _ t:ℂ)*Complex.I=radialTip W t
  have hre' : Continuous (fun t=>(radialTip W t).re) := Complex.continuous_re.comp hc
  have him' : Continuous (fun t=>(radialTip W t).im) := Complex.continuous_im.comp hc
  rw [hre,him,OneStrong.decP_of_continuous hre',OneStrong.decP_of_continuous him',Complex.re_add_im]

theorem ae_tipCode_eq {q ρ μ w x : ℝ} (hq : 0<q) (hρ : -2<ρ) (hx : x∈Icc (0:ℝ) (2*Real.pi)) :
    ∀ᵐ r∂OneRadial q ρ μ w x,(tipCode r.W : ℝ≥0→ℂ)=r.tip := by
  filter_upwards [N20_1G.good (μ:=μ) (w:=w) hq hρ hx] with r hr
  change (tipCode r.W : ℝ≥0→ℂ)=radialTip r.W
  apply tipCode_eq hr.2.2.1
  · have hc := hr.2.1.1
    change ContinuousOn (radialTip r.W) _ at hc
    exact continuousOn_univ.1 (by simpa [hr.1] using hc)
  · exact fun t=>hr.2.1.2 t (by rw [hr.1];exact ENNReal.coe_lt_top)

/-- Compact time reparametrization of the global continuous tip code. -/
def segment (T : ℝ≥0) (W : Angle) : C(Param,ℂ) :=
  ⟨fun u=>tipCode W (T*u.val.toNNReal),
    (tipCode W).continuous.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))⟩

theorem measurable_segment (T : ℝ≥0) : Measurable (segment T) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact (continuous_eval_const (T*u.val.toNNReal)).measurable.comp measurable_tipCode

theorem segment_noninjective_iff {W : Angle} {T : ℝ≥0} (hT : 0<T) :
    ¬ Function.Injective (segment T W) ↔ ¬ InjOn (tipCode W) (Icc 0 T) := by
  apply not_congr
  constructor
  · intro hi x hx y hy he
    let u : Param := ⟨(x:ℝ)/T,by positivity,(div_le_one (by exact_mod_cast hT)).2 (by exact_mod_cast hx.2)⟩
    let v : Param := ⟨(y:ℝ)/T,by positivity,(div_le_one (by exact_mod_cast hT)).2 (by exact_mod_cast hy.2)⟩
    have hu : T*u.val.toNNReal=x := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul,Real.coe_toNNReal _ u.property.1]
      dsimp [u]; field_simp [show (T:ℝ)≠0 by exact_mod_cast hT.ne']
    have hv : T*v.val.toNNReal=y := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul,Real.coe_toNNReal _ v.property.1]
      dsimp [v]; field_simp [show (T:ℝ)≠0 by exact_mod_cast hT.ne']
    have huv := hi (show segment T W u=segment T W v from by change tipCode W _=tipCode W _;rwa [hu,hv])
    rw [←hu,←hv,huv]
  · intro hi u v he
    have hu : T*u.val.toNNReal∈Icc 0 T := ⟨bot_le,mul_le_of_le_one_right (by positivity)
      (Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast u.property.2))⟩
    have hv : T*v.val.toNNReal∈Icc 0 T := ⟨bot_le,mul_le_of_le_one_right (by positivity)
      (Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast v.property.2))⟩
    have hv' := hi hu hv he
    have hEq := mul_left_cancel₀ hT.ne' hv'
    apply Subtype.ext
    have h := congrArg NNReal.toReal hEq
    simpa [Real.coe_toNNReal _ u.property.1,Real.coe_toNNReal _ v.property.1] using h

/-- The measurable full-horizon repeat event. -/
def repeatEvent (T : ℝ≥0) : Set Radial :=
  {r | ¬Function.Injective (segment T r.W)}

theorem measurableSet_repeatEvent (T : ℝ≥0) : MeasurableSet (repeatEvent T) :=
  ((measurable_segment T).comp N20_1T.measurable_W) measurableSet_noninjective

end IGBlueprint.Lib.N28_1TipCode

#print axioms IGBlueprint.Lib.N28_1TipCode.tipCode
#print axioms IGBlueprint.Lib.N28_1TipCode.measurable_tipCode
#print axioms IGBlueprint.Lib.N28_1TipCode.tipCode_eq
#print axioms IGBlueprint.Lib.N28_1TipCode.ae_tipCode_eq
#print axioms IGBlueprint.Lib.N28_1TipCode.segment
#print axioms IGBlueprint.Lib.N28_1TipCode.measurable_segment
#print axioms IGBlueprint.Lib.N28_1TipCode.segment_noninjective_iff
#print axioms IGBlueprint.Lib.N28_1TipCode.repeatEvent
#print axioms IGBlueprint.Lib.N28_1TipCode.measurableSet_repeatEvent
