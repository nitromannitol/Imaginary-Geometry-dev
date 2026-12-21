import IGBlueprint.Lib.N28_1InvRead
import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N28_1LaunchFiber
import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.RMkMarkov

/-! A Borel event in the actual radial record and restarted sample
records the avoidance of the old launch, on the simple-past event. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_1LaunchRead
open N23_1 N28_1StopKnown N28_1TipCode N28_1InvRead N28_1LaunchFiber

abbrev Observation := RMk.Rec × Radial

def prefix (p : Observation) : Angle := p.1.2.1.1

/-- The whole clipped tip history has a continuous Borel code even
when a supplied driver is outside the valid path event. -/
def pastCode (s : ℝ≥0) (W : Angle) : C(ℝ≥0,ℂ) :=
  ⟨fun u=>(OneStrong.decP (fun t=>(N20_1T.tipM (min s t) W).re) u:ℂ)+
     (OneStrong.decP (fun t=>(N20_1T.tipM (min s t) W).im) u:ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).add
      ((Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).mul continuous_const)⟩

theorem measurable_pastCode (s : ℝ≥0) : Measurable (pastCode s) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  have hR : Measurable (fun W : Angle=>fun t=>(N20_1T.tipM (min s t) W).re) :=
    measurable_pi_iff.2 fun t=>Complex.continuous_re.measurable.comp (N20_1T.measurable_tipM (min s t))
  have hI : Measurable (fun W : Angle=>fun t=>(N20_1T.tipM (min s t) W).im) :=
    measurable_pi_iff.2 fun t=>Complex.continuous_im.measurable.comp (N20_1T.measurable_tipM (min s t))
  exact (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply u).comp (OneStrong.measurable_decP.comp hR))).add
    ((Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply u).comp (OneStrong.measurable_decP.comp hI))).mul_const Complex.I)

theorem pastCode_eq {s : ℝ≥0} {W V : Angle} (hW : Continuous W) (hV : Continuous V)
    (hpre : EqOn W V (Iic s)) (hg : ∀ r ≤ s,diskGenerated V r)
    (hc : Continuous (radialTip V)) :
    (pastCode s W : ℝ≥0→ℂ)=fun u=>radialTip V (min s u) := by
  have ht (u : ℝ≥0) : N20_1T.tipM (min s u) W=radialTip V (min s u) := by
    have hsub : EqOn V W (Iic (min s u)) := hpre.symm.mono (Iic_subset_Iic.2 (min_le_left ..))
    have hg' := diskGenerated_of_prefix hsub (hg _ (min_le_left ..))
    rw [N20_1T.tipM_eq hW hg']
    unfold radialTip
    rw [radialInv_eq_of_prefix hsub.symm,hpre (min_le_left ..)]
  have hre : (fun u=>(N20_1T.tipM (min s u) W).re)=fun u=>(radialTip V (min s u)).re :=
    funext fun u=>congrArg Complex.re (ht u)
  have him : (fun u=>(N20_1T.tipM (min s u) W).im)=fun u=>(radialTip V (min s u)).im :=
    funext fun u=>congrArg Complex.im (ht u)
  have hcv := hc.comp (continuous_const.min continuous_id)
  funext u
  change (OneStrong.decP _ u:ℂ)+(OneStrong.decP _ u:ℂ)*Complex.I=_
  rw [hre,him,OneStrong.decP_of_continuous (Complex.continuous_re.comp hcv),
    OneStrong.decP_of_continuous (Complex.continuous_im.comp hcv),Complex.re_add_im]

/-- Reparametrize the finite past for the closed collision projection. -/
def pastSegment (s : ℝ≥0) (W : Angle) : C(Param,ℂ) :=
  ⟨fun u=>pastCode s W (s*u.val.toNNReal),
    (pastCode s W).continuous.comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))⟩

theorem measurable_pastSegment (s : ℝ≥0) : Measurable (pastSegment s) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact (ContinuousMap.continuous_eval_const (s*u.val.toNNReal)).measurable.comp (measurable_pastCode s)

theorem injective_pastSegment {s : ℝ≥0} (hs : 0 < s) {W V : Angle}
    (hW : Continuous W) (hV : Continuous V) (hpre : EqOn W V (Iic s))
    (hg : ∀ r ≤ s,diskGenerated V r) (hc : Continuous (radialTip V)) :
    Function.Injective (pastSegment s W) ↔ InjOn (radialTip V) (Icc 0 s) := by
  have he (u : Param) : pastSegment s W u=radialTip V (s*u.val.toNNReal) := by
    change pastCode s W (s*u.val.toNNReal)=_
    rw [show (pastCode s W : ℝ≥0→ℂ)=_ from pastCode_eq hW hV hpre hg hc,min_eq_right]
    exact mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast u.property.2))
  constructor
  · intro h x hx y hy heq
    let u : Param := ⟨(x:ℝ)/s,by positivity,(div_le_one (by exact_mod_cast hs)).2 (by exact_mod_cast hx.2)⟩
    let v : Param := ⟨(y:ℝ)/s,by positivity,(div_le_one (by exact_mod_cast hs)).2 (by exact_mod_cast hy.2)⟩
    have hu : s*u.val.toNNReal=x := by
      apply NNReal.coe_injective;rw [NNReal.coe_mul,Real.coe_toNNReal _ u.property.1]
      dsimp [u];field_simp (show (s:ℝ)≠0 by exact_mod_cast hs.ne')
    have hv : s*v.val.toNNReal=y := by
      apply NNReal.coe_injective;rw [NNReal.coe_mul,Real.coe_toNNReal _ v.property.1]
      dsimp [v];field_simp (show (s:ℝ)≠0 by exact_mod_cast hs.ne')
    have huv := h (show pastSegment s W u=pastSegment s W v from by rw [he,he,hu,hv];exact heq)
    rw [←hu,←hv,huv]
  · intro h u v heq
    have hu : s*u.val.toNNReal∈Icc 0 s := ⟨zero_le _,mul_le_of_le_one_right (by positivity)
      (Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast u.property.2))⟩
    have hv : s*v.val.toNNReal∈Icc 0 s := ⟨zero_le _,mul_le_of_le_one_right (by positivity)
      (Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast v.property.2))⟩
    have he' := mul_left_cancel₀ hs.ne' (h hu hv (by rw [←he,←he];exact heq))
    apply Subtype.ext
    have hh := congrArg NNReal.toReal he'
    simpa [Real.coe_toNNReal _ u.property.1,Real.coe_toNNReal _ v.property.1] using hh

/-- Continuous scalar code for the composed restarted path's distance
from the original launch. -/
def distanceCode (s : ℝ≥0) (p : Observation) : Angle :=
  OneStrong.decP (fun t=>dist (invRead s (prefix p,N20_1T.tipM t p.2.W)) (cis (prefix p 0)))

theorem measurable_distanceCode (s : ℝ≥0) : Measurable (distanceCode s) := by
  apply OneStrong.measurable_decP.comp
  apply measurable_pi_iff.2
  intro t
  have hp : Measurable prefix := measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact ((measurable_invRead s).comp (hp.prodMk ((N20_1T.measurable_tipM t).comp (N20_1T.measurable_W.comp measurable_snd)))).dist
    ((show Continuous cis by unfold cis;fun_prop).measurable.comp ((measurable_pi_apply 0).comp hp))

theorem distanceCode_eq {s : ℝ≥0} {p : Observation} {V : Angle}
    (hV : Continuous V) (hpre : EqOn (prefix p) V (Iic s)) (hWp : Continuous (prefix p))
    (hg : diskGenerated V s) (hnew : Continuous p.2.W) (hv : p.2.valid) (hl : p.2.life=⊤) :
    distanceCode s p=fun t=>dist (radialInv V s (p.2.tip t)) (cis (V 0)) := by
  have hg' : diskGenerated (prefix p) s := diskGenerated_of_prefix hpre.symm hg
  have hgen (t : ℝ≥0) := hv.2 t (by rw [hl];exact ENNReal.coe_lt_top)
  have htip : Continuous p.2.tip := continuousOn_univ.1 (hv.1.mono (fun t _=>by rw [hl];exact ENNReal.coe_lt_top))
  have hcl (t : ℝ≥0) := RadSew.tip_mem_closure hnew (hgen t)
  have he : (fun t=>dist (invRead s (prefix p,N20_1T.tipM t p.2.W)) (cis (prefix p 0)))=
      fun t=>dist (radialInv V s (p.2.tip t)) (cis (V 0)) := by
    funext t
    rw [N20_1T.tipM_eq hnew (hgen t),invRead_eq hWp hg' (hcl t),radialInv_eq_of_prefix hpre,hpre (zero_le s)]
  unfold distanceCode
  rw [he,OneStrong.decP_of_continuous]
  exact (continuousOn_univ.1 (hg.1.comp htip.continuousOn (fun t _=>hcl t))).dist continuous_const

/-- The test is vacuous on a nonsimple prefix; otherwise a return is
excluded on every compact continuation interval. -/
def goodNoReturn (s : ℝ≥0) : Set Observation :=
  {p | Function.Injective (pastSegment s (prefix p))→∀ t,distanceCode s p t≠0}

theorem measurableSet_goodNoReturn (s : ℝ≥0) : MeasurableSet (goodNoReturn s) := by
  have hp : Measurable prefix := measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {p : Observation | ¬Function.Injective (pastSegment s (prefix p))} :=
    ((measurable_pastSegment s).comp hp) measurableSet_noninjective
  have hEq : goodNoReturn s={p | ¬Function.Injective (pastSegment s (prefix p))}∪
      (⋃ n : ℕ,{p | ∃ t≤(n:ℝ≥0),distanceCode s p t=0})ᶜ := by
    ext p
    simp only [goodNoReturn,mem_setOf_eq,mem_union,mem_compl_iff,mem_iUnion]
    by_cases h : Function.Injective (pastSegment s (prefix p))
    · simp only [h,true_implies,not_true_eq_false,false_or]
      constructor
      · intro he hbad;obtain ⟨n,t,ht,hzero⟩ := hbad;exact he t hzero
      · intro he t ht;obtain ⟨n,hn⟩ := exists_nat_ge t;exact he ⟨n,t,hn,ht⟩
    · simp [h]
  rw [hEq]
  exact hS.union (MeasurableSet.iUnion fun n=>N20_2.measurableSet_exists_zero_le
    (fun p=>OneStrong.continuous_decP _) (fun t=>(measurable_pi_apply t).comp (measurable_distanceCode s)) n).compl

end IGBlueprint.Lib.N28_1LaunchRead

#print axioms IGBlueprint.Lib.N28_1LaunchRead.prefix
#print axioms IGBlueprint.Lib.N28_1LaunchRead.pastCode
#print axioms IGBlueprint.Lib.N28_1LaunchRead.measurable_pastCode
#print axioms IGBlueprint.Lib.N28_1LaunchRead.pastCode_eq
#print axioms IGBlueprint.Lib.N28_1LaunchRead.pastSegment
#print axioms IGBlueprint.Lib.N28_1LaunchRead.measurable_pastSegment
#print axioms IGBlueprint.Lib.N28_1LaunchRead.injective_pastSegment
#print axioms IGBlueprint.Lib.N28_1LaunchRead.distanceCode
#print axioms IGBlueprint.Lib.N28_1LaunchRead.measurable_distanceCode
#print axioms IGBlueprint.Lib.N28_1LaunchRead.distanceCode_eq
#print axioms IGBlueprint.Lib.N28_1LaunchRead.goodNoReturn
#print axioms IGBlueprint.Lib.N28_1LaunchRead.measurableSet_goodNoReturn
