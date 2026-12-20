import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_3HadInt

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

abbrev DiskCurveCode := PCode × PCode
abbrev DiskFlowCode := PCode × (ℝ≥0 × DiskCurveCode)

def decodeDiskCurve (c : DiskCurveCode) (t : ℝ≥0) : ℂ :=
  (decodeAngle c.1 t:ℂ)+(decodeAngle c.2 t:ℂ)*Complex.I

def encodeDiskCurve (f : ℝ≥0 → ℂ) : DiskCurveCode :=
  (enc (fun t => (f t).re),enc (fun t => (f t).im))

theorem continuous_decodeDiskCurve (c : DiskCurveCode) : Continuous (decodeDiskCurve c) :=
  (Complex.continuous_ofReal.comp (continuous_decodeAngle c.1)).add
    ((Complex.continuous_ofReal.comp (continuous_decodeAngle c.2)).mul continuous_const)

theorem measurable_decodeDiskCurve_eval : Measurable (fun p : DiskCurveCode × ℝ≥0 => decodeDiskCurve p.1 p.2) :=
  (Complex.measurable_ofReal.comp (measurable_decodeAngle_eval.comp (measurable_fst.fst.prodMk measurable_snd))).add
    ((Complex.measurable_ofReal.comp (measurable_decodeAngle_eval.comp (measurable_fst.snd.prodMk measurable_snd))).mul_const _)

theorem decodeDiskCurve_encode {f : ℝ≥0 → ℂ} (hf : Continuous f) : decodeDiskCurve (encodeDiskCurve f)=f := by
  funext t
  unfold decodeDiskCurve encodeDiskCurve
  change (decodeAngle (enc (fun u => (f u).re)) t:ℂ)+(decodeAngle (enc (fun u => (f u).im)) t:ℂ)*Complex.I=f t
  have hre : decodeAngle (enc (fun u => (f u).re))=(fun u => (f u).re) := decodeAngle_enc (Complex.continuous_re.comp hf)
  have him : decodeAngle (enc (fun u => (f u).im))=(fun u => (f u).im) := decodeAngle_enc (Complex.continuous_im.comp hf)
  rw [hre,him]
  exact Complex.re_add_im (f t)

theorem measurable_encode_decodeDiskCurve : Measurable fun c : DiskCurveCode => encodeDiskCurve (decodeDiskCurve c) := by
  have hm (t : ℝ≥0) : Measurable fun c : DiskCurveCode => decodeDiskCurve c t :=
    measurable_decodeDiskCurve_eval.comp (measurable_id.prodMk measurable_const)
  exact (IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_iff.2 fun t => Complex.measurable_re.comp (hm t))).prodMk
    (IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_iff.2 fun t => Complex.measurable_im.comp (hm t)))

/-- A radial ODE curve, coded by its continuous constant extension
past its finite horizon. A countable family of closed norm bounds
ensures the curve genuinely stays inside the open disk. -/
def diskFlowGood (c : DiskFlowCode) : Prop :=
  let W := decodeAngle c.1
  let T := c.2.1
  let y := decodeDiskCurve c.2.2
  encodeDiskCurve y=c.2.2 ∧
  (∀ v : ℚ,y (v:ℝ).toNNReal=y (min T (v:ℝ).toNNReal)) ∧
  (∃ n : ℕ,∀ v : ℚ,‖y (v:ℝ).toNNReal‖≤1-1/((n:ℝ)+1)) ∧
  ∀ v : ℚ,y (min T (v:ℝ).toNNReal)=y 0+∫ u in (0:ℝ)..(min T (v:ℝ).toNNReal:ℝ≥0),
    radField W u (y u.toNNReal)

/-- The coded radial flow relation is Borel; its integral readings
are ordinary Bochner integrals of jointly measurable functions. -/
theorem measurable_diskFlowGood : Measurable diskFlowGood := by
  have hy {T : DiskFlowCode → ℝ≥0} (hT : Measurable T) : Measurable fun c => decodeDiskCurve c.2.2 (T c) :=
    measurable_decodeDiskCurve_eval.comp (measurable_snd.snd.prodMk hT)
  have hW : Measurable fun p : DiskFlowCode × ℝ => decodeAngle p.1.1 p.2.toNNReal :=
    measurable_decodeAngle_eval.comp (measurable_fst.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hy' : Measurable fun p : DiskFlowCode × ℝ => decodeDiskCurve p.1.2.2 p.2.toNNReal :=
    measurable_decodeDiskCurve_eval.comp (measurable_fst.snd.snd.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hfm : Measurable fun p : DiskFlowCode × ℝ => radField (decodeAngle p.1.1) p.2 (decodeDiskCurve p.1.2.2 p.2.toNNReal) := by
    have hcis : Continuous cis := by unfold cis;fun_prop
    have hx := hy'.mul (hcis.measurable.comp hW.neg)
    exact hy'.mul ((measurable_const.add hx).div (measurable_const.sub hx))
  have hInt {U : DiskFlowCode → ℝ≥0} (hU : Measurable U) :
      Measurable fun c => ∫ v in (0:ℝ)..(U c:ℝ),radField (decodeAngle c.1) v (decodeDiskCurve c.2.2 v.toNNReal) := by
    let S : Set (DiskFlowCode × ℝ) := {p | p.2∈Ioc 0 (U p.1:ℝ)}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (hU.comp measurable_fst)))
    let F := S.indicator (fun p : DiskFlowCode × ℝ => radField (decodeAngle p.1.1) p.2 (decodeDiskCurve p.1.2.2 p.2.toNNReal))
    have hm : Measurable F := hfm.indicator hS
    have he (c : DiskFlowCode) : (∫ v in (0:ℝ)..(U c:ℝ),radField (decodeAngle c.1) v (decodeDiskCurve c.2.2 v.toNNReal))=∫ v,F (c,v) := by
      rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(U c:ℝ) from (U c).2),← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact ae_of_all _ fun v => by rfl
    rw [show (fun c => ∫ v in (0:ℝ)..(U c:ℝ),radField (decodeAngle c.1) v (decodeDiskCurve c.2.2 v.toNNReal))=
      (fun c => ∫ v,F (c,v)) from funext he]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  unfold diskFlowGood
  refine (measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_encode_decodeDiskCurve.comp measurable_snd.snd) measurable_snd.snd)).and ?_
  refine (Measurable.forall fun v : ℚ => measurableSet_setOfPred.1 (measurableSet_eq_fun (hy measurable_const)
    (hy (measurable_snd.fst.min measurable_const)))).and ?_
  refine (Measurable.exists fun n : ℕ => Measurable.forall fun v : ℚ => measurableSet_setOfPred.1
    (measurableSet_le ((hy (measurable_const (a := (v:ℝ).toNNReal))).norm) measurable_const)).and ?_
  refine Measurable.forall fun v : ℚ => ?_
  let U (c : DiskFlowCode) := min c.2.1 (v:ℝ).toNNReal
  have hU : Measurable U := measurable_snd.fst.min measurable_const
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hy hU) ((hy (measurable_const (a := 0))).add (hInt hU)))

/-- On a good flow code the rational readings imply the genuine
continuous radial solution on the entire finite interval. -/
theorem diskFlowGood_spec {c : DiskFlowCode} (h : diskFlowGood c) :
    DiskSol (decodeAngle c.1) c.2.1 (decodeDiskCurve c.2.2 0)
      (fun r : ℝ => decodeDiskCurve c.2.2 r.toNNReal) ∧
    (∀ u : ℝ≥0,decodeDiskCurve c.2.2 u=decodeDiskCurve c.2.2 (min c.2.1 u)) := by
  let W := decodeAngle c.1
  let T := c.2.1
  let y := decodeDiskCurve c.2.2
  let Y (r : ℝ) := y r.toNNReal
  have hc : Continuous Y := (continuous_decodeDiskCurve c.2.2).comp continuous_real_toNNReal
  have hW : Continuous (fun r : ℝ => W r.toNNReal) := (continuous_decodeAngle c.1).comp continuous_real_toNNReal
  obtain ⟨n,hn⟩ := h.2.2.1
  have hb : ∀ r : ℝ,‖Y r‖≤1-1/((n:ℝ)+1) :=
    isClosed_property Rat.denseRange_cast (isClosed_le hc.norm continuous_const) hn
  have hY (r : ℝ) : Y r∈D := by
    apply mem_ball_zero_iff.2
    have hp : 0<1/((n:ℝ)+1) := by positivity
    exact (hb r).trans_lt (by linarith)
  let F (r : ℝ) := radField W r (Y r)
  have hF : Continuous F := by
    have hcis : Continuous cis := by unfold cis;fun_prop
    have hx := hc.mul (hcis.comp hW.neg)
    have hn (r : ℝ) : 1-Y r*cis (-W r.toNNReal)≠0 := by
      intro he
      have hE := congrArg norm (sub_eq_zero.1 he)
      rw [norm_one,norm_mul,norm_cis,mul_one] at hE
      have hh := mem_ball_zero_iff.1 (hY r)
      linarith
    exact hc.mul ((continuous_const.add hx).div (continuous_const.sub hx) hn)
  have hp : Continuous (fun b : ℝ => ∫ r in (0:ℝ)..b,F r) := intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  let v (r : ℝ) : ℝ≥0 := min T r.toNNReal
  have hvc : Continuous v := continuous_const.min continuous_real_toNNReal
  have hEq : ∀ r : ℝ,y (v r)=y 0+∫ u in (0:ℝ)..(v r:ℝ),F u :=
    isClosed_property Rat.denseRange_cast
      (isClosed_eq ((continuous_decodeDiskCurve c.2.2).comp hvc)
        (continuous_const.add (hp.comp (NNReal.continuous_coe.comp hvc)))) h.2.2.2
  have hI (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : Y r = y 0+∫ u in (0:ℝ)..r,F u := by
    have he : v r=r.toNNReal := min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)
    simpa only [he,Real.coe_toNNReal _ hr.1,Y] using hEq r
  refine ⟨⟨by simp [Y],fun u hu => hY u,fun r hr => ?_⟩,?_⟩
  · have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 r)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
    exact (hd.const_add (y 0)).hasDerivWithinAt.congr (by intro u hu;exact (hI u hu)) (hI r hr)
  · have he : ∀ u : ℝ,Y u=y (v u) := isClosed_property Rat.denseRange_cast
      (isClosed_eq hc ((continuous_decodeDiskCurve c.2.2).comp hvc)) h.2.1
    exact fun u => by simpa [v,Y] using he (u:ℝ)

/-- Every genuine finite radial flow solution has a good code obtained
by extending it constantly after its horizon. -/
theorem diskFlowGood_of_diskSol {Wc : PCode} {T : ℝ≥0} {z : ℂ} {y : ℝ → ℂ}
    (h : DiskSol (decodeAngle Wc) T z y) :
    diskFlowGood (Wc,T,encodeDiskCurve (fun u => y (min T u:ℝ≥0))) := by
  let W := decodeAngle Wc
  let f (u : ℝ≥0) := y (min T u:ℝ≥0)
  have hmaps (u : ℝ≥0) : ((min T u:ℝ≥0):ℝ)∈Icc 0 (T:ℝ) := ⟨(min T u).2,NNReal.coe_le_coe.2 (min_le_left _ _)⟩
  have hf : Continuous f := (diskSol_continuousOn h).comp_continuous
    (NNReal.continuous_coe.comp (continuous_const.min continuous_id)) hmaps
  have he := decodeDiskCurve_encode hf
  change diskFlowGood (Wc,T,encodeDiskCurve f)
  unfold diskFlowGood
  simp only [Prod.fst,Prod.snd,he]
  refine ⟨trivial,fun v => by simp [f,min_assoc],?_,?_⟩
  · have hyD := h.2.1 (right_mem_Icc.2 T.2)
    have hρ : ‖y T‖<1 := mem_ball_zero_iff.1 hyD
    obtain ⟨n,hn⟩ := exists_nat_gt (1-‖y T‖)⁻¹
    refine ⟨n,fun v => ?_⟩
    have hp : 0<1-‖y T‖ := sub_pos.2 hρ
    have hq : 1/((n:ℝ)+1)≤1-‖y T‖ := by
      have hn' : (1-‖y T‖)⁻¹≤(n:ℝ)+1 := by linarith
      apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
      have hh := mul_le_mul_of_nonneg_right hn' hp.le
      rw [inv_mul_cancel₀ hp.ne'] at hh
      nlinarith
    have hl := IGBlueprint.Lib.N21_3.norm_diskSol_le h (hmaps (v:ℝ).toNNReal)
    change ‖y _‖≤_
    linarith
  · intro v
    let u := min T (v:ℝ).toNNReal
    have hu : (u:ℝ)∈Icc 0 (T:ℝ) := hmaps _
    have hY : ContinuousOn y (Icc 0 (u:ℝ)) := (diskSol_continuousOn h).mono (Icc_subset_Icc_right hu.2)
    let F (r : ℝ) := radField W r (y r)
    have hfc : ContinuousOn F (Icc 0 (u:ℝ)) := by
      have hcis : Continuous cis := by unfold cis;fun_prop
      have hx := hY.mul (hcis.comp ((continuous_decodeAngle Wc).comp continuous_real_toNNReal).neg).continuousOn
      have hn (r : ℝ) (hr : r∈Icc 0 (u:ℝ)) : 1-y r*cis (-W r.toNNReal)≠0 := by
        intro e
        have he' := congrArg norm (sub_eq_zero.1 e)
        rw [norm_one,norm_mul,norm_cis,mul_one] at he'
        have hh := mem_ball_zero_iff.1 (h.2.1 ⟨hr.1,hr.2.trans hu.2⟩)
        linarith
      exact hY.mul ((continuousOn_const.add hx).div (continuousOn_const.sub hx) hn)
    have hd (r : ℝ) (hr : r∈Ioo 0 (u:ℝ)) : HasDerivAt y (F r) r := by
      have hr' : r∈Ioo 0 (T:ℝ) := ⟨hr.1,hr.2.trans_le hu.2⟩
      exact (h.2.2 r (Ioo_subset_Icc_self hr')).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0:ℝ)≤(u:ℝ) from u.2) hY hd
      (hfc.intervalIntegrable_of_Icc u.2)
    have heq : ∫ r in (0:ℝ)..(u:ℝ),radField W r (f r.toNNReal)=∫ r in (0:ℝ)..(u:ℝ),F r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (show (0:ℝ)≤(u:ℝ) from u.2)] at hr
      have hrT : r.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 (hr.2.trans hu.2)
      simp only [f,min_eq_right hrT,Real.coe_toNNReal _ hr.1,F]
    change f u=f 0+∫ r in (0:ℝ)..(u:ℝ),radField W r (f r.toNNReal)
    rw [heq,hInt]
    simp [f,u,min_assoc]

end IGBlueprint.Lib.N21_1Pair
