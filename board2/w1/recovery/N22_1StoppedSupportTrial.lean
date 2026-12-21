import IGBlueprint.Lib.GapContraction
import IGBlueprint.Lib.N21_3CanonicalContract
import IGBlueprint.Lib.N21_3FourierStep
import IGBlueprint.Lib.N21_3Mart
import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.N22_1CollarWindows
import IGBlueprint.Lib.N22_1GaussianReader
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1KnownTilt
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1ResampleKernel
import IGBlueprint.Lib.N24_4Determine
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import InteractingSLE.Spec.Coupling.WholeField5Ext
import InteractingSLE.Spec.Coupling.WholeField5Germ
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/- Trial section CapacityLower -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 QuantumZipper.CA.Koebe SphereTopology

/-- A trace point has norm bounded by the reciprocal Koebe radius. -/
theorem trace_norm_le_capacity {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z∈e.trace s) :
    ‖z‖≤Real.exp s/koebeCovConst := by
  by_contra! h
  have hz0 : z≠0 := norm_ne_zero_iff.1 (ne_of_gt ((div_pos (Real.exp_pos _) koebeCovConst_pos).trans h))
  have hInv : ‖z⁻¹‖<koebeCovConst*Real.exp (-s) := by
    rw [norm_inv,Real.exp_neg]
    have h₁ := (inv_lt_inv₀ (div_pos (Real.exp_pos _) koebeCovConst_pos) (norm_pos_iff.2 hz0)).2 h
    rwa [inv_div,div_eq_mul_inv] at h₁
  have hh := closedBall_subset_recipImage_koebe hf hInv (show z⁻¹∈closedBall (0:ℂ) ‖z⁻¹‖ from mem_closedBall.2 (by simp))
  rw [image_recipChart hf (zero_mem_trace e s)] at hh
  change invert (pt z⁻¹)∈unboundedComp (e.trace s) at hh
  rw [invert_pt_of_ne (inv_ne_zero hz0),inv_inv] at hh
  exact unboundedComp_subset _ hh ⟨z,hz,rfl⟩

/-- Compact exits are uniformly bounded below in capacity whenever the
exit window contains a fixed disk about zero. -/
theorem capacity_lower_of_exit {e : PlaneRay} {V : Window} {r : ℝ} (hr : 0<r)
    (hV : ball (0:ℂ) r⊆points V) (he : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) :
    Real.log (r*koebeCovConst)≤e.exitTime V := by
  have hnorm : r≤‖e.η (e.exitTime V)‖ := by
    by_contra! h
    exact he.1 (hV (mem_ball.2 (by simpa using h)))
  have hbound := trace_norm_le_capacity ((hg.2.2.2 _ le_rfl).2.1.1)
    (show e.η (e.exitTime V)∈e.trace (e.exitTime V) from Or.inr ⟨_,le_rfl,rfl⟩)
  exact (Real.log_le_iff_le_exp (mul_pos hr koebeCovConst_pos)).2
    ((le_div_iff₀ koebeCovConst_pos).1 (hnorm.trans hbound))

end IGBlueprint.Lib.N22_1

/- Trial section FiniteGapContract -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint GapContraction

/-- Common-noise contraction needs the gap equation only up to the
observed horizon. In particular both solutions may be killed after t. -/
theorem finite_gap_contract (q ρ μ : ℝ) (hr : -2≤ρ) {B X Y : Angle} {s t : ℝ≥0}
    (hst : s≤t) (hXc : Continuous X) (hYc : Continuous Y)
    (hX : ∀ u≤t,noCollisionTime X u ∧
      X u=X 0+Real.sqrt q*B u-q*μ*u+(ρ+2)/2*cotInt X u)
    (hY : ∀ u≤t,noCollisionTime Y u ∧
      Y u=Y 0+Real.sqrt q*B u-q*μ*u+(ρ+2)/2*cotInt Y u) :
    |X t-Y t|≤Real.exp (-((ρ+2)/4)*((t:ℝ)-s))*|X s-Y s| := by
  set a := (ρ + 2) / 2 with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; linarith
  set T : ℝ := (t : ℝ) with hT_def
  set S : ℝ := (s : ℝ) with hS_def
  have hST : S ≤ T := hst
  have hS0 : 0 ≤ S := s.2
  let fX : ℝ → ℝ := fun u => Real.cot (X u.toNNReal / 2)
  let fY : ℝ → ℝ := fun u => Real.cot (Y u.toNNReal / 2)
  have hIX : IntervalIntegrable fX volume 0 T := intervalIntegrable_cot hXc ((hX t le_rfl).1)
  have hIY : IntervalIntegrable fY volume 0 T := intervalIntegrable_cot hYc ((hY t le_rfl).1)
  let D : ℝ → ℝ := fun u => (X 0 - Y 0) + a * ((∫ v in (0 : ℝ)..u, fX v) - ∫ v in (0 : ℝ)..u, fY v)
  have hD : ∀ τ : ℝ≥0, τ≤t → D τ = X τ - Y τ := by
    intro τ hτ
    have e1 := (hX τ hτ).2
    have e2 := (hY τ hτ).2
    simp only [D, fX, fY]
    unfold cotInt at e1 e2
    rw [e1, e2]
    ring
  let E : ℝ → ℝ := fun u => Real.exp (a * u) * (D u * D u)
  -- absolute continuity
  have h0T : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hsub : uIcc S T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hST, uIcc_of_le (hS0.trans hST)]
    exact Icc_subset_Icc hS0 le_rfl
  have hAX := (hIX.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hAY := (hIY.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => X 0 - Y 0) S T :=
    (LipschitzWith.const (X 0 - Y 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hAD : AbsolutelyContinuousOnInterval D S T :=
    hconst.add ((hAX.sub hAY).const_mul a)
  have hexp : AbsolutelyContinuousOnInterval (fun u => Real.exp (a * u)) S T :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
  have hAE : AbsolutelyContinuousOnInterval E S T := hexp.mul (hAD.mul hAD)
  have hFTC := hAE.integral_deriv_eq_sub
  -- the derivative is nonpositive almost everywhere
  have hcolX := (hX t le_rfl).1.1
  have hcolY := (hY t le_rfl).1.1
  rw [ae_restrict_iff' measurableSet_Icc] at hcolX hcolY
  have hderX := hIX.ae_hasDerivAt_integral
  have hderY := hIY.ae_hasDerivAt_integral
  have hneg : ∀ᵐ u ∂volume.restrict (Icc S T), deriv E u ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcolX, hcolY, hderX, hderY] with u hux huy hdx hdy hu
    have hu0 : u ∈ Icc 0 T := ⟨hS0.trans hu.1, hu.2⟩
    have hu0' : u ∈ uIcc 0 T := by rw [uIcc_of_le (hS0.trans hST)]; exact hu0
    have hDX := hdx hu0' 0 h0T
    have hDY := hdy hu0' 0 h0T
    have hDD : HasDerivAt D (a * (fX u - fY u)) u := by
      have := ((hDX.sub hDY).const_mul a).const_add (X 0 - Y 0)
      exact this
    have hexpd : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * u) * a) u := by
      have := ((hasDerivAt_id u).const_mul a).exp
      simpa [mul_comm] using this
    have hEd := hexpd.mul (hDD.mul hDD)
    rw [show deriv E u = _ from hEd.deriv]
    have hDu : D u = X u.toNNReal - Y u.toNNReal := by
      have := hD u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu0.2)
      rwa [Real.coe_toNNReal _ hu0.1] at this
    have key := cot_half_monotone (hux hu0) (huy hu0)
    simp only [Pi.mul_apply, fX, fY]
    rw [hDu]
    set d := X u.toNNReal - Y u.toNNReal
    set c := Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2)
    have hE0 : 0 < Real.exp (a * u) := Real.exp_pos _
    have hea : 0 ≤ Real.exp (a * u) * a := mul_nonneg hE0.le ha
    have hk : 0 ≤ -(d * d + 2 * (d * c)) := by nlinarith
    nlinarith [mul_nonneg hea hk]
  have hint : ∫ u in S..T, deriv E u ≤ 0 := by
    have := intervalIntegral.integral_nonneg_of_ae_restrict hST
      (f := fun u => -deriv E u) (by filter_upwards [hneg] with u hu; simp only [Pi.zero_apply]; linarith)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hE : E T ≤ E S := by linarith
  -- conclude
  have hDT := hD t le_rfl
  have hDS := hD s hst
  simp only [E] at hE
  rw [hDT, hDS] at hE
  set dT := X t - Y t
  set dS := X s - Y s
  have hkey : dT ^ 2 ≤ (Real.exp (-((ρ + 2) / 4) * (T - S)) * |dS|) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have he : ((2 : ℕ) : ℝ) * (-((ρ + 2) / 4) * (T - S)) = a * S - a * T := by
      rw [ha_def]; push_cast; ring
    rw [he, Real.exp_sub]
    have hT0 : 0 < Real.exp (a * T) := Real.exp_pos _
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith
  exact abs_le_of_sq_le_sq hkey (by positivity)

end IGBlueprint.Lib.N22_1

/- Trial section PassiveContract -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

theorem oldPoint_congr_driver_on {e f : PlaneRay} {s t : ℝ} (h : EqOn e.U f.U (Icc s t))
    {x y : ℝ} (hst : s≤t) : e.oldPoint s t x y ↔ f.oldPoint s t x y := by
  constructor
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨g,?_,?_,fun u hu=>?_⟩
    · rwa [←h (left_mem_Icc.2 hst)]
    · rwa [←h (right_mem_Icc.2 hst)]
    · rw [←h hu]
      exact hg u hu
  · rintro ⟨g,hs,ht,hg⟩
    refine ⟨g,?_,?_,fun u hu=>?_⟩
    · rwa [h (left_mem_Icc.2 hst)]
    · rwa [h (right_mem_Icc.2 hst)]
    · rw [h hu]
      exact hg u hu

private theorem mem_open_between_closure {S : Set ℝ} (hS : Set.OrdConnected S)
    {a b c : ℝ} (ha : a∈closure S) (hb : b∈closure S) (hac : a<c) (hcb : c<b) : c∈S := by
  obtain ⟨x,hxc,hx⟩ := mem_closure_iff.1 ha (Iio c) isOpen_Iio hac
  obtain ⟨y,hyc,hy⟩ := mem_closure_iff.1 hb (Ioi c) isOpen_Ioi hcb
  exact hS.out hx hy ⟨hxc.le,hyc.le⟩

/-- Coherent passive marks contract on every interval with a surviving
old boundary point. The argument also covers an endpoint of the surviving
image by passage to interior angles. -/
theorem passive_cut_contract_ordered {e f : PlaneRay} {s t : ℝ} (he : e.passiveTo t) (hf : f.passiveTo t)
    (hU : EqOn e.U f.U (Icc s t)) (hUc : Continuous e.U) (hst : s<t)
    (hsurv : {y : ℝ | ∃ x,e.oldPoint s t x y}.Nonempty)
    (horder : e.cut t≤f.cut t) :
    Real.exp t*(f.cut t-e.cut t)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
  let S := {y : ℝ | ∃ x,e.oldPoint s t x y}
  have hS : OrdConnected S := oldPoint_image_ordConnected hUc hst.le
  have hS' : {y : ℝ | ∃ x,f.oldPoint s t x y}=S := by
    ext y
    simp only [S,mem_setOf_eq]
    exact exists_congr fun x=>(oldPoint_congr_driver_on (x:=x) (y:=y) hU hst.le).symm
  have hec := (he.2 s t hst le_rfl hsurv).1
  have hfc := (hf.2 s t hst le_rfl (hS'.symm ▸ hsurv)).1
  change e.cut t∈closure S at hec
  rw [hS'] at hfc
  rcases eq_or_lt_of_le horder with hEq|hLt
  · rw [hEq,sub_self,zero_pow (by norm_num),mul_zero]
    positivity
  let D := f.cut t-e.cut t
  have hD : 0<D := sub_pos.2 hLt
  let a (n : ℕ) := e.cut t+D/((n:ℝ)+3)
  let b (n : ℕ) := f.cut t-D/((n:ℝ)+3)
  have hab (n : ℕ) : e.cut t<a n ∧ a n<b n ∧ b n<f.cut t := by
    have hd : 3≤(n:ℝ)+3 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hsmall : 0<D/((n:ℝ)+3) := by positivity
    have hBound : D/((n:ℝ)+3)≤D/3 := div_le_div_of_nonneg_left hD.le (by norm_num) hd
    unfold a b D at *
    constructor
    · linarith
    · constructor <;> linarith
  have hbound (n : ℕ) : Real.exp t*(b n-a n)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
    have haS := mem_open_between_closure hS hec hfc (hab n).1 ((hab n).2.1.trans (hab n).2.2)
    have hbS := mem_open_between_closure hS hec hfc ((hab n).1.trans (hab n).2.1) (hab n).2.2
    obtain ⟨x,g,hgs,hgt,hg⟩ := haS
    obtain ⟨y,h,hhs,hht,hh⟩ := hbS
    have hxold : e.oldPoint s t x (a n) := ⟨g,hgs,hgt,hg⟩
    have hyold : f.oldPoint s t y (b n) := (oldPoint_congr_driver_on (x:=y) (y:=b n) hU hst.le).1 ⟨h,hhs,hht,hh⟩
    have hx : e.cut s≤x := by
      by_contra hn
      push_neg at hn
      exact ((not_lt.2 (hab n).1.le) ((he.1 s t hst le_rfl x (a n) hxold).1 hn))
    have hy : y≤f.cut s := by
      by_contra hn
      push_neg at hn
      exact ((not_lt.2 (hab n).2.2.le) ((hf.1 s t hst le_rfl y (b n) hyold).2 hn))
    have hxy : x<y := by
      have hgt' : g t<h t := by linarith [(hab n).2.1]
      have hgs' := old_path_order hst.le hg hh hgt'
      linarith
    have hbc := old_path_contract hst.le hg hh
    have hdiffT : h t-g t=b n-a n := by linarith
    have hdiffS : h s-g s=y-x := by linarith
    rw [hdiffT,hdiffS] at hbc
    have hsq : (y-x)^2≤(f.cut s-e.cut s)^2 := by
      apply pow_le_pow_left₀ (sub_nonneg.2 hxy.le) _ 2
      linarith
    exact hbc.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
  have hε : Tendsto (fun n : ℕ=>D/((n:ℝ)+3)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
    have h' := h.const_mul D
    simpa [Function.comp_apply,Nat.cast_add,div_eq_mul_inv,show (2:ℝ)+1=3 by norm_num,add_assoc] using h'
  have ha : Tendsto a atTop (𝓝 (e.cut t)) := by simpa [a] using tendsto_const_nhds.add hε
  have hb : Tendsto b atTop (𝓝 (f.cut t)) := by simpa [b] using tendsto_const_nhds.sub hε
  exact le_of_tendsto_of_tendsto (((hb.sub ha).pow 2).const_mul _) tendsto_const_nhds
    (Eventually.of_forall hbound)

theorem passive_cut_contract {e f : PlaneRay} {s t : ℝ} (he : e.passiveTo t) (hf : f.passiveTo t)
    (hU : EqOn e.U f.U (Icc s t)) (hUc : Continuous e.U) (hVc : Continuous f.U) (hst : s<t)
    (hsurv : {y : ℝ | ∃ x,e.oldPoint s t x y}.Nonempty) :
    Real.exp t*(f.cut t-e.cut t)^2≤Real.exp s*(f.cut s-e.cut s)^2 := by
  rcases le_total (e.cut t) (f.cut t) with h|h
  · exact passive_cut_contract_ordered he hf hU hUc hst hsurv h
  · have hsurv' : {y : ℝ | ∃ x,f.oldPoint s t x y}.Nonempty := by
      obtain ⟨y,x,hx⟩ := hsurv
      exact ⟨y,x,(oldPoint_congr_driver_on (x:=x) (y:=y) hU hst.le).1 hx⟩
    have hh := passive_cut_contract_ordered hf he hU.symm hVc hst hsurv' h
    convert hh using 1 <;> ring

end IGBlueprint.Lib.N22_1

/- Trial section RealCharStep -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib.N24_4 N21_3

theorem real_weight_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω→ℝ} (hF : Measurable F)
    {w : Ω→ℝ} (hw : Integrable w P)
    (h : ∀ n : ℝ,(∫ x,cis (n*F x)*(w x:ℂ) ∂P)=0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A,w x ∂P=0 := by
  let μ := P.withDensity fun x=>ENNReal.ofReal (w x+|w x|)
  let ν := P.withDensity fun x=>ENNReal.ofReal |w x|
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hw.add hw.abs).2
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw.abs.2
  have h0 (x : Ω) : 0≤w x+|w x| := by linarith [neg_le_abs (w x)]
  have key (g : Ω→ℂ) (hg : Measurable g) (hb : ∀ x,‖g x‖≤1) :
      (∫ x,g x ∂μ)=(∫ x,g x*(w x:ℂ) ∂P)+∫ x,g x ∂ν := by
    rw [show μ=P.withDensity _ from rfl,show ν=P.withDensity _ from rfl,
      weighted_integral (w:=fun x=>w x+|w x|) (hw.add hw.abs) h0,weighted_integral (w:=fun x=>|w x|) hw.abs (fun _=>abs_nonneg _) ]
    simp only [Complex.ofReal_add,mul_add]
    exact integral_add (hw.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall hb))
      (hw.abs.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall hb))
  have he : μ.map F=ν.map F := by
    apply Measure.ext_of_charFun
    funext n
    simp only [charFun_apply_real,←cis]
    rw [integral_map hF.aemeasurable (show Continuous (fun z : ℝ=>cis (n*z)) from N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      integral_map hF.aemeasurable (show Continuous (fun z : ℝ=>cis (n*z)) from N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      key (fun x=>cis (n*F x)) (N21_2.continuous_cis.measurable.comp (measurable_const.mul hF)) (fun x=>by rw [IGBlueprint.Lib.norm_cis]),h n,zero_add]
  let g (x : Ω) : ℂ := A.indicator (fun _=>1) (F x)
  have hg : Measurable g := (measurable_const.indicator hA).comp hF
  have hb (x : Ω) : ‖g x‖≤1 := by by_cases hx : F x∈A <;> simp [g,hx]
  have hk := key g hg hb
  have hEq : (∫ x,g x ∂μ)=∫ x,g x ∂ν := by
    rw [← integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,
      ← integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,he]
  have hz : (∫ x,g x*(w x:ℂ) ∂P)=0 := by rw [hEq] at hk;exact add_right_cancel (hk.symm.trans (zero_add _).symm)
  have hg' : (fun x=>g x*(w x:ℂ))=(F ⁻¹' A).indicator (fun x=>(w x:ℂ)) := by
    funext x
    by_cases hx : F x∈A <;> simp [g,hx]
  rw [hg',integral_indicator (hF hA)] at hz
  change (∫ x,(w x:ℂ) ∂P.restrict (F ⁻¹' A))=0 at hz
  have hcast := Complex.ofRealCLM.integral_comp_comm (μ:=P.restrict (F ⁻¹' A)) (φ:=w) hw.integrableOn
  simp only [Complex.ofRealCLM_apply] at hcast
  rw [hz] at hcast
  exact Complex.ofReal_eq_zero.mp hcast.symm

theorem condExp_eq_of_real_char_step {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]  {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F : Ω→ℝ} (hF : @Measurable Ω (ℝ) mΩ _ F)
    {v w : Ω→ℝ} (hv : Integrable v P) (hw : Integrable w P)
    (hwm : StronglyMeasurable[G] w)
    (h : ∀ n : ℝ,P[fun x=>cis (n*F x)*((v x-w x:ℝ):ℂ)|G]=ᵐ[P] 0) :
    P[v|G ⊔ observed F]=ᵐ[P] w := by
  apply @condExp_eq_of_intersections Ω mΩ P _ G (observed F) hG hF.comap_le v w hv hw hwm
  intro A B hA hB
  obtain ⟨C,hC,rfl⟩ := hB
  have hAi : MeasurableSet[mΩ] A := hG _ hA
  let Q := P.restrict A
  have hint : Integrable (fun x=>v x-w x) Q := (hv.sub hw).integrableOn
  have hz : ∀ n : ℝ,(∫ x,cis (n*F x)*((v x-w x:ℝ):ℂ) ∂Q)=0 := by
    intro n
    have hfn : @Measurable Ω ℂ mΩ _ (fun x=>cis (n*F x)) := N21_2.continuous_cis.measurable.comp (measurable_const.mul hF)
    have hXi : Integrable (fun x=>cis (n*F x)*((v x-w x:ℝ):ℂ)) P :=
      (hv.sub hw).ofReal.bdd_mul hfn.aestronglyMeasurable (ae_of_all P (fun x=>show ‖cis (n*F x)‖≤(1:ℝ) by rw [IGBlueprint.Lib.norm_cis]))
    change ∫ x in A,cis (n*F x)*((v x-w x:ℝ):ℂ) ∂P=0
    rw [← setIntegral_condExp hG hXi hA,integral_congr_ae (ae_restrict_of_ae (h n))]
    simp
  have hh := @real_weight_zero Ω mΩ Q F hF (fun x=>v x-w x) hint hz C hC
  change ∫ x,(v x-w x) ∂(P.restrict A).restrict (F ⁻¹' C)=0 at hh
  rw [Measure.restrict_restrict (hF hC),inter_comm] at hh
  exact hh

end IGBlueprint.Lib.N22_1

/- Trial section CenterExp -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N21_3 InteractingSLE.WholeField

/-- The real Gaussian conditional law at the stopped clock gives an
exponential martingale at all real frequencies, with its actual
stopped variance. -/
theorem center_exp_martingale {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (A : ℝ≥0→Ω→H) (hA : ∀ u,Measurable (A u))
    (hℱ : ∀ u,ℱ u=readSigma P (A u))
    {Y : Ω→ℝ} (hY : Measurable Y)
    (hi : ∀ a : ℝ,Integrable (fun ω=>Real.exp (a*Y ω)) P)
    (N : ℝ≥0→Ω→ℝ) (hN : StronglyAdapted ℱ N)
    (ℓ : ℝ≥0→Ω→ℝ≥0) (hℓ : ∀ u,Measurable[ℱ u] (ℓ u))
    (C : ℝ) (hV : ∀ u,∀ᵐ ω∂P,0≤C-ℓ u ω)
    (hG : ∀ u,∃ K : Kernel H ℝ,∃ _ : IsMarkovKernel K,Given P (A u) Y K ∧
      ∀ᵐ ω∂P,K (A u ω)=gaussianReal (N u ω) (C-ℓ u ω).toNNReal) :
    ∀ a : ℝ,Martingale (fun u ω=>Real.exp (a*N u ω-a^2*(ℓ u ω:ℝ)/2)) ℱ P := by
  intro a
  have hCE (u : ℝ≥0) :
      P[fun ω=>Real.exp (a*Y ω)|ℱ u]=ᵐ[P]
        fun ω=>Real.exp (a*N u ω+a^2*(C-(ℓ u ω:ℝ))/2) := by
    obtain ⟨K,hKm,hGiven,hGauss⟩ := hG u
    letI := hKm
    have hK := given_kernel_unique (given_condDistrib hGiven.1 hGiven.2.1) hGiven
    have hcond : ∀ᵐ x∂P,condDistrib Y (A u) P (A u x)=gaussianReal (N u x) (C-ℓ u x).toNNReal := by
      filter_upwards [hK,hGauss] with x hx hy
      exact hx.trans hy
    rw [hℱ u]
    refine (condExp_read_eq_observed (hA u) (hi a)).trans
      ((condExp_ae_eq_integral_condDistrib (hA u) hY.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable (hi a)).trans ?_)
    filter_upwards [hcond,hV u] with x hx hv
    rw [hx]
    change mgf id (gaussianReal (N u x) (C-ℓ u x).toNNReal) a=_
    rw [mgf_id_gaussianReal,Real.coe_toNNReal _ hv]
    congr 1
    ring
  let c := Real.exp (-(a^2*C/2))
  have hmart := Martingale.smul c (martingale_condExp (fun ω=>Real.exp (a*Y ω)) ℱ)
  have had : StronglyAdapted ℱ (fun u ω=>Real.exp (a*N u ω-a^2*(ℓ u ω:ℝ)/2)) := by
    intro u
    exact (Real.measurable_exp.comp (((hN u).measurable.const_mul a).sub
      (((NNReal.continuous_coe.measurable.comp (hℓ u)).const_mul (a^2)).div_const 2))).stronglyMeasurable
  apply hmart.congr had
  intro u
  filter_upwards [hCE u] with x hx
  change c*P[fun ω=>Real.exp (a*Y ω)|ℱ u] x=_
  rw [hx,show c=Real.exp (-(a^2*C/2)) from rfl,←Real.exp_add]
  congr 1
  ring

/-- The initial center is observed at time zero. Its exponential is
a bounded inverse factor on each normalized finite center slab. -/
theorem center_exp_normalize {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {N : ℝ≥0→Ω→ℝ} {ℓ : ℝ≥0→Ω→ℝ≥0}
    (hN : StronglyAdapted ℱ N) (hℓ : ∀ u,Measurable[ℱ u] (ℓ u))
    {K : ℝ} (hB : ∀ᵐ x∂P,|N 0 x|≤K) (a : ℝ)
    (hM : Martingale (fun t x=>Real.exp (a*N t x-a^2*(ℓ t x:ℝ)/2)) ℱ P) :
    Martingale (fun t x=>Real.exp (a*(N t x-N 0 x)-a^2*(ℓ t x:ℝ)/2)) ℱ P := by
  let f (t : ℝ≥0) (x : Ω) := Real.exp (a*N t x-a^2*(ℓ t x:ℝ)/2)
  let w (x : Ω) := Real.exp (-a*N 0 x)
  have hw (t : ℝ≥0) : StronglyMeasurable[ℱ t] w :=
    (Real.measurable_exp.comp (((hN 0).measurable.const_mul (-a)).mono (ℱ.mono bot_le) le_rfl)).stronglyMeasurable
  have hwb : ∀ᵐ x∂P,‖w x‖≤Real.exp (|a|*K) := by
    filter_upwards [hB] with x hx
    change |Real.exp (-a*N 0 x)|≤_
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    calc -a*N 0 x≤|-a*N 0 x| := le_abs_self _
         _=|a|*|N 0 x| := by rw [abs_mul,abs_neg]
         _≤_ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  let g (t : ℝ≥0) (x : Ω) := w x*f t x
  have hm : Martingale g ℱ P := by
    refine ⟨fun t=>(hw t).mul (hM.stronglyAdapted t),?_⟩
    intro s t hst
    have hi : Integrable (g t) P :=
      (hM.integrable t).bdd_mul ((hw t).mono (ℱ.le t)).aestronglyMeasurable hwb
    have hh := condExp_mul_of_aestronglyMeasurable_left (m:=ℱ s)
      (hw s).aestronglyMeasurable hi (hM.integrable t)
    filter_upwards [hh,hM.2 s t hst] with x hx hy
    change _=w x*f s x
    rw [hx,hy]
  convert hm using 1
  funext t x
  unfold g f w
  rw [←Real.exp_add]
  congr 1
  ring

/-- The explicit independent completion of the stopped center is
available from its real exponential martingales. -/
theorem stopped_center_exp_completion {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒲 : Filtration ℝ≥0 mΞ}
    {N : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} {B : ℝ≥0→Ξ→ℝ}
    (hNc : ∀ x,Continuous (N · x)) (hN0 : ∀ x,N 0 x=0)
    (hstop : ∀ t x,N (min t (T x)) x=N t x)
    (hTm : ∀ t,Measurable[ℱ t] (fun x=>min t (T x)))
    (hM : ∀ a : ℝ,Martingale (fun t x=>Real.exp (a*N t x-a^2*((min t (T x)):ℝ)/2)) ℱ P)
    (hB : IsFilteredPreBrownian B 𝒲 Q)
    (hBc : ∀ x,Continuous (B · x)) (hB0 : ∀ x,B 0 x=0) :
    IsFilteredBrownianReal (InteractingSLE.WholeField.prodFiltration ℱ 𝒲)
      (InteractingSLE.WholeField.complNoise N (fun t x=>min t (T x)) B) (P.prod Q) := by
  have hTC := isTCExpMartingale_annClock (𝒢:=fun _ : ℕ=>ℱ) (S:=fun _=>T)
    (fun _=>monotone_const) (fun _=>monotone_const) (fun _=>hTm) hNc hN0
    (fun _ a=>by simpa only [hstop] using hM a)
  have hClock : InteractingSLE.WholeField.annClock (fun _ : ℕ=>T)=fun t x=>min t (T x) := by
    funext t x
    simp [InteractingSLE.WholeField.annClock]
  rw [InteractingSLE.WholeField.iSupFiltration_const,hClock] at hTC
  simp_rw [hstop] at hTC
  exact (InteractingSLE.WholeField.IsTCExpMartingale.isFilteredBrownianReal_complNoise hTC hB hBc hB0).1

end IGBlueprint.Lib.N22_1

/- Trial section ConditionalTransfer -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The deterministic seam identity at almost every marked history
identifies the actual resampled conditional law. The target
conditional measure can be specified on each sample, with
measurability recovered from the actual normalized kernel. -/
theorem conditional_transfer_of_seam {Ω H X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [SigmaFinite P] {R : Ω→H} {F : Ω→X}
    (hR : Measurable R) (hF : Measurable F) [SigmaFinite (P.map R)]
    (K K' : Kernel H X) [IsMarkovKernel K] [IsMarkovKernel K']
    (hK : Given P R F K)
    (L : Kernel X Y) [IsMarkovKernel L]
    {d : X→ℝ≥0∞} (hd : Measurable d)
    {c : H→ℝ≥0∞} (hc : Measurable c)
    (hseam : ∀ᵐ z∂P.map R,(K z).withDensity d=c z • K' z)
    (hcfin : ∀ᵐ z∂P.map R,c z≠∞)
    (hcpos : ∀ᵐ z∂P.map R,c z≠0) :
    let T := P.withDensity (d∘F)
    let J := T ⊗ₘ L.comap F hF
    J.map (R∘Prod.fst)=(P.map R).withDensity c ∧
    Given J (R∘Prod.fst) Prod.snd (L ∘ₖ K') ∧
    SigmaFinite (J.map (R∘Prod.fst)) := by
  intro T J
  obtain ⟨hTR,hTF⟩ := given_known_tilt hR hF
    (given_sigmaFinite_pair hR hF hK) hd hc hseam
  have hTfinite : SigmaFinite (T.map R) := by
    rw [show T.map R=(P.map R).withDensity c from hTR]
    exact SigmaFinite.withDensity_of_ne_top hcfin
  letI := hTfinite
  haveI : SigmaFinite T := by
    apply SigmaFinite.of_map _ hR.aemeasurable
    infer_instance
  have hpair := resample_kernel_pair hR hF L (given_sigmaFinite_pair hR hF hTF)
  change J.map (fun x=>(R x.1,x.2))=T.map R ⊗ₘ (L ∘ₖ K') at hpair
  have hJR : J.map (R∘Prod.fst)=T.map R := by
    rw [show J.map (R∘Prod.fst)=(J.map (fun x=>(R x.1,x.2))).map Prod.fst from
      (Measure.map_map measurable_fst ((hR.comp measurable_fst).prodMk measurable_snd)).symm,
      hpair]
    exact Measure.fst_compProd _ _
  refine ⟨hJR.trans hTR,?_,hJR.symm ▸ hTfinite⟩
  refine ⟨(hR.comp measurable_fst).aemeasurable,measurable_snd.aemeasurable,
    (L ∘ₖ K').measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have h := congrArg (fun μ : Measure (H×Y)=>μ (A×ˢ B)) hpair
  rw [Measure.map_apply ((hR.comp measurable_fst).prodMk measurable_snd) (hA.prod hB),
    Measure.compProd_apply_prod hA hB,←hJR,
    setLIntegral_map hA ((L ∘ₖ K').measurable_coe hB) (hR.comp measurable_fst)] at h
  exact h

end IGBlueprint.Lib.N22_1

/- Trial section CollarTestSplit -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A test overlapping the conditioning collar is the sum of a test
away from the unwanted side and a test directly observed on the collar. -/
theorem split_test_at_collar {U Y C : Window} (hYU : Y≤U)
    (φ : Test U) (hφ : tsupport φ∩closure (points C)⊆points Y) :
    ∃ f : Test U,∃ g : Test Y,
      φ=f+testIncl Y U g ∧ Disjoint (tsupport f) (points C) ∧ tsupport f⊆tsupport φ := by
  let K := tsupport φ∩closure (points C)
  have hK : IsCompact K := φ.hasCompactSupport.inter_right isClosed_closure
  obtain ⟨χ,_,hχ⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=Y) hK hφ
  let g : Test Y := ⟨fun z=>χ z*φ z,χ.contDiff.mul φ.contDiff,
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  let f := φ-testIncl Y U g
  refine ⟨f,g,by simp [f],?_,?_⟩
  have hfun : (f : ℂ→ℝ)=fun z=>(1-χ z)*φ z := by
    ext z
    change φ z-(testIncl Y U g) z=_
    rw [show (testIncl Y U g) z=g z from congrFun (coe_testIncl hYU g) z]
    change φ z-χ z*φ z=_
    ring
  have hfs : tsupport f⊆tsupport φ := by
    rw [hfun]
    exact tsupport_mul_subset_right
  · apply Set.disjoint_left.2
    intro z hzf hzC
    have hzK : z∈K := ⟨hfs hzf,subset_closure hzC⟩
    -- On C, every point in the support of φ belongs to K, where χ=1.
    have he : (f : ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [C.isOpen.mem_nhds hzC] with w hw
      rw [hfun]
      by_cases hws : w∈tsupport φ
      · rw [hχ (show w∈K from ⟨hws,subset_closure hw⟩),sub_self,zero_mul];rfl
      · rw [image_eq_zero_of_notMem_tsupport hws,mul_zero];rfl
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hzf
  · exact hfs

end IGBlueprint.Lib.N22_1

/- Trial section ObservedGaussianAdd -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Adding the evaluation of a test already observed in the collar
changes the conditional mean by its observed value and leaves the
variance unchanged, including at sigma-finite intensity. -/
theorem given_gaussian_add_observed {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} (hA : Measurable A) [SigmaFinite (P.map A)]
    {Y : Ω→ℝ} (hY : Measurable Y) {r f : H→ℝ}
    (hr : Measurable r) (hf : Measurable f) {v : ℝ≥0}
    (h : Given P A Y (fun z=>gaussianReal (r z) v)) :
    Given P A (fun x=>Y x+f (A x)) (fun z=>gaussianReal (r z+f z) v) := by
  let K₀ : Kernel H ℝ := Kernel.const H (gaussianReal 0 v)
  let K := (Kernel.id ×ₖ K₀).map (fun z : H×ℝ=>r z.1+z.2)
  let L := (Kernel.id ×ₖ K₀).map (fun z : H×ℝ=>r z.1+f z.1+z.2)
  have hKm : Measurable (fun z : H×ℝ=>r z.1+z.2) :=
    (hr.comp measurable_fst).add measurable_snd
  have hLm : Measurable (fun z : H×ℝ=>r z.1+f z.1+z.2) :=
    ((hr.add hf).comp measurable_fst).add measurable_snd
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hKm
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hLm
  have hK (z : H) : K z=gaussianReal (r z) v := by
    rw [show K=(Kernel.id ×ₖ K₀).map _ from rfl,Kernel.map_apply _ hKm,
      Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
      Measure.map_map hKm measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun y=>r z+y)=_
    rw [gaussianReal_map_const_add,zero_add]
  have hL (z : H) : L z=gaussianReal (r z+f z) v := by
    rw [show L=(Kernel.id ×ₖ K₀).map _ from rfl,Kernel.map_apply _ hLm,
      Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
      Measure.map_map hLm measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun y=>r z+f z+y)=_
    rw [gaussianReal_map_const_add,zero_add]
  have h' : Given P A Y K := N20_0.given_kernel_congr h (ae_of_all _ fun z=>(hK z).symm)
  have hEq (z : H) : (K z).map (fun y=>y+f z)=L z := by
    rw [hK,hL]
    simp_rw [add_comm _ (f z)]
    rw [gaussianReal_map_const_add,add_comm]
  have hg := given_recode_sigmaFinite hA hY h' measurable_id
    (measurable_snd.add (hf.comp measurable_fst)) L (ae_of_all _ hEq)
  exact N20_0.given_kernel_congr hg (ae_of_all _ hL)

end IGBlueprint.Lib.N22_1
