import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr16
import IGBlueprint.Lib.N79_1Dkr33

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 35906 to 36172. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefDriver.lean -/
section
set_option autoImplicit false

/-! CutRef, the driver part: the word of the grown cut reads the driver of the radial path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute

namespace IGBlueprint.CutRefDriver
open IGBlueprint.Lib.RadGen

/-- the capacity grows, so the tip of a generated disk path does not stay on the circle -/
theorem tip_leaves_circle {W : Angle} {a b : ℝ≥0} (hab : a < b) (hW : Continuous W) (ha : diskGenerated W a)
    (hb : diskGenerated W b) (h : ∀ s ∈ Ioc a b, 1 ≤ ‖radialTip W s‖) : False := by
  have hWc : ∀ T : ℝ≥0, ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) := fun T =>
    (hW.comp continuous_real_toNNReal).continuousOn
  have hsame : D \ radialTip W '' Icc 0 b = D \ radialTip W '' Icc 0 a := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      exact ⟨hz, fun ⟨s, hs, e⟩ => hn ⟨s, ⟨hs.1, hs.2.trans hab.le⟩, e⟩⟩
    · rintro ⟨hz, hn⟩
      refine ⟨hz, fun ⟨s, hs, e⟩ => ?_⟩
      rcases le_or_gt s a with hsa | hsa
      · exact hn ⟨s, ⟨hs.1, hsa⟩, e⟩
      · have h1 := h s ⟨hsa, hs.2⟩
        rw [e] at h1
        exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 h1)
  have hU : radialDomain W b = radialDomain W a := by
    rw [hb.2.2.2.2.2, ha.2.2.2.2.2, hsame]
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hf0 : radialInv W a 0 = 0 := by
    have h1 := radialInv_radialMap (zero_mem_radialDomain (hWc a))
    rwa [N21_3.radialMap_zero] at h1
  have hmaps : MapsTo (radialMap W b ∘ radialInv W a) D D := fun z hz =>
    radialMap_mem (by rw [hU]; exact (bijOn_radialInv (hWc a)).mapsTo hz)
  have hdiff : DifferentiableOn ℂ (radialMap W b ∘ radialInv W a) D :=
    (N36_3.differentiableOn_radialMap (hWc b)).comp (radialInv_differentiableOn (hWc a)) fun z hz => by
      rw [hU]; exact (bijOn_radialInv (hWc a)).mapsTo hz
  have hder : HasDerivAt (radialMap W b ∘ radialInv W a)
      ((Real.exp b : ℂ) * Complex.exp (-(((a : ℝ) : ℂ)))) 0 := by
    have h1 := hasDerivAt_radialMap_zero (hWc b)
    rw [← hf0] at h1
    have h2 := h1.comp 0 (radialInv_hasDerivAt_zero (hWc a))
    exact h2
  have h00 : (radialMap W b ∘ radialInv W a) 0 = 0 := by
    change radialMap W b (radialInv W a 0) = 0
    rw [hf0, N21_3.radialMap_zero]
  have hm2 : MapsTo (radialMap W b ∘ radialInv W a) (ball (0 : ℂ) 1)
      (closedBall ((radialMap W b ∘ radialInv W a) 0) 1) := by
    rw [h00]; exact fun z hz => ball_subset_closedBall (hmaps hz)
  have hn := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hm2 one_pos
  rw [div_one, hder.deriv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.exp_add] at hn
  have : (a : ℝ) < b := by exact_mod_cast hab
  exact absurd hn (not_le.2 (Real.one_lt_exp_iff.2 (by linarith)))

/-- s4's `logPoint_contJ`, copied -/
theorem logPoint_contJ (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcl := hI.2.2.2.2.1.2
  have hin : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) {w : ℂ | w.re ∈ Ioo 0 I.modulus}
      (pt '' AnnularCut.ring I.modulus) := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hclos : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} = {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
    change closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have h2 := hin.closure hc
  rw [hclos] at h2
  exact hcl.comp hc.continuousOn h2

/-- s4's `logPoint_domainJ`, copied -/
theorem logPoint_domainJ (I : AnnularCut) (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hst : I.stub = e.prefixTo I.time) : ∀ w ∈ I.openStrip, I.logPoint w ∈ e.domain I.time := by
  intro w hw
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : I.logPoint w ∈ I.region := by
    refine hbij.mapsTo ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hw'.2]
  have h2 : I.logPoint w ∈ connectedComponentIn I.stub.traceᶜ pole := not_not.1 hmem.2
  rw [hst, IGBlueprint.Lib.N23_1.prefix_trace_eq hg] at h2
  exact h2

/-- s4's glued ray -/
def gluedRayJ (I : AnnularCut) (r : Radial) : PlaneRay :=
  ⟨glued I r, fun _ => 0, IGBlueprint.Lib.N20_0.exteriorTipM (glued I r)⟩

/-- the stub and the radial arc up to the time `t`, joined, are the ray `e` up to `I.time + t` -/
theorem stub_join_arc (I : AnnularCut) (hI : I.marked) {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (hse : I.stub = e.prefixTo I.time) (hsf : I.stub = f.prefixTo I.time) (hfr : f = refRay I)
    (r : Radial) (hW : Continuous r.W) (hin : (e.inward I.time).W = r.W) (t : ℝ≥0) (A : Curve)
    (hA : RadialArc I r t A) : I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo (I.time + t) := by
  obtain ⟨ht0, Pt, hPc, -, hPu, hPint, -, rfl⟩ := hA
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have htr : f.trace I.time = e.trace I.time := by
    rw [← N26_1.prefixTo_finiteTrace_eq (hf I.time), ← N26_1.prefixTo_finiteTrace_eq (he I.time), ← hsf, ← hse]
  have hinv : f.inv I.time = e.inv I.time := by unfold PlaneRay.inv; rw [htr]
  have hstep : ∀ u : ℝ≥0, e.step I.time u := fun u =>
    ((he (I.time + u)).2.2.2 I.time (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl
  have hgen : ∀ u : ℝ≥0, diskGenerated r.W u := fun u => hin ▸ (hstep u).1
  have key : ∀ u ∈ Icc 0 t, 0 < (Pt u).re → I.logPoint (Pt u) = pt (e.η (I.time + u)) := by
    intro u hu hpos
    obtain ⟨h1, h2, -⟩ := (hPu u hu.2).2 hpos
    have hdom := logPoint_domainJ I hI hf hsf _ h1
    have hrd : reciprocalDisk (f.trace I.time) I.time (f.inv I.time) :=
      ((hf I.time).2.2.2 I.time le_rfl).2.1.1
    have hx : ∃ q ∈ disc, f.inv I.time q = I.logPoint (Pt u) := hrd.1.1.2.2.1.surjOn hdom
    have hj : f.j I.time (I.logPoint (Pt u)) ∈ disc ∧ f.inv I.time (f.j I.time (I.logPoint (Pt u))) =
        I.logPoint (Pt u) := Classical.epsilon_spec hx
    obtain ⟨z, -, hz⟩ := hj.1
    have hv : value (f.j I.time (I.logPoint (Pt u))) = radialTip r.W u := by
      rw [← h2, hfr]; rfl
    rw [← hz] at hv
    have hz' : z = radialTip r.W u := hv
    have h3 := (hstep u).2.1
    have h4 : (e.inward I.time).tip u = radialTip r.W u := by
      change radialTip (e.inward I.time).W u = _
      rw [hin]
    rw [h4, ← hinv, ← hz', hz, hj.2] at h3
    exact h3
  have hdense : Icc 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ 0 < (Pt u).re} := by
    intro u hu
    by_contra hc
    rw [Metric.mem_closure_iff] at hc
    push Not at hc
    obtain ⟨ε, hε, hfar⟩ := hc
    obtain ⟨a, b, hab, hbt, hnear⟩ : ∃ a b : ℝ≥0, a < b ∧ b ≤ t ∧ ∀ v ∈ Ioc a b, dist u v < ε := by
      have hdist : ∀ v : ℝ≥0, dist u v = |(u : ℝ) - v| := fun v => rfl
      have hε2 : ((ε / 2).toNNReal : ℝ) = ε / 2 := Real.coe_toNNReal _ (by linarith)
      have hpos : 0 < (ε / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
      rcases hu.2.lt_or_eq with h | h
      · refine ⟨u, min t (u + (ε / 2).toNNReal), lt_min h (lt_add_of_pos_right _ hpos), min_le_left _ _,
          fun v hv => ?_⟩
        have h1 : (u : ℝ) < v := by exact_mod_cast hv.1
        have h2 : (v : ℝ) ≤ u + ε / 2 := by
          have := hv.2.trans (min_le_right _ _)
          rw [← hε2]; exact_mod_cast this
        rw [hdist, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · refine ⟨t - (ε / 2).toNNReal, t, tsub_lt_self ht0 hpos, le_rfl, fun v hv => ?_⟩
        have h1 : (t : ℝ) - ε / 2 < v := by
          have h3 : t < v + (ε / 2).toNNReal := lt_add_of_tsub_lt_right hv.1
          have h4 : (t : ℝ) < v + ε / 2 := by rw [← hε2]; exact_mod_cast h3
          linarith
        have h2 : (v : ℝ) ≤ t := by exact_mod_cast hv.2
        rw [hdist, h, abs_of_nonneg (by linarith)]
        linarith
    refine tip_leaves_circle hab hW (hgen a) (hgen b) fun v hv => ?_
    have hvt : v ∈ Icc 0 t := ⟨bot_le, hv.2.trans hbt⟩
    by_contra hlt
    have hpos := hPint v hvt.2 (not_le.1 hlt)
    exact absurd (hfar v ⟨hvt, hpos⟩) (not_le.2 (hnear v hv))
  have hη := (IGBlueprint.Lib.N20_0.continuous_of_generated he).2
  have hPm : MapsTo Pt (Icc 0 t) {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu =>
    Ico_subset_Icc_self (hPu u hu.2).1
  have hall : EqOn (fun u => I.logPoint (Pt u)) (fun u : ℝ≥0 => pt (e.η (I.time + u))) (Icc 0 t) :=
    EqOn.of_subset_closure (fun u hu => key u hu.1 hu.2) ((logPoint_contJ I hI).comp hPc hPm)
      (OnePoint.continuous_coe.comp (hη.comp (continuous_const.add NNReal.continuous_coe))).continuousOn
      (fun u hu => hu.1) hdense
  have hmul : ∀ s ∈ Icc (0 : ℝ) 1, s.toNNReal * t ∈ Icc 0 t := fun s hs =>
    ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩
  have hFc : ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * t))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      (hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmul)
  have hΦ : ContinuousOn (I.logPoint ∘ value) ((fun s : ℝ => pt (Pt (s.toNNReal * t))) '' Icc 0 1) := by
    have h1 : ContinuousOn (I.logPoint ∘ value) (pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
        ((logPoint_contJ I hI).congr fun w _ => rfl)
    refine h1.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, hPm (hmul s hs), rfl⟩
  have hmap : (Curve.ofFun fun s : ℝ => pt (Pt (s.toNNReal * t))).map (I.logPoint ∘ value) =
      e.portion I.time (I.time + t) := by
    rw [N47_2Fin.map_ofFun hFc hΦ]
    refine N5_2.ofFun_congr fun s hs => ?_
    change I.logPoint (Pt (s.toNNReal * t)) = pt (e.η (I.time + (I.time + t - I.time) * s))
    have h1 := hall (hmul s hs)
    change I.logPoint (Pt (s.toNNReal * t)) = pt (e.η (I.time + ((s.toNNReal * t : ℝ≥0) : ℝ))) at h1
    rw [h1, NNReal.coe_mul, Real.coe_toNNReal _ hs.1, add_sub_cancel_left, mul_comm]
  rw [hmap, hse]
  exact prefix_join he (lt_add_of_pos_right _ ht0')

/-- **The driver of the grown cut is the driver of the radial path**, up to whole turns, and its time is the sum. -/
theorem word_driver (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (r : Radial) (hW : Continuous r.W)
    (hr0 : r.W 0 = (refRay I).w I.time) (hgen : (gluedRayJ I r).generated)
    (hst : I.stub = (gluedRayJ I r).prefixTo I.time) (t : ℝ≥0) (A : Curve) (hA : RadialArc I r t A)
    (hJst : J.stub = I.stub.join (A.map (I.logPoint ∘ value))) :
    J.time = I.time + t ∧ ∃ n : ℤ, (refRay J).w J.time = r.W t + n * (2 * π) := by
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hTJ : IGBlueprint.QLines.TipRead J := hJ.2.2.2.2.2.2.2.1
  obtain ⟨hgI, hsI, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec hTI
  obtain ⟨hgJ, hsJ, -⟩ : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hTJ
  have ht0 : 0 < t := hA.1
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
  have hform : ∀ u : ℝ≥0, glued I r (I.time + u) = (refRay I).U I.time - (r.W u - r.W 0) := by
    intro u
    by_cases h : I.time + (u : ℝ) ≤ I.time
    · have hu0 : u = 0 := by
        have : (u : ℝ) ≤ 0 := by linarith
        exact le_antisymm (by exact_mod_cast this) bot_le
      subst hu0
      simp [hat]
    · change (if I.time + (u : ℝ) ≤ I.time then (refRay I).U (I.time + u) else
        (refRay I).U I.time - (r.W (I.time + (u : ℝ) - I.time).toNNReal - r.W 0)) = _
      rw [if_neg h, add_sub_cancel_left, Real.toNNReal_coe]
  have hin : ((gluedRayJ I r).inward I.time).W = r.W := by
    funext u
    have hw : (gluedRayJ I r).w I.time = r.W 0 := by
      rw [hr0]
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    change (gluedRayJ I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hw, hform u, hat]
    ring
  have hpre : (refRay J).prefixTo J.time = (gluedRayJ I r).prefixTo (I.time + t) := by
    rw [← hsJ, hJst]
    exact stub_join_arc I hI hgen hgI hst hsI rfl r hW hin t A hA
  obtain ⟨htime, hcis⟩ := drivers_of_prefix hgJ hgen hpre
  refine ⟨htime, ?_⟩
  have hfr : ∀ x : ℝ, cis (fracTurn x) = cis x := fun x => by
    have h := Complex.norm_mul_exp_arg_mul_I (cis x)
    have hn : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    rw [hn, Complex.ofReal_one, one_mul] at h
    exact h
  have hneg : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by
    unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hadd : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : cis ((refRay J).w J.time) = cis (r.W t) := by
    change cis (-fracTurn ((refRay J).U J.time)) = _
    rw [hneg, hfr, hcis, ← hneg, htime]
    change cis (-(glued I r (I.time + t))) = _
    have h0 : r.W 0 = -fracTurn ((refRay I).U I.time) := hr0
    rw [hform t, show -((refRay I).U I.time - (r.W t - r.W 0)) = r.W t + (-(refRay I).U I.time - r.W 0) by ring,
      hadd]
    have h2 : cis (-(refRay I).U I.time - r.W 0) = 1 := by
      rw [sub_eq_add_neg, hadd, h0, neg_neg, hfr, hneg]
      exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
    rw [h2, mul_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  simpa using h2

/-- s4's `ref_glue` (proved in s4's file, hypothesis here) -/
def RefGlue (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ r ∂radial p.q 0 (refWord p I),
    (gluedRayJ I r).generated ∧ I.stub = (gluedRayJ I r).prefixTo I.time

/-- **CutRef, driver part.** -/
theorem driver_ae (p : PairParameters) (hρ : -2 < p.ρ) (hgl : RefGlue p) (I : AnnularCut) (hI : I.marked)
    (hsep : I.separated) (hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π)) (s : ℝ)
    (τ : Radial → ℝ≥0) (J : Radial → AnnularCut)
    (hJ : ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (J r)) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (J r).time = I.time + τ r ∧
      ∃ n : ℤ, (refWord p (J r)).w = r.W (τ r) + n * (2 * π) := by
  have h0 := IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hx
  filter_upwards [hJ, hgl I hI hsep, h0] with r hJr hr h0
  obtain ⟨A, hA, -, hm, -, -, -, hst, -⟩ := hJr
  exact word_driver I (J r) hI hm r h0.2.1 h0.2.2.2.2.1 hr.1 hr.2 (τ r) A hA hst

end IGBlueprint.CutRefDriver

end

end
