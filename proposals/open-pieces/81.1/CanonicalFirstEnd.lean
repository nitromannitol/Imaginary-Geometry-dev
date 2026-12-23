import IGBlueprint.Lib.N74_0FinMar
import IGBlueprint.S76LimitData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.N30_1RawClock

/-! # The first end of the canonical pair (piece of node 81.1), with the marginal law of node 74.0 put in

The two definitions are those of the node file, word for word. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N75_0Fin IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

/-- The capacity time of a parameter of the raw path of a ray. -/
def logit (x : ℝ) : ℝ := Real.log (x/(1-x))

/-- The inverse of `logit`. -/
def expit (y : ℝ) : ℝ := Real.exp y/(1+Real.exp y)

theorem expit_mem (y : ℝ) : expit y ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos y
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem logit_expit (y : ℝ) : logit (expit y) = y := by
  have h := Real.exp_pos y
  have h1 : expit y/(1-expit y) = Real.exp y := by
    unfold expit
    have h2 : (1:ℝ)+Real.exp y ≠ 0 := by positivity
    rw [one_sub_div h2, add_sub_cancel_right, div_div_div_cancel_right₀ h2, div_one]
  unfold logit
  rw [h1, Real.log_exp]

theorem logit_lt {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (h : x < y) : logit x < logit y := by
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h2 : 0 < 1-y := by linarith [hy.2]
  refine Real.log_lt_log (div_pos hx.1 h1) ?_
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem logit_le_iff {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) : logit x ≤ logit y ↔ x ≤ y := by
  constructor
  · intro h
    exact not_lt.1 fun hh => absurd (logit_lt hy hx hh) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (logit_lt hx hy h).le
    · rfl

/-- The argument of the tip is carried to the normalized path, and to the first visits of circles. -/
theorem curve_lift {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.physicalArg θ) :
    ∃ θ' : ℝ → ℝ, e.path.argLift θ' ∧ ∀ r > 0, θ' (e.path.firstRadius r) = θ (e.firstRadius r) := by
  set p := N24_5Ray.rawPath hg ht with hp
  have hpath : e.path = Curve.ofRaw p := N24_5Ray.path_eq_ofRaw hg ht
  have hmid (x : unitInterval) (h0 : 0 < (x:ℝ)) (h1 : (x:ℝ) < 1) : p x = pt (e.η (logit x)) := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_right (not_le.2 h0), ite_eq_left h1]
    rfl
  have hp0 (x : unitInterval) (h : (x:ℝ) ≤ 0) : p x = pt 0 := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_left h]
  have hp1 (x : unitInterval) (h : 1 ≤ (x:ℝ)) : p x = pole := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_right (by linarith), ite_eq_right (not_lt.2 h)]
  have hpt : Function.Injective (pt : ℂ → Sph) := fun a b h => OnePoint.coe_injective h
  have hnc : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
    intro a b hab
    by_contra hc
    push Not at hc
    have hab' : (a:ℝ) < b := hab
    obtain ⟨c, hac, hcb⟩ := exists_between hab'
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hc01 : c ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt a.2.1 hac, lt_of_lt_of_le hcb b.2.2⟩
    have hd01 : d ∈ Ioo (0:ℝ) 1 := ⟨hc01.1.trans hcd, lt_of_lt_of_le hdb b.2.2⟩
    have key (y : ℝ) (hy : y ∈ Icc (logit c) (logit d)) : pt (e.η y) = p a := by
      have hx := expit_mem y
      have h1 : c ≤ expit y := (logit_le_iff hc01 hx).1 (by rw [logit_expit]; exact hy.1)
      have h2 : expit y ≤ d := (logit_le_iff hx hd01).1 (by rw [logit_expit]; exact hy.2)
      have h3 := hc ⟨expit y, hx.1.le, hx.2.le⟩ ⟨show (a:ℝ) ≤ expit y from hac.le.trans h1,
        show expit y ≤ (b:ℝ) from h2.trans hdb.le⟩
      rw [hmid _ hx.1 hx.2] at h3
      simpa [logit_expit] using h3
    refine N24_5Ray.not_const_eta hg (logit_lt hc01 hd01 hcd) fun y hy => hpt ?_
    rw [key y hy, key _ (left_mem_Icc.2 (logit_lt hc01 hd01 hcd).le)]
  obtain ⟨E, hE, hEs, hE0, hE1, hrun⟩ := N30_1RawClock.exists_raw_clock hnc
  have hs0 : E.symm 0 = 0 := by
    conv_lhs => rw [← hE0]
    exact E.symm_apply_apply _
  have hs1 : E.symm 1 = 1 := by
    conv_lhs => rw [← hE1]
    exact E.symm_apply_apply _
  set w : ℝ → unitInterval := fun y => E.symm (projIcc 0 1 zero_le_one y) with hw
  have hw01 (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : (w y : ℝ) ∈ Ioo (0:ℝ) 1 := by
    have h : projIcc (0:ℝ) 1 zero_le_one y = ⟨y, hy.1.le, hy.2.le⟩ := projIcc_of_mem _ ⟨hy.1.le, hy.2.le⟩
    have h0 : (0 : unitInterval) < ⟨y, hy.1.le, hy.2.le⟩ := hy.1
    have h1 : (⟨y, hy.1.le, hy.2.le⟩ : unitInterval) < 1 := hy.2
    have h0' := hEs h0
    have h1' := hEs h1
    rw [hs0] at h0'
    rw [hs1] at h1'
    simp only [hw, h]
    exact ⟨h0', h1'⟩
  refine ⟨fun y => θ (logit (w y)), ⟨?_, ?_⟩, ?_⟩
  · have hwc : Continuous fun y => (w y : ℝ) :=
      continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
    refine hθ.1.comp_continuousOn (ContinuousOn.log (hwc.continuousOn.div
      (continuousOn_const.sub hwc.continuousOn) fun y hy => ?_) fun y hy => ?_)
    · have := (hw01 y hy).2
      exact (by linarith : (0:ℝ) < 1 - (w y : ℝ)).ne'
    · have h := hw01 y hy
      exact (div_pos h.1 (by linarith [h.2])).ne'
  · intro t ht'
    have h01 := hw01 t ht'
    have h : projIcc (0:ℝ) 1 zero_le_one t = ⟨t, ht'.1.le, ht'.2.le⟩ := projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩
    have hval : e.path.run t = pt (e.η (logit (w t))) := by
      have h2 := hrun (w t)
      have h3 : (E (w t) : ℝ) = t := by simp only [hw, h, E.apply_symm_apply]
      rw [h3, ← hpath] at h2
      rw [h2, hmid _ h01.1 h01.2]
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, fun hh => hne _ (hpt hh), ?_⟩
    exact (hθ.2 _).2
  · intro r hr
    obtain ⟨-, -, hT, hlt⟩ := N75_0Fin.timeStep e hg ht r hr
    set T := e.firstRadius r with hTdef
    have hx := expit_mem T
    set x0 : unitInterval := ⟨expit T, hx.1.le, hx.2.le⟩ with hx0
    have hrunx (x : unitInterval) : e.path.run (E x) = p x := by rw [hpath]; exact hrun x
    have hfirst : e.path.firstRadius r = (E x0 : ℝ) := by
      refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨(E x0).2, ?_⟩, ?_⟩
      · rw [hrunx, hmid x0 hx.1 hx.2]
        refine ⟨_, ?_, rfl⟩
        show ‖e.η (logit (expit T))‖ = r
        rw [logit_expit, hT]
      · rintro t (rfl | ⟨htI, htr⟩)
        · exact (E x0).2.2
        set x := E.symm ⟨t, htI⟩ with hxdef
        have htx : (E x : ℝ) = t := by rw [hxdef, E.apply_symm_apply]
        rw [← htx, hrunx] at htr
        obtain ⟨z, hz, hzp⟩ := htr
        have hz' : ‖z‖ = r := hz
        have h0 : 0 < (x:ℝ) := by
          refine not_le.1 fun hh => ?_
          rw [hp0 x hh] at hzp
          rw [hpt hzp, norm_zero] at hz'
          exact hr.ne hz'
        have h1 : (x:ℝ) < 1 := by
          refine not_le.1 fun hh => ?_
          rw [hp1 x hh] at hzp
          exact OnePoint.coe_ne_infty _ hzp
        rw [hmid x h0 h1] at hzp
        have h2 : T ≤ logit x := not_lt.1 fun hh => by
          have h3 := hlt _ hh
          rw [← hpt hzp, hz'] at h3
          exact lt_irrefl _ h3
        have h4 : x0 ≤ x := (logit_le_iff hx ⟨h0, h1⟩).1 (by rw [logit_expit]; exact h2)
        rw [← htx]
        exact hE.monotone h4
    have hwx : w (E x0 : ℝ) = x0 := by
      simp only [hw, projIcc_val, E.symm_apply_apply]
    show θ (logit (w (e.path.firstRadius r))) = θ T
    rw [hfirst, hwx]
    show θ (logit (expit T)) = θ T
    rw [logit_expit]

/-- The center of the driver has the expected rate in the past too. -/
theorem back_rate {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ,
    Tendsto (fun t => e.reciprocalCenter ρ t/t) atBot (𝓝 (-(2*q*μ)/(ρ+2))) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hρ2 : ρ+2 ≠ 0 := by linarith
  set P := wpLaw q ρ μ with hP
  have := (N38_6Fin.wp_law' μ hq hρ).1
  set Z : ℝ≥0 → PlaneRay → ℝ := fun s e => -(ρ+2)/(2*Real.sqrt q)*
    (e.reciprocalCenter ρ (-(s:ℝ))-e.reciprocalCenter ρ 0)+Real.sqrt q*μ*s with hZ
  have key (n : ℝ≥0) : ∃ B : ℝ≥0 → PlaneRay → ℝ, IsBrownianReal B P ∧ ∀ s ≤ n, ∀ e, Z s e = B (n-s) e - B n e := by
    obtain ⟨B, -, hB, he⟩ := N75_0Fin.driftStep q ρ μ hq hρ (-(n:ℝ))
    refine ⟨B, hB, fun s hs e => ?_⟩
    have h1 := he e (n-s)
    have h2 := he e n
    rw [NNReal.coe_sub hs] at h1
    rw [show -(n:ℝ)+((n:ℝ)-s) = -(s:ℝ) by ring] at h1
    rw [show -(n:ℝ)+(n:ℝ) = 0 by ring] at h2
    have h3 : e.reciprocalCenter ρ (-(s:ℝ))-e.reciprocalCenter ρ 0 =
        -2*(Real.sqrt q*B (n-s) e+q*μ*((n:ℝ)-s))/(ρ+2) - -2*(Real.sqrt q*B n e+q*μ*n)/(ρ+2) := by
      rw [← h1, ← h2]; ring
    have h4 : Real.sqrt q*Real.sqrt q = q := Real.mul_self_sqrt hq.le
    simp only [hZ, h3]
    field_simp
    linear_combination (μ*(s:ℝ))*h4
  have hGauss : IsGaussianProcess Z P := by
    refine ⟨fun I => ?_⟩
    set n := I.sup id with hn
    obtain ⟨B, hB, hZB⟩ := key n
    set J : Finset ℝ≥0 := insert n (I.image fun s => n-s) with hJ
    have hnJ : n ∈ J := Finset.mem_insert_self _ _
    have hmJ (s : I) : n-(s:ℝ≥0) ∈ J := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ s.2)
    set L : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun s =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨n-(s:ℝ≥0), hmJ s⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨n, hnJ⟩ with hL
    have h := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw J).map_fun L
    refine h.congr (Eventually.of_forall fun e => ?_)
    funext s
    have hs : (s:ℝ≥0) ≤ n := Finset.le_sup (f := id) s.2
    show B (n-(s:ℝ≥0)) e - B n e = Z s e
    rw [hZB s hs]
  have hmean (t : ℝ≥0) : ∫ e, Z t e ∂P = 0 := by
    obtain ⟨B, hB, hZB⟩ := key t
    have hB' := hB.toIsPreBrownianReal
    rw [show Z t = fun e => B (t-t) e - B t e from funext (hZB t le_rfl),
      integral_sub (hB'.integrable_eval _) (hB'.integrable_eval _), hB'.integral_eval, hB'.integral_eval, sub_zero]
  have hcov (s t : ℝ≥0) (hst : s ≤ t) : cov[Z s, Z t; P] = s := by
    obtain ⟨B, hB, hZB⟩ := key t
    have hB' := hB.toIsPreBrownianReal
    have hm (u : ℝ≥0) : MemLp (B u) 2 P := (hB'.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    rw [show Z s = B (t-s) - B t from funext (hZB s hst), show Z t = B (t-t) - B t from funext (hZB t le_rfl),
      tsub_self, covariance_sub_left (hm _) (hm _) ((hm _).sub (hm _)),
      covariance_sub_right (hm _) (hm _) (hm _), covariance_sub_right (hm _) (hm _) (hm _),
      hB'.covariance_eval, hB'.covariance_eval, hB'.covariance_eval, hB'.covariance_eval]
    rw [min_eq_right zero_le, min_eq_left (tsub_le_self : t-s ≤ t), min_eq_right zero_le, min_self,
      NNReal.coe_sub hst]
    simp
  have hcont : ∀ᵐ e ∂P, Continuous (Z · e) := by
    filter_upwards [(N38_6Fin.wp_law' μ hq hρ).2.1] with e he
    have hU := N24_5.continuous_U_of_generated he.1
    have hX : Continuous e.X := he.2.1
    have hc : Continuous fun t => e.reciprocalCenter ρ t := by
      unfold PlaneRay.reciprocalCenter PlaneRay.reciprocalU PlaneRay.reciprocalGap
      fun_prop
    exact (continuous_const.mul ((hc.comp NNReal.continuous_coe.neg).sub continuous_const)).add
      (continuous_const.mul NNReal.continuous_coe)
  have hZb : IsBrownianReal Z P :=
    { toIsPreBrownianReal := hGauss.isPreBrownianReal_of_covariance hmean hcov, cont := hcont }
  filter_upwards [QuantumZipper.BMLLN.ae_tendsto_div_atTop hZb] with e he
  have hneg : Tendsto (fun t : ℝ => (-t).toNNReal) atBot atTop :=
    tendsto_real_toNNReal_atTop.comp tendsto_neg_atBot_atTop
  have h1 := he.comp hneg
  have h2 : Tendsto (fun t : ℝ => e.reciprocalCenter ρ 0/t) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atBot tendsto_id
  have h3 := h2.add ((h1.sub_const (Real.sqrt q*μ)).const_mul (2*Real.sqrt q/(ρ+2)))
  have h4 : 0+2*Real.sqrt q/(ρ+2)*(0-Real.sqrt q*μ) = -(2*q*μ)/(ρ+2) := by
    have h5 : Real.sqrt q*Real.sqrt q = q := Real.mul_self_sqrt hq.le
    field_simp
    linear_combination (-(2*μ))*h5
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
  have hc : (((-t).toNNReal : ℝ≥0) : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
  simp only [Function.comp_apply, hZ, hc, neg_neg]
  have ht' : t ≠ 0 := ht.ne
  field_simp
  ring

/-- The winding rate of the first visits of small circles, read on the normalized path. -/
def EndSet (L : ℝ) : Set Curve :=
  {A | ∃ θ : ℝ → ℝ, A.argLift θ ∧ Tendsto (fun r => θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 L)}

theorem ray_end {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ,
    e.path ∈ EndSet (2*q*μ/(ρ+2)) := by
  obtain ⟨-, C, -, H⟩ := N75_0Fin.corrected q ρ μ hq hρ
  filter_upwards [N38_6Fin.wp_reg μ hq hρ, H, back_rate μ hq hρ] with e ⟨hg, ht, hne⟩ ⟨h1, h2⟩ hb
  obtain ⟨θ, hθ⟩ := N76_9Fin.exists_physicalArg (N24_5.continuous_η_of_generated hg) hne
  obtain ⟨b₀, -, h4⟩ := h2 (-θ) (by unfold negativeAngle; rwa [neg_neg])
  obtain ⟨θ', hlift, hfirst⟩ := curve_lift hg ht hne hθ
  refine ⟨θ', hlift, ?_⟩
  set K := C+fullTurn*|ρ|/(ρ+2)+|b₀| with hK
  set T : ℝ → ℝ := fun r => e.firstRadius r with hTd
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hinv : Tendsto (fun r => (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := hlog.inv_tendsto_atBot
  have hT (r : ℝ) (hr : 0 < r) : Real.log r - Real.log 4 ≤ T r ∧ T r ≤ Real.log r ∧ |θ (T r)+e.reciprocalCenter ρ (T r)| ≤ K := by
    obtain ⟨ha, hb', hc⟩ := h4 r hr
    rw [Real.log_div hr.ne' (by norm_num)] at ha
    refine ⟨ha, hb', ?_⟩
    have hd := h1 (T r)
    rw [abs_le] at hc hd ⊢
    have he := abs_le.1 (le_refl |b₀|)
    simp only [Pi.neg_apply] at hc
    constructor <;> linarith [hc.1, hc.2, hd.1, hd.2, he.1, he.2]
  have hTb : Tendsto T (𝓝[>] 0) atBot :=
    tendsto_atBot_mono' _ (by filter_upwards [self_mem_nhdsWithin] with r hr using (hT r hr).2.1) hlog
  have hratio : Tendsto (fun r => T r/Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have h5 : Tendsto (fun r => (T r-Real.log r)*(Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => Real.log 4*|(Real.log r)⁻¹|) ?_
        (by simpa using hinv.abs.const_mul (Real.log 4))
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨ha, hb', -⟩ := hT r hr
      have h4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h6 := h5.add_const 1
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [hlog.eventually_lt_atBot 0] with r hr
    have : Real.log r ≠ 0 := hr.ne
    field_simp
    ring
  have hrc := (hb.comp hTb).mul hratio
  have herr : Tendsto (fun r => (θ (T r)+e.reciprocalCenter ρ (T r))*(Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => K*|(Real.log r)⁻¹|) ?_ (by simpa using hinv.abs.const_mul K)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hT r hr).2.2 (abs_nonneg _)
  have h7 := herr.sub hrc
  rw [show (0:ℝ) - -(2*q*μ)/(ρ+2)*1 = 2*q*μ/(ρ+2) by ring] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_lt_atBot 0, hTb.eventually_lt_atBot 0] with r hr hl hTr
  have hl' : Real.log r ≠ 0 := hl.ne
  have hT' : T r ≠ 0 := hTr.ne
  rw [hfirst r hr]
  simp only [Function.comp_apply]
  show _ = θ (T r)/Real.log r
  field_simp
  ring

theorem trace_end {q ρ : ℝ} (μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) : ∀ᵐ A ∂wpTrace q ρ μ,
    A ∈ EndSet (2*q*μ/(ρ+2)) := by
  have := (N38_6Fin.wp_law' μ hq.1 hρ).1
  set Q := wpLaw q ρ μ with hQ
  set Nice : PlaneRay → Prop := fun e => (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ Continuous e.X) ∧
    N24_5.pathM e ∈ EndSet (2*q*μ/(ρ+2)) with hNice
  have hae : ∀ᵐ e ∂Q, Nice e := by
    filter_upwards [N38_6Fin.wp_reg μ hq.1 hρ, (N38_6Fin.wp_law' μ hq.1 hρ).2.1, ray_end μ hq.1 hρ] with e h1 h2 h3
    refine ⟨⟨h1.1, h1.2.1, h2.2.1⟩, ?_⟩
    rwa [← N24_5.path_eq_pathM (N24_5.mem_regSet h1.1 h1.2.1)]
  set N := toMeasurable Q {e | ¬ Nice e} with hNd
  have hN : Q N = 0 := by rw [measure_toMeasurable]; exact hae
  have hsub : ∀ e ∉ N, Nice e := fun e he => not_not.1 fun hh => he (subset_toMeasurable _ _ hh)
  set A := N23_1Fin.decodeRay ⁻¹' Nᶜ with hAd
  have hA : MeasurableSet A := N23_1Fin.measurable_decodeRay (measurableSet_toMeasurable _ _).compl
  have hf : Measurable (N24_5.pathM ∘ N23_1Fin.decodeRay) := N24_5.measurable_pathM.comp N23_1Fin.measurable_decodeRay
  set S := (N24_5.pathM ∘ N23_1Fin.decodeRay) '' A with hSd
  have hSG : S ⊆ EndSet (2*q*μ/(ρ+2)) := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hsub _ hc).2
  have hS : AnalyticSet S := hA.analyticSet_image hf
  have hQm : wpTrace q ρ μ = Q.map N24_5.pathM := N73_1Fin.wpTrace_eq hq hρ
  rw [hQm]
  have hnull : NullMeasurableSet S (Q.map N24_5.pathM) :=
    InteractingSLE.analyticSet_nullMeasurableSet hS _
  have h0 : (Q.map N24_5.pathM) Sᶜ = 0 := by
    rw [Measure.map_apply₀ N24_5.measurable_pathM.aemeasurable hnull.compl]
    refine measure_mono_null (fun e he => ?_) hN
    by_contra hh
    obtain ⟨⟨hg, htr, hX⟩, -⟩ := hsub e hh
    have h3 : N23_1Fin.decodeRay (N23_1Fin.encodeRay e) = e :=
      N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg, hX⟩
    refine he ⟨N23_1Fin.encodeRay e, ?_, ?_⟩
    · rw [hAd, mem_preimage, h3]; exact hh
    · simp only [Function.comp_apply, h3]
  refine (ae_iff.2 h0).mono fun x hx => hSG hx

end IGBlueprint.Piece

namespace IGBlueprint.Root811

attribute [-instance] curveTopology

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- In the canonical law the statistic of the first end is the parameter. -/
def CanonicalFirstEnd : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  ∀ᵐ x ∂canonicalPair p β, firstEnd p x.1 β

theorem canonicalFirstEnd_of_marg (h : ∀ p : PairParameters, p.good → ∀ β : ℝ,
    (canonicalPair p β).map Prod.fst = wpTrace p.q p.ρ (-β / Real.sqrt p.q)) : CanonicalFirstEnd := by
  intro p hp β
  have hq : 0 < p.q ∧ p.q < 4 := hp.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq.1
  have hlam : lam p.q = π/Real.sqrt p.q := rfl
  have hρ2 : p.ρ+2 = p.r*Real.sqrt p.q/π := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    rw [hlam]
    field_simp
    ring
  have hρ : -2 < p.ρ := by
    have h1 : 0 < p.r*Real.sqrt p.q/π := div_pos (mul_pos hr hsq) Real.pi_pos
    linarith
  have hA := IGBlueprint.Piece.trace_end (-β/Real.sqrt p.q) hq hρ
  rw [← h p hp β] at hA
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hA] with x ⟨θ, hθ, ht⟩
  refine ⟨θ, hθ, ?_⟩
  have e : -(AnnularCut.γ p)*(2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2)) = β := by
    have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.1.le
    have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
    have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    have hr' : p.r ≠ 0 := hr.ne'
    unfold AnnularCut.γ fullTurn
    rw [hρ2]
    field_simp
    linear_combination (-β)*h1
  have h2 := ht.const_mul (-(AnnularCut.γ p))
  rw [e] at h2
  exact h2.congr fun r => (mul_div_assoc _ _ _).symm

theorem canonicalFirstEnd : CanonicalFirstEnd :=
  canonicalFirstEnd_of_marg fun p hp β => (IGBlueprint.Lib.N74_0Fin.marginalStep p hp β).1

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.canonicalFirstEnd
