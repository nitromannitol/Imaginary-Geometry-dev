import IGBlueprint.Lib.N81_2FinWnd
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N36_2FinLnk

/-!
# Node 81.2, `StubStatistic`: the ray and its initial piece

Taken over from `81.2/Root81_2Initial4.lean` of the other group (lines 6740 to 7381), text and names unchanged; what the library has already is left out.
-/

section RayHelpers

set_option autoImplicit false
noncomputable section Nc_RayHelpers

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
    ∃ θ' : ℝ → ℝ, e.path.argLift θ' ∧ ∀ r > 0, e.path.firstRadius r ∈ Ioo (0:ℝ) 1 ∧
      θ' (e.path.firstRadius r) = θ (e.firstRadius r) := by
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
    have h0 : (0 : unitInterval) < x0 := hx.1
    have h1 : x0 < 1 := hx.2
    have h0' := hE h0
    have h1' := hE h1
    rw [hE0] at h0'
    rw [hE1] at h1'
    rw [hfirst]
    refine ⟨⟨h0', h1'⟩, ?_⟩
    show θ (logit (w (E x0 : ℝ))) = θ T
    rw [hwx]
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
  rw [(hfirst r hr).2]
  simp only [Function.comp_apply]
  show _ = θ (T r)/Real.log r
  field_simp
  ring

end IGBlueprint.Piece

end Nc_RayHelpers
end RayHelpers

section StubHelpers

set_option autoImplicit false
noncomputable section Nc_StubHelpers

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece

open IGBlueprint IGBlueprint.Lib

/-! ### The initial piece of a ray as a parametrised curve -/

/-- The initial piece run through on the unit interval. -/
def prun (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_prun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (prun η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (ite_eq_left (le_of_lt hy)).symm
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        exact ite_eq_left (mem_Iic.1 hy)
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [ite_eq_left (le_refl (0:ℝ))]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (ite_eq_right (not_le.2 hy)).symm
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (ite_eq_right (not_le.2 hy)).symm
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold prun
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have h0' : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, h0']

/-- The initial piece of a generated ray as a raw curve. -/
def prefRaw {e : PlaneRay} (hg : e.generated) (s : ℝ) : RawCurve :=
  ⟨fun u => pt (prun e.η s u), OnePoint.continuous_coe.comp
    (continuous_prun (N24_5.continuous_η_of_generated hg) (hg 0).1 s)⟩

private theorem prefixTo_eq_ofRaw {e : PlaneRay} (hg : e.generated) (s : ℝ) : e.prefixTo s = Curve.ofRaw (prefRaw hg s) := by
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, prefRaw hg s u = (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (e.η (s + Real.log t))) u := by
    intro u
    change pt (prun e.η s u) = _
    unfold prun
    by_cases hu : (u : ℝ) = 0
    · simp [hu]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
      simp [hu, h0]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- The argument of the tip is carried to the initial piece, and to the first visits of small circles. -/
theorem prefix_lift {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.physicalArg θ) (s : ℝ) :
    ∃ θ' : ℝ → ℝ, (e.prefixTo s).argLift θ' ∧ ∀ r > 0, r < ‖e.η (s-1)‖ →
      (e.prefixTo s).firstRadius r ∈ Ioo (0:ℝ) 1 ∧ θ' ((e.prefixTo s).firstRadius r) = θ (e.firstRadius r) := by
  set p := prefRaw hg s with hp
  have hpath : e.prefixTo s = Curve.ofRaw p := prefixTo_eq_ofRaw hg s
  have hmid (x : unitInterval) (h0 : 0 < (x:ℝ)) : p x = pt (e.η (s + Real.log x)) := by
    show pt (prun e.η s x) = _
    unfold prun
    rw [ite_eq_right h0.ne']
  have hp0 (x : unitInterval) (h : (x:ℝ) = 0) : p x = pt 0 := by
    show pt (prun e.η s x) = _
    unfold prun
    rw [ite_eq_left h]
  have hpt : Function.Injective (pt : ℂ → Sph) := fun a b h => OnePoint.coe_injective h
  have hnc : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
    intro a b hab
    by_contra hc
    push Not at hc
    have hab' : (a:ℝ) < b := hab
    obtain ⟨c, hac, hcb⟩ := exists_between hab'
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hc0 : 0 < c := lt_of_le_of_lt a.2.1 hac
    have hd0 : 0 < d := hc0.trans hcd
    have key (y : ℝ) (hy : y ∈ Icc (s + Real.log c) (s + Real.log d)) : pt (e.η y) = p a := by
      have h1 : c ≤ Real.exp (y-s) := by
        rw [← Real.log_le_iff_le_exp hc0]; linarith [hy.1]
      have h2 : Real.exp (y-s) ≤ d := by
        rw [← Real.le_log_iff_exp_le hd0]; linarith [hy.2]
      have hx1 : Real.exp (y-s) ≤ 1 := h2.trans (hdb.le.trans b.2.2)
      have h3 := hc ⟨Real.exp (y-s), (Real.exp_pos _).le, hx1⟩ ⟨show (a:ℝ) ≤ Real.exp (y-s) from hac.le.trans h1,
        show Real.exp (y-s) ≤ (b:ℝ) from h2.trans hdb.le⟩
      rw [hmid _ (Real.exp_pos _)] at h3
      simpa [Real.log_exp] using h3
    have hlt : s + Real.log c < s + Real.log d := by
      have := Real.log_lt_log hc0 hcd
      linarith
    refine N24_5Ray.not_const_eta hg hlt fun y hy => hpt ?_
    rw [key y hy, key _ (left_mem_Icc.2 hlt.le)]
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
  refine ⟨fun y => θ (s + Real.log (w y)), ⟨?_, ?_⟩, ?_⟩
  · have hwc : Continuous fun y => (w y : ℝ) :=
      continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
    refine hθ.1.comp_continuousOn (continuousOn_const.add
      (ContinuousOn.log hwc.continuousOn fun y hy => ?_))
    exact (hw01 y hy).1.ne'
  · intro t ht'
    have h01 := hw01 t ht'
    have h : projIcc (0:ℝ) 1 zero_le_one t = ⟨t, ht'.1.le, ht'.2.le⟩ := projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩
    have hval : (e.prefixTo s).run t = pt (e.η (s + Real.log (w t))) := by
      have h2 := hrun (w t)
      have h3 : (E (w t) : ℝ) = t := by simp only [hw, h, E.apply_symm_apply]
      rw [h3, ← hpath] at h2
      rw [h2, hmid _ h01.1]
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, fun hh => hne _ (hpt hh), ?_⟩
    exact (hθ.2 _).2
  · intro r hr hrs
    obtain ⟨-, -, hT, hlt⟩ := N75_0Fin.timeStep e hg ht r hr
    set T := e.firstRadius r with hTdef
    have hTs : T ≤ s-1 := not_lt.1 fun hh => absurd (hlt _ hh) (not_lt.2 hrs.le)
    have hx1 : Real.exp (T-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set x0 : unitInterval := ⟨Real.exp (T-s), (Real.exp_pos _).le, hx1.le⟩ with hx0
    have hrunx (x : unitInterval) : (e.prefixTo s).run (E x) = p x := by rw [hpath]; exact hrun x
    have hlog : s + Real.log (x0:ℝ) = T := by
      show s + Real.log (Real.exp (T-s)) = T
      rw [Real.log_exp]; ring
    have hfirst : (e.prefixTo s).firstRadius r = (E x0 : ℝ) := by
      refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨(E x0).2, ?_⟩, ?_⟩
      · rw [hrunx, hmid x0 (Real.exp_pos _), hlog]
        exact ⟨_, hT, rfl⟩
      · rintro t (rfl | ⟨htI, htr⟩)
        · exact (E x0).2.2
        set x := E.symm ⟨t, htI⟩ with hxdef
        have htx : (E x : ℝ) = t := by rw [hxdef, E.apply_symm_apply]
        rw [← htx, hrunx] at htr
        obtain ⟨z, hz, hzp⟩ := htr
        have hz' : ‖z‖ = r := hz
        have h0 : 0 < (x:ℝ) := by
          refine lt_of_le_of_ne x.2.1 fun hh => ?_
          rw [hp0 x hh.symm] at hzp
          rw [hpt hzp, norm_zero] at hz'
          exact hr.ne hz'
        rw [hmid x h0] at hzp
        have h2 : T ≤ s + Real.log x := not_lt.1 fun hh => by
          have h3 := hlt _ hh
          rw [← hpt hzp, hz'] at h3
          exact lt_irrefl _ h3
        have h4 : x0 ≤ x := by
          show Real.exp (T-s) ≤ (x:ℝ)
          rw [← Real.le_log_iff_exp_le h0]; linarith
        rw [← htx]
        exact hE.monotone h4
    have h0 : (0 : unitInterval) < x0 := Real.exp_pos (T-s)
    have h1 : x0 < 1 := hx1
    have h0' := hE h0
    have h1' := hE h1
    rw [hE0] at h0'
    rw [hE1] at h1'
    have hwx : w (E x0 : ℝ) = x0 := by
      simp only [hw, projIcc_val, E.symm_apply_apply]
    rw [hfirst]
    refine ⟨⟨h0', h1'⟩, ?_⟩
    show θ (s + Real.log (w (E x0 : ℝ))) = θ T
    rw [hwx, hlog]

/-! ### The statistic -/

/-- The winding rate at the start of a curve, read along the radii `1/(n+2)`. -/
def stubStat (g : ℝ) (c : Curve) : ℝ :=
  limUnder atTop fun n : ℕ => -g * wind c (1/2) (c.firstRadius (1/((n:ℝ)+2))) / Real.log (1/((n:ℝ)+2))

theorem measurable_stubStat (g : ℝ) : Measurable (stubStat g) := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  exact ((measurable_const.mul (measurable_wind measurable_const (measurable_firstRadius _))).div_const
    _).stronglyMeasurable

/-- The statistic of any initial piece of a ray is the winding rate of the whole path at the start. -/
theorem stub_value (g s : ℝ) {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.path.argLift θ) {j : ℝ}
    (hj : Tendsto (fun r => -g*θ (e.path.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 j)) :
    stubStat g (e.prefixTo s) = j := by
  obtain ⟨Θ, hΘ⟩ := N76_9Fin.exists_physicalArg (N24_5.continuous_η_of_generated hg) hne
  obtain ⟨θp, hp, hpf⟩ := curve_lift hg ht hne hΘ
  obtain ⟨θs, hs, hsf⟩ := prefix_lift hg ht hne hΘ s
  set r0 : ℕ → ℝ := fun n => 1/((n:ℝ)+2) with hr0
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h3 : Tendsto r0 atTop (𝓝[>] 0) := by
    have : r0 = fun n : ℕ => ((n:ℝ)+2)⁻¹ := by
      funext n; simp only [hr0, one_div]
    rw [this]
    exact tendsto_inv_atTop_nhdsGT_zero.comp h2
  have hl0 : Tendsto (fun n => (Real.log (r0 n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_nhdsGT_zero.comp h3).inv_tendsto_atBot
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hsmall : ∀ᶠ n in atTop, r0 n < ‖e.η (s-1)‖ :=
    (h3.mono_right nhdsWithin_le_nhds).eventually_lt_const (norm_pos_iff.2 (hne _))
  have h := (hj.comp h3).add (hl0.const_mul (g*(θs (1/2) - θp (1/2) + θ (1/2))))
  rw [mul_zero, add_zero] at h
  refine Tendsto.limUnder_eq (h.congr' ?_)
  filter_upwards [hsmall] with n hn
  have hr : 0 < r0 n := by positivity
  obtain ⟨hpm, hpv⟩ := hpf (r0 n) hr
  obtain ⟨hsm, hsv⟩ := hsf (r0 n) hr hn
  have e1 := wind_eq hθ hhalf hpm
  have e2 := wind_eq hp hhalf hpm
  have e3 := wind_eq hs hhalf hsm
  have e4 : θ (e.path.firstRadius (r0 n)) = Θ (e.firstRadius (r0 n)) - θp (1/2) + θ (1/2) := by
    linarith
  change _ = -g * wind (e.prefixTo s) (1/2) ((e.prefixTo s).firstRadius (r0 n)) / Real.log (r0 n)
  simp only [Function.comp_apply]
  rw [e3, hsv, e4]
  ring

/-! ### The ray of a proper curve with stub geometry -/

theorem prefix_nonempty {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- The tip of the ray is a point of the curve, at a time which is not the first one. -/
theorem tip_time {A : Curve} (h : stubGeometry A) :
    ∃ τ : ℝ → ℝ, (∀ s, τ s ∈ Ioc (0:ℝ) 1 ∧ A.run (τ s) = pt ((coordinateRay A).η s)) ∧ Tendsto τ atTop (𝓝 1) := by
  have hg : (coordinateRay A).generated := h.2.1
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have hlim : Tendsto ((coordinateRay A).capTime A) atTop (𝓝 1) := h.2.2.2.2.2.2.1
  choose τ hτ using prefix_nonempty h
  have hle : ∀ s, (coordinateRay A).capTime A s ≤ τ s := fun s =>
    csInf_le ⟨0, fun t ht => ht.1.1⟩ (hτ s)
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  refine ⟨τ, fun s => ⟨⟨((h0 (s-1)).trans_lt (hm (by linarith))).trans_le (hle s), (hτ s).1.2⟩, ?_⟩, ?_⟩
  · rw [← N31_6.finish_part A 0 (τ s), (hτ s).2, N27_1.PrefixState.finish_prefixTo hg]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle fun s => (hτ s).1.2

/-- The ray of a proper curve with an argument runs off to infinity and avoids the origin. -/
theorem ray_facts {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ) ∧ ∀ s, (coordinateRay A).η s ≠ 0 := by
  obtain ⟨τ, hτ, hτ1⟩ := tip_time h
  have h2 : A.run 1 = pole := hA.2.1
  refine ⟨?_, fun s hs => ?_⟩
  · have h1 : Tendsto (fun s => pt ((coordinateRay A).η s)) atTop (𝓝 (A.run 1)) :=
      (((N17_2Window.continuous_run A).tendsto 1).comp hτ1).congr fun s => (hτ s).2
    rw [h2] at h1
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
      tendsto_comap_iff]
    exact h1
  · have hlt : τ s < 1 := lt_of_le_of_ne (hτ s).1.2 fun hh => by
      have h3 := (hτ s).2
      rw [hh, h2] at h3
      exact OnePoint.coe_ne_infty _ h3.symm
    refine (hθ.2 _ ⟨(hτ s).1.1, hlt⟩).2.1 ?_
    rw [(hτ s).2, hs]

/-! ### The initial piece of the stationary ray is a random curve -/

theorem aemeasurable_stub {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) :
    AEMeasurable (fun a : PlaneRay => a.prefixTo s) (wpLaw q ρ μ) := by
  refine ⟨N26_1Fin.prefCurve (fun _ => s), N26_1Fin.measurable_prefCurve measurable_const, ?_⟩
  have hP := N38_6Fin.wp_law' μ hq hρ
  filter_upwards [hP.2.1] with e he
  have hg : e.generated := he.1
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  exact (N26_1Fin.prefCurve_eq (fun _ => s) (N22_1Fin.starts_of
    ⟨hU, N24_5.continuous_η_of_generated hg, he.2.1⟩ (hg 0).1)).symm

end IGBlueprint.Piece

end Nc_StubHelpers
end StubHelpers
