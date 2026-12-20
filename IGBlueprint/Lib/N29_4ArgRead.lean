import IGBlueprint.Lib.N29_4HydroRead
import IGBlueprint.Lib.N29_4
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The exterior half-annulus reaching infinity is connected. -/
theorem far_half_preconnected {R : ℝ} (hR : 0 < R) :
    IsPreconnected {z : ℂ | z ∈ H ∧ R < ‖z‖} := by
  let D : Set ℂ := {z | Real.log R < z.re} ∩ {z | 0 < z.im} ∩ {z | z.im < π}
  have hD : Convex ℝ D := ((convex_halfSpace_gt reLm.isLinear _).inter
    (convex_halfSpace_gt imLm.isLinear _)).inter (convex_halfSpace_lt imLm.isLinear _)
  have he : exp '' D = {z : ℂ | z ∈ H ∧ R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change (Real.log R < w.re ∧ 0 < w.im) ∧ w.im < π at hw
      refine ⟨?_,?_⟩
      · show 0 < (exp w).im
        rw [exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1.2 hw.2)
      · rw [norm_exp,←Real.exp_log hR]
        exact Real.exp_lt_exp.mpr hw.1.1
    · rintro ⟨hz,hzR⟩
      have hne : z ≠ 0 := by intro he; subst z; exact (lt_irrefl 0) (show 0 < (0 : ℂ).im from hz)
      refine ⟨log z,?_,exp_log hne⟩
      change (Real.log R < (log z).re ∧ 0 < (log z).im) ∧ (log z).im < π
      rw [log_re,log_im]
      refine ⟨⟨Real.log_lt_log hR hzR,?_⟩,arg_lt_pi_iff.2 (Or.inr (ne_of_gt hz))⟩
      exact lt_of_le_of_ne (arg_nonneg_iff.2 hz.le) (fun he =>
        (ne_of_gt hz) ((arg_eq_zero_iff.1 he.symm).2))
  rw [←he]
  exact hD.isPreconnected.image _ continuous_exp.continuousOn

/-- A holomorphic logarithm gives the argument of its exponential. -/
private theorem arg_exp_read (z : ℂ) : ArgOf z.im (exp z) := by
  refine ⟨exp_ne_zero _,?_⟩
  rw [norm_exp,cis,exp_mul_I,ofReal_exp]
  exact exp_eq_exp_re_mul_sin_add_cos z

/-- Two continuous logarithms agreeing at one point of a connected set agree throughout. -/
private theorem logs_eq {U : Set ℂ} (hU : IsPreconnected U) {L K : ℂ → ℂ}
    (hL : ContinuousOn L U) (hK : ContinuousOn K U)
    (he : ∀ z ∈ U, exp (L z) = exp (K z)) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h0 : L z₀ = K z₀) : EqOn L K U := by
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have h : (fun z : U => L z) = fun z : U => K z :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hL.domRestrict hK.domRestrict
      (funext fun z => Subtype.ext (he z z.2)) ⟨z₀,hz₀⟩ h0
  exact fun z hz => congrFun h ⟨z,hz⟩

/-- The actual forward mapping-out derivative has a logarithm calibrated to zero
at infinity on the entire exterior, even across boundary contacts. -/
theorem exists_calibrated_log {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (a.exterior t) ∧
      (∀ z ∈ a.exterior t, exp (L z) = deriv (a.g t) z) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R < ‖z‖ → L z = log (deriv (a.g t) z)) := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  have hne (z : ℂ) (hz : z ∈ a.exterior t) : deriv (a.g t) z ≠ 0 := by
    rw [exterior_eq_fill ha] at hz
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn hK.isOpen hg.1.1 hg.1.2.injOn hz
  have hoc := exterior_open ha t
  have hdiff : DifferentiableOn ℂ (deriv (a.g t)) (a.exterior t) := by
    rw [exterior_eq_fill ha]
    exact hg.1.1.deriv hK.isOpen
  have hconn : IsPreconnected (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact hK.isConnected.isPreconnected
  have hcomp : ∀ z ∉ a.exterior t, ¬ Bornology.IsBounded (connectedComponentIn (a.exterior t)ᶜ z) := by
    rw [exterior_eq_fill ha]
    exact fun z => not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hK.isOpen hK.2.2.2
  obtain ⟨L,hL,hLe⟩ := QuantumZipper.CA.Homology.exists_holo_log hoc hconn hcomp _ hdiff hne
  obtain ⟨B,hB,hest⟩ := actual_deriv_decay ha t (ε := 1/2) (by norm_num)
  let R := max B 1
  let U := {z : ℂ | z ∈ H ∧ R < ‖z‖}
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU : IsPreconnected U := far_half_preconnected hR
  have hsub : U ⊆ a.exterior t := fun z hz => (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).1
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < (deriv (a.g t) z).re := by
    have h1 := (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).2
    have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz.2.le
    have h2 : (1/2 : ℝ)/‖z‖ ≤ 1/2 := div_le_self (by norm_num) hz1
    have hh := abs_re_le_norm (deriv (a.g t) z-1)
    rw [sub_re,one_re,abs_le] at hh
    linarith [hh.1]
  have hlog : ContinuousOn (fun z => log (deriv (a.g t) z)) U :=
    fun z hz => (continuousAt_clog (Or.inl (hpos z hz))).comp_continuousWithinAt
      (hdiff.continuousOn.mono hsub z hz)
  let z₀ := ((R+1 : ℝ) : ℂ)*I
  have hz₀ : z₀ ∈ U := by
    change 0 < z₀.im ∧ R < ‖z₀‖
    constructor
    · dsimp [z₀]
      rw [mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero]
      linarith
    · dsimp [z₀]
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < R+1 by linarith)]
      linarith
  let c := L z₀-log (deriv (a.g t) z₀)
  have hc : exp c = 1 := by
    dsimp only [c]
    rw [exp_sub,hLe z₀ (hsub hz₀),exp_log (hne z₀ (hsub hz₀)),div_self (hne z₀ (hsub hz₀))]
  let L' := fun z => L z-c
  have hL'e (z : ℂ) (hz : z ∈ a.exterior t) : exp (L' z) = deriv (a.g t) z := by
    simp [L',exp_sub,hc,hLe z hz]
  have hL'd : DifferentiableOn ℂ L' (a.exterior t) := hL.sub (differentiableOn_const c)
  have hEq := logs_eq hU (hL'd.continuousOn.mono hsub) hlog
    (fun z hz => (hL'e z (hsub hz)).trans (exp_log (hne z (hsub hz))).symm) hz₀
    (by dsimp [L',c]; ring)
  exact ⟨L',hL'd,hL'e,R,hR,fun z hz hn => hEq ⟨hz,hn⟩⟩

/-- The derivative of the normalized actual forward map tends to one. -/
theorem actual_deriv_tendsto {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Tendsto (deriv (a.g t)) (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR,hest⟩ := actual_deriv_decay ha t (ε := ε/2) (by positivity)
  have hnorm : Tendsto norm (cocompact ℂ ⊓ 𝓟 (a.exterior t)) atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  filter_upwards [hnorm.eventually_ge_atTop (max R 1),mem_inf_of_right (mem_principal_self (a.exterior t))] with z hz hze
  have hzH : z ∈ H := diff_subset hze
  have hb := (hest z hzH ((le_max_left _ _).trans hz)).2
  rw [dist_eq_norm]
  exact hb.trans_lt ((div_le_self (by positivity) ((le_max_right _ _).trans hz)).trans_lt (by linarith))

/-- The chosen derivative argument has the required calibrated lift property. -/
theorem actual_arg_spec {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Lift (a.exterior t) (a.g t) (a.argDeriv t) ∧
    Tendsto (a.argDeriv t) (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := by
  obtain ⟨L,hL,hLe,R,hR,hfar⟩ := exists_calibrated_log ha t
  unfold HalfPath.argDeriv
  refine Classical.epsilon_spec (p := fun h => Lift (a.exterior t) (a.g t) h ∧
    Tendsto h (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0)) ?_
  refine ⟨fun z => (L z).im,⟨continuous_im.comp_continuousOn hL.continuousOn,fun z hz => ?_⟩,?_⟩
  · rw [←hLe z hz]
    exact arg_exp_read _
  · have hnorm : Tendsto norm (cocompact ℂ ⊓ 𝓟 (a.exterior t)) atTop :=
      tendsto_norm_cocompact_atTop.mono_left inf_le_left
    have hlog : Tendsto (fun z => (deriv (a.g t) z).arg)
        (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := by
      have h := (continuousAt_arg (x := (1 : ℂ)) (by simp [slitPlane])).tendsto.comp (actual_deriv_tendsto ha t)
      simpa [Function.comp_def] using h
    refine hlog.congr' ?_
    filter_upwards [hnorm.eventually_gt_atTop R,mem_inf_of_right (mem_principal_self (a.exterior t))] with z hz he
    rw [hfar z (diff_subset he) hz,log_im]

/-- Real argument lifts with the same complex value differ by a whole turn. -/
private theorem arg_eq_of_close {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z)
    (h : |x-y| < 2*π) : x = y := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have he : exp ((x : ℂ)*I) = exp ((y : ℂ)*I) :=
    mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  obtain ⟨n,hn'⟩ := exp_eq_exp_iff_exists_int.1 he
  have hd : x-y = (n : ℝ)*(2*π) := by
    have hh := congrArg im hn'
    simp [mul_im,add_im] at hh
    linarith
  by_contra hne
  have nn : n ≠ 0 := by intro hn; rw [hn,Int.cast_zero,zero_mul,sub_eq_zero] at hd; exact hne hd
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [←Int.cast_abs]; exact_mod_cast Int.one_le_abs nn
  rw [hd,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  nlinarith [Real.pi_pos]

/-- The normalized derivative lift agrees with the principal argument far out. -/
theorem actual_arg_far {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R < ‖z‖ →
      a.argDeriv t z = (deriv (a.g t) z).arg := by
  obtain ⟨B,hB,hest⟩ := actual_deriv_decay ha t (ε := 1/2) (by norm_num)
  let R := max B 1
  let U := {z : ℂ | z ∈ H ∧ R < ‖z‖}
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU : IsPreconnected U := far_half_preconnected hR
  have hsub : U ⊆ a.exterior t := fun z hz => (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).1
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < (deriv (a.g t) z).re := by
    have h1 := (hest z hz.1 ((le_max_left _ _).trans hz.2.le)).2
    have h2 : (1/2 : ℝ)/‖z‖ ≤ 1/2 := div_le_self (by norm_num) ((le_max_right _ _).trans hz.2.le)
    have hh := abs_re_le_norm (deriv (a.g t) z-1)
    rw [sub_re,one_re,abs_le] at hh
    linarith [hh.1]
  have hdiff : DifferentiableOn ℂ (deriv (a.g t)) (a.exterior t) := by
    rw [exterior_eq_fill ha]
    exact (actual_mapOut ha t).1.1.deriv (prefix_hull ha t).isOpen
  have harg : ContinuousOn (fun z => (deriv (a.g t) z).arg) U :=
    continuousOn_arg.comp (hdiff.continuousOn.mono hsub) (fun z hz => Or.inl (hpos z hz))
  have hspec := actual_arg_spec ha t
  have hnorm : Tendsto norm (cocompact ℂ ⊓ 𝓟 (a.exterior t)) atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun z => (deriv (a.g t) z).arg)
      (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := by
    have h := (continuousAt_arg (x := (1 : ℂ)) (by simp [slitPlane])).tendsto.comp (actual_deriv_tendsto ha t)
    simpa [Function.comp_def] using h
  have hK := prefix_hull ha t
  haveI : (cocompact ℂ ⊓ 𝓟 (a.exterior t)).NeBot := by
    rw [exterior_eq_fill ha,←Metric.cobounded_eq_cocompact]
    exact hK.neBot
  have hev := (hspec.2.sub hlim).eventually (Ioo_mem_nhds (show -(2*π) < (0-0 : ℝ) by linarith [Real.pi_pos])
    (show (0-0 : ℝ) < 2*π by linarith [Real.pi_pos]))
  have hevent : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (a.exterior t), z ∈ a.exterior t :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨z₀,hz₀,hext,hclose⟩ := ((hnorm.eventually_gt_atTop R).and (hevent.and hev)).exists
  have hz₀U : z₀ ∈ U := ⟨diff_subset hext,hz₀⟩
  have hprincipal (z : ℂ) (hz : z ∈ U) : ArgOf (deriv (a.g t) z).arg (deriv (a.g t) z) :=
    ⟨by intro h; have hh := hpos z hz; rw [h,zero_re] at hh; exact (lt_irrefl 0) hh,
      (norm_mul_exp_arg_mul_I _).symm⟩
  have h0 := arg_eq_of_close (hspec.1.2 z₀ hext) (hprincipal z₀ hz₀U) (abs_lt.2 hclose)
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hphase (z : ℂ) (hz : z ∈ U) : Circle.exp (a.argDeriv t z) = Circle.exp (deriv (a.g t) z).arg := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := hspec.1.2 z (hsub hz)
    have h2 := hprincipal z hz
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h1.1 : (‖deriv (a.g t) z‖ : ℂ) ≠ 0)
      (h1.2.symm.trans h2.2)
  have h : (fun z : U => a.argDeriv t z) = fun z : U => (deriv (a.g t) z).arg :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (hspec.1.1.mono hsub).domRestrict harg.domRestrict
      (funext fun z => hphase z z.2) ⟨z₀,hz₀U⟩ h0
  exact ⟨R,hR,fun z hz hzr => congrFun h ⟨z,hz,hzr⟩⟩

/-- The selected argument is the imaginary part of the globally calibrated
holomorphic logarithm, so it is harmonic throughout the surviving component. -/
theorem actual_arg_harmonic {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    InnerProductSpace.HarmonicOnNhd (a.argDeriv t) (a.exterior t) := by
  obtain ⟨L,hL,hLe,R,hR,hfar⟩ := exists_calibrated_log ha t
  obtain ⟨B,hB,hBfar⟩ := actual_arg_far ha t
  obtain ⟨C,hC,hest⟩ := actual_hydro_expansion ha t
  let r := max R (max B (4*C))+1
  let z₀ := (r : ℂ)*I
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left R (max B (4*C))]
  have hzH : z₀ ∈ H := by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr
  have hzN : ‖z₀‖ = r := by simp [z₀,norm_mul,abs_of_pos hr]
  have hz₀ : z₀ ∈ a.exterior t := (hest _ hzH (by rw [hzN]; dsimp [r]; linarith [le_max_right R (max B (4*C)),le_max_right B (4*C)])).1
  have he₀ : a.argDeriv t z₀ = (L z₀).im := by
    rw [hBfar z₀ hzH (by rw [hzN]; dsimp [r]; linarith [le_max_left B (4*C),le_max_right R (max B (4*C))]),
      hfar z₀ hzH (by rw [hzN]; dsimp [r]; linarith [le_max_left R (max B (4*C))]),log_im]
  have hs := (actual_arg_spec ha t).1
  have hconn : IsPreconnected (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (prefix_hull ha t).isConnected.isPreconnected
  letI : PreconnectedSpace (a.exterior t) := isPreconnected_iff_preconnectedSpace.mp hconn
  have hphase (z : ℂ) (hz : z ∈ a.exterior t) : Circle.exp (a.argDeriv t z) = Circle.exp (L z).im := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := hs.2 z hz
    have h2 := arg_exp_read (L z)
    rw [hLe z hz] at h2
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h1.1 : (‖deriv (a.g t) z‖ : ℂ) ≠ 0)
      (h1.2.symm.trans h2.2)
  have he : (fun z : a.exterior t => a.argDeriv t z) = fun z : a.exterior t => (L z).im :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hs.1.domRestrict (continuous_im.comp_continuousOn hL.continuousOn).domRestrict
      (funext fun z => hphase z z.2) ⟨z₀,hz₀⟩ he₀
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hL.analyticAt ((exterior_open ha t).mem_nhds hz)).harmonicAt_im
  filter_upwards [(exterior_open ha t).mem_nhds hz] with w hw
  exact congrFun he ⟨w,hw⟩

end IGBlueprint.Lib.N29_4
