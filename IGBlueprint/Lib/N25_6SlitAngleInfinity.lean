import IGBlueprint.Lib.N25_6SimpleSlit
import IGBlueprint.Lib.N25_6ReceivingArg
import IGBlueprint.Lib.N25_6TerminalSecant
import InteractingSLE.Spec.Sec2.MartingaleLaurent

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- The canonical hydrodynamic logarithm tends to zero at every
unbounded approach in the surviving upper half-plane. -/
theorem slit_log_at_infinity {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {X : Type*} {L : Filter X} {z : X→ℂ}
    (hz : ∀ᶠ x in L,z x∈H\fwdHull W T)
    (hInf : Tendsto (fun x=>‖z x‖) L atTop) :
    Tendsto (fun x=>logDerivFwd W T (z x)) L (𝓝 0) := by
  obtain ⟨K,hK⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hW.continuousOn
  let D:=24*K+8*Real.sqrt T
  have hK0 : 0≤K:=by simpa [hW0] using hK 0 ⟨le_rfl,hT⟩
  have hD : 0≤D:=by dsimp [D];positivity
  have hinv : Tendsto (fun x=>‖z x‖⁻¹) L (𝓝 0):=tendsto_inv_atTop_zero.comp hInf
  have hlim : Tendsto (fun x=>24*D*T*‖z x‖⁻¹^3+2*T*‖z x‖⁻¹^2) L (𝓝 0) := by
    simpa using ((hinv.pow 3).const_mul (24*D*T)).add ((hinv.pow 2).const_mul (2*T))
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun x=>norm_nonneg _) ?_ hlim
  filter_upwards [hz,hInf.eventually_ge_atTop (2*D),hInf.eventually_gt_atTop 0] with x hx hlarge hpos
  have h:=MartChar.norm_logDerivFwd_add_le hW hW0 hT (fun r hr=>by simpa [Real.norm_eq_abs] using hK r hr) hx hlarge
  have htri:=norm_sub_le (logDerivFwd W T (z x)+2*(T:ℂ)/(z x)^2) (2*(T:ℂ)/(z x)^2)
  rw [add_sub_cancel_right,norm_div,norm_pow,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT] at htri
  simp only [div_eq_mul_inv,inv_pow] at h htri
  refine htri.trans ((add_le_add h le_rfl).trans (le_of_eq ?_))
  simp only [D,inv_pow] <;> ring

/-- A bounded difference of two upper-half-plane coordinates escaping
to infinity changes their principal inversion arguments by zero in
the limit. This handles the full receiving normalization. -/
theorem slit_inversion_angle_difference {X : Type*} {L : Filter X} {v w : X→ℂ}
    {M : ℝ} (hM : 0≤M) (hH : ∀ᶠ x in L,v x∈H∧w x∈H)
    (hDiff : ∀ᶠ x in L,‖v x-w x‖≤M)
    (hInf : Tendsto (fun x=>‖w x‖) L atTop) :
    Tendsto (fun x=>Complex.arg (-(v x)⁻¹)-Complex.arg (-(w x)⁻¹)) L (𝓝 0) := by
  have hratio : Tendsto (fun x=>v x/w x) L (𝓝 1) := by
    have hzero : Tendsto (fun x=>(v x-w x)/w x) L (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      refine squeeze_zero' (g:=fun x=>M*‖w x‖⁻¹) (Eventually.of_forall fun x=>norm_nonneg _) ?_ ?_
      · filter_upwards [hDiff] with x hx
        rw [norm_div,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (norm_nonneg _))
      · simpa using (tendsto_inv_atTop_zero.comp hInf).const_mul M
    refine (by simpa using hzero.add_const (1:ℂ) : Tendsto (fun x=>(v x-w x)/w x+1) L (𝓝 1)).congr' ?_
    filter_upwards [hH] with x hx
    have hn : w x≠0:=fun h=>by have h2 : 0<(w x).im := hx.2; rw [h] at h2; simp at h2
    field_simp [hn] <;> ring
  have harg := (Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (by simp)))).tendsto.comp hratio
  rw [arg_one] at harg
  have harg' : Tendsto (fun x=>Complex.arg (v x)-Complex.arg (w x)) L (𝓝 0) :=
    harg.congr' (hH.mono fun x hx=>upper_secant_arg_div hx.1 hx.2)
  have h := harg'.neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [hH] with x hx
  have hinv_mem (z:ℂ) (hz:z∈H) : (-(z⁻¹))∈H:=by
    change 0<(-z⁻¹).im
    rw [neg_im,inv_im,neg_div,neg_neg]
    exact div_pos hz (normSq_pos.2 (fun h=>by have h2 : 0<z.im := hz; rw [h] at h2; simp at h2))
  have harg_inv (z:ℂ) (hz:z∈H) : Complex.arg (-z⁻¹)=Real.pi-Complex.arg z := by
    have hz0 : z≠0:=fun h=>by have h2 : 0<z.im := hz; rw [h] at h2; simp at h2
    have hi : (z⁻¹).im<0 := by
      rw [inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.2 hz) (normSq_pos.2 hz0)
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,Complex.arg_inv,
      if_neg (Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt hz))).ne]
    ring
  rw [harg_inv _ hx.1,harg_inv _ hx.2]
  ring

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- A bounded hydrodynamic displacement with its canonical zero-at-
infinity lift preserves the full receiving angle, measured in the
inverted coordinate (and hence also the signed horizontal value). -/
theorem slit_receiving_angle_eq {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T : ℝ} (hT : 0≤T) {α β : ℂ→ℝ} {R R' A A' c : ℝ}
    (hR : 0<R) (hR' : 0<R')
    (hA : Tendsto (fun z=>α (-z⁻¹)-2*Complex.arg z) (𝓝[H∩ball 0 R] (0:ℂ)) (𝓝 A))
    (hA' : Tendsto (fun z=>β (-z⁻¹)-2*Complex.arg z) (𝓝[H∩ball 0 R'] (0:ℂ)) (𝓝 A'))
    (heq : EqOn α (fun z=>β (fwdMap W T z+(c:ℂ))+(logDerivFwd W T z).im) (H\fwdHull W T)) : A=A' := by
  let w (u:ℝ):=(u:ℂ)+Complex.I
  let v (u:ℝ):=fwdMap W T (w u)+(c:ℂ)
  have hwH (u:ℝ) : w u∈H:=by show 0<(w u).im; simp [w]
  have hwInf : Tendsto (fun u=>‖w u‖) atTop atTop:=
    tendsto_atTop_mono (fun u=>by simpa [w] using Complex.re_le_norm (w u)) tendsto_id
  obtain ⟨B,hB⟩ := (isHPHull_fwdHull hW hT).2.1.subset_closedBall (0:ℂ)
  have hD : ∀ᶠ u in atTop,w u∈H\fwdHull W T := by
    filter_upwards [hwInf.eventually_gt_atTop B] with u hu
    exact ⟨hwH u,fun hm=>not_le_of_gt hu (by simpa [mem_closedBall_zero_iff] using hB hm)⟩
  obtain ⟨K,hK⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hW.continuousOn
  have hK0 : 0≤K:=by simpa [hW0] using hK 0 ⟨le_rfl,hT⟩
  let M:=24*K+8*Real.sqrt T+|c|
  have hM : 0≤M:=by dsimp [M];positivity
  have hDiff : ∀ᶠ u in atTop,‖v u-w u‖≤M := by
    filter_upwards [hD] with u hu
    have h:=norm_fwdMap_sub_self_le hW hW0 hT (fun r hr=>by simpa [Real.norm_eq_abs] using hK r hr) hu ⟨hT,le_rfl⟩
    dsimp [v,M]
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by simpa [Complex.norm_real,Real.norm_eq_abs] using add_le_add_right h |c|)
  have hvH : ∀ᶠ u in atTop,v u∈H:=hD.mono fun u hu=>by
    change 0<(fwdMap W T (w u)+(c:ℂ)).im
    simpa using Ito.im_fwdMap_pos hW hT hu ⟨hT,le_rfl⟩
  have hvInf : Tendsto (fun u=>‖v u‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) hwInf)
    filter_upwards [hDiff] with u hu
    have h:=norm_sub_norm_le (w u) (v u)
    rw [norm_sub_rev] at h
    linarith
  have hinv {f : ℝ→ℂ} {r : ℝ} (hr:0<r) (hH : ∀ᶠ u in atTop,f u∈H)
      (hInf : Tendsto (fun u=>‖f u‖) atTop atTop) :
      Tendsto (fun u=> -(f u)⁻¹) atTop (𝓝[H∩ball 0 r] (0:ℂ)) := by
    have h0 : Tendsto (fun u=> -(f u)⁻¹) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      simpa only [norm_neg,norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hInf
    refine tendsto_nhdsWithin_iff.2 ⟨h0,?_⟩
    filter_upwards [hH,h0.eventually (ball_mem_nhds _ hr)] with u hu huB
    refine ⟨?_,huB⟩
    change 0<(-(f u)⁻¹).im
    rw [neg_im,inv_im,neg_div,neg_neg]
    exact div_pos hu (normSq_pos.2 (fun h=>by rw [h] at hu; exact absurd (show (0:ℝ)<(0:ℂ).im from hu) (by simp)))
  have h₁:=hA.comp (hinv hR (Eventually.of_forall hwH) hwInf)
  have h₂:=hA'.comp (hinv hR' hvH hvInf)
  try simp only [Function.comp_def,inv_neg,inv_inv,neg_neg] at h₁ h₂
  have hb := (continuous_im.tendsto (0:ℂ)).comp (slit_log_at_infinity hW hW0 hT hD hwInf)
  simp only [zero_im] at hb
  have hδ:=slit_inversion_angle_difference hM (hvH.and (Eventually.of_forall hwH)) hDiff hwInf
  have hzero := hb.add (hδ.const_mul 2)
  simp only [mul_zero,add_zero] at hzero
  have hlim : Tendsto (fun u=>(α (w u)-2*Complex.arg (-(w u)⁻¹))-
      (β (v u)-2*Complex.arg (-(v u)⁻¹))) atTop (𝓝 0) := by
    refine hzero.congr' ?_
    filter_upwards [hD] with u hu
    rw [heq hu]
    dsimp [v]
    ring
  exact sub_eq_zero.1 (tendsto_nhds_unique (h₁.sub h₂) hlim)

end IGBlueprint.Lib.N25_6
