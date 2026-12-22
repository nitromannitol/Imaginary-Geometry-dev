import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import IGBlueprint.Lib.N25_6ProtectedInverse
import InteractingSLE.Foundations.Complex.DerivLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper
open InteractingSLE.YuanCharacterisation

/-- A bounded initial segment of a simple fresh tail has its actual
capacity clock and centered half-plane Loewner driver. The constant
simple approximation suffices; its hull is exactly the initial arc. -/
theorem exists_simple_slit_driver {γ : ℝ→ℂ} {S : ℝ} (hS : 0<S)
    (hc : ContinuousOn γ (Icc 0 S)) (hi : InjOn γ (Icc 0 S))
    (h0 : γ 0=0) (hH : MapsTo γ (Ioc 0 S) H) :
    ∃ W : ℝ→ℝ,Continuous W∧W 0=0∧∃ σ : ℝ→ℝ,
      σ 0=0∧StrictMonoOn σ (Icc 0 S)∧ContinuousOn σ (Icc 0 S)∧
      ∀ t∈Icc 0 S,fwdHull W (σ t)=γ '' Ioc 0 t := by
  have hmono : StrictMonoOn (fun t=>fillH (γ '' Icc 0 t)) (Icc 0 S) := by
    intro u hu v hv huv
    dsimp only
    rw [fillH_image_eq_of_le hc hi h0 hH hu.1 hu.2,fillH_image_eq_of_le hc hi h0 hH hv.1 hv.2]
    apply lt_of_le_of_ne (image_mono (Ioc_subset_Ioc_right huv.le))
    intro he
    have hv' : γ v∈γ '' Ioc 0 v:=⟨v,⟨hu.1.trans_lt huv,le_rfl⟩,rfl⟩
    rw [←he] at hv'
    obtain ⟨w,hw,he⟩:=hv'
    have hwv:=hi ⟨hw.1.le,hw.2.trans hu.2⟩ hv he
    exact (not_le_of_gt huv) (hwv ▸ hw.2)
  obtain ⟨W,hW,hW0,σ,hσ0,hσm,hσc,hσ⟩:=exists_loewner_of_simpleApprox hS hc h0 hmono
    (γ:=fun _ : ℕ=>γ) (fun _=>⟨hc,hi,h0,hH⟩) (Metric.tendstoUniformlyOn_iff.2 fun ε hε=>Eventually.of_forall fun _ _ _=>by simpa using hε)
  exact ⟨W,hW,hW0,σ,hσ0,hσm,hσc,fun t ht=>(hσ t ht).trans
    (fillH_image_eq_of_le hc hi h0 hH ht.1 ht.2)⟩

/-- The inverse of the hydrodynamic map of a simple compact slit
extends continuously to the closed half-plane, with real bases
mapping to the actual frontier and one uniform displacement bound. -/
theorem simple_slit_inverse {γ : ℝ→ℂ} {S t : ℝ}
    (hc : ContinuousOn γ (Icc 0 S)) (hi : InjOn γ (Icc 0 S))
    (h0 : γ 0=0) (hH : MapsTo γ (Ioc 0 S) H) (ht : 0<t) (htS : t<S) :
    let A:=γ '' Ioc 0 t
    let k:=ConformalImage.mapOut A
    ∃ G : ℂ→ℂ,∃ U : ℝ,
      (∀ w∈H,G w∈H\A∧k (G w)=w) ∧
      (∀ w∈H\A,G (k w)=w)∧DifferentiableOn ℂ G H∧InjOn G H∧
      ContinuousOn G Hbar∧MapsTo G (Hbar\H) (frontier (H\A))∧
      (∃ M : ℝ,∀ w∈Hbar,‖G w-w‖≤M) ∧
      Tendsto (fun u=>k (γ u)) (𝓝[>] t) (𝓝 (U:ℂ)) ∧ G U=γ t := by
  intro A k
  have hfill:=fillH_image_eq_of_le hc hi h0 hH ht.le htS.le
  have hγH : MapsTo γ (Icc 0 t) Hbar := by
    intro u hu
    rcases hu.1.eq_or_lt with h|h
    · rw [←h,h0];simp [Hbar]
    · exact le_of_lt (show 0<(γ u).im from hH ⟨h,hu.2.trans htS.le⟩)
  obtain ⟨G,hG₁,hG₂,hGd,hGc,hGi,hGR,_,hGbd,M,hM⟩:=exists_extension_symm ht.le
    (hc.mono (Icc_subset_Icc_right htS.le)) hγH (by rw [h0,zero_im])
  obtain ⟨U,hU,hGU⟩:=exists_tendsto_mapOut_tip hc hi h0 hH ht htS hG₁ hG₂ hGd hGc hGi hGR
  rw [hfill] at hG₁ hG₂ hGbd hU
  exact ⟨G,U,hG₁,hG₂,hGd,hGi,hGc,hGbd,⟨M,hM⟩,hU,hGU⟩

/-- Canonical hydrodynamic derivative lift, normalized by the actual
Loewner logarithm. -/
theorem slit_hydrodynamic_lift {W : ℝ→ℝ} (hW : Continuous W) {t : ℝ} (ht : 0≤t) :
    Lift (H\fwdHull W t) (fwdMap W t) (fun z=>(logDerivFwd W t z).im) := by
  have h:=isDerivLog_fwdMap hW ht
  refine ⟨continuous_im.comp_continuousOn h.1.continuousOn,?_⟩
  intro z hz
  rw [←h.2 z hz]
  refine ⟨exp_ne_zero _,?_⟩
  rw [norm_exp,cis,exp_mul_I,ofReal_exp]
  exact exp_eq_exp_re_mul_sin_add_cos _

end IGBlueprint.Lib.N25_6
