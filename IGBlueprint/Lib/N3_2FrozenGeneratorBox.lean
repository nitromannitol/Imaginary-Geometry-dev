import IGBlueprint.Lib.N3_2FrozenRawLogField
import IGBlueprint.Lib.N3_2ZhanActualGenerator

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- The actual local logarithmic field satisfies the differentiated
Zhan generator and the extended correction at the driver. The
coordinate expressions are the same as those used in the raw
field, so uniqueness of the local derivatives identifies its jets. -/
theorem actual_frozen_generator_from_box {W U a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T b c y r ρ C k weight ζ ζ₀ t : ℝ}
    (hk : 0<k) (hk4 : k<4) (hw : 0≤weight) (h : OwnData W K φ T a U)
    (hbc : b<c) (hI : Icc b c⊆Icc 0 T) (ht : t∈Icc b c) (hWy : |W t-y|<3*ρ)
    (hdisj : ∀ s∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W s z+W s) '' K))
    (hWm : ∀ s∈Icc b c,(W s:ℂ)∈ball (y:ℂ) r)
    (hq0 : ∀ s∈Icc b c,∀ z∈ball (y:ℂ) r,dslope (ownExt W U a φ s) (W s) z≠0)
    (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    (hQ : HasDerivWithinAt Q (2/(Q t-W t)) (Icc 0 T) t)
    (hJ : HasDerivWithinAt J (-2*J t/(Q t-W t)^2) (Icc 0 T) t)
    {R η : ℝ} (hR : 0<R) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (ball (V t:ℂ) R) ((fun z=>fwdMap W s z+W s) '' K))
    {v v₀ : ℝ→ℂ} (hv : IsForwardSol U (ζ:ℂ) (a T) v) (hv₀ : IsForwardSol U (ζ₀:ℂ) (a T) v₀)
    (hζ : ζ₀≠ζ) (hζpos : ζ<ζ₀)
    (hWV : W t≠V t) (hWQ : W t≠Q t) (hVQ : V t≠Q t)
    (hJp : 0<J t)
    (hCorner : let d := intermediateCornerAt W U a V φ ζ ζ₀ t
      d.A<d.B ∧ d.B<d.C ∧ d.C<d.O ∧ 0<d.A1 ∧ 0<d.B1 ∧ 0<d.C1 ∧ 0<d.O1)
    (hL₁ : 0<dslope (fun z : ℝ=>(ownExt W U a φ t z).re) (W t) (V t))
    (hdriverClear : Disjoint (ball (W t:ℂ) R) ((fun z=>fwdMap W t z+W t) '' K))
    (hField : let L := actualFrozenLogField k weight W U a V Q J φ ζ ζ₀
      IsLogField L.val L.dx L.dxx L.dxxx L.dt b c y ρ C) :
    let L := actualFrozenLogField k weight W U a V Q J φ ζ ζ₀
    let drift := weight/(W t-V t)+(k-6-weight)/(W t-Q t)
    L.dt t (W t)+drift*L.dx t (W t)+k/2*(L.dxx t (W t)+(L.dx t (W t))^2)=0 ∧
    k*L.dx t (W t)=frozenExtendedCorrection k weight W U a V Q φ ζ ζ₀ t := by
  intro L drift
  let d := intermediateCornerAt W U a V φ ζ ζ₀ t
  obtain ⟨hAB,hBC,hCO,hA1,hB1,hC1,hO1⟩ := hCorner
  have hVF : (ownExt W U a φ t (V t)).re≠U (a t) := by
    rw [←h.frzA_zero (hI ht)]
    exact hAB.ne'
  have hOB : frzImg U a ζ₀ t≠(ownExt W U a φ t (V t)).re :=
    (hBC.trans hCO).ne'
  have hDet : (deriv (ownExt W U a φ t) (V t)).re*frzImgD U a ζ t≠0 :=
    mul_ne_zero hB1.ne' hC1.ne'
  have hcross := corner_cross_pos hAB hBC hCO
  let F (j : ℕ) (x : ℝ) := (deriv^[j] (ownExt W U a φ t) x).re
  let R₁ (x : ℝ) := oneTimeLog k weight V Q J t x
  let E₁ (x : ℝ) := Real.log (intermediateV k weight (intermediateCross (F 0 x) d.B d.C d.O))
  let N₁ (x : ℝ) := intermediateNFLog k (F 0 x) (F 1 x) d.O d.O1 d.logF
  have hLocal : ∀ᶠ x in 𝓝 (W t),DifferentiableAt ℝ R₁ x ∧ DifferentiableAt ℝ E₁ x ∧ DifferentiableAt ℝ N₁ x := by
    have hd := (h.box_props hI hdisj ht).1
    have hd₁ := hd.deriv isOpen_ball
    have hU : ∀ᶠ x : ℝ in 𝓝 (W t),(x:ℂ)∈ball (y:ℂ) r :=
      Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (hWm t ht))
    have hFd (x : ℝ) (hx : (x:ℂ)∈ball (y:ℂ) r) :
        DifferentiableAt ℝ (F 0) x ∧ DifferentiableAt ℝ (F 1) x :=
      ⟨(hd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex.differentiableAt,
       (hd₁.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex.differentiableAt⟩
    have hcF := (hFd _ (hWm t ht)).1.continuousAt
    have hcF₁ := (hFd _ (hWm t ht)).2.continuousAt
    have hAC : F 0 (W t)≠d.C := (hAB.trans hBC).ne
    have hAO : F 0 (W t)≠d.O := (hAB.trans (hBC.trans hCO)).ne
    have hF₁ : F 1 (W t)≠0 := hA1.ne'
    have hOB₀ : d.O-d.B≠0 := sub_ne_zero.2 (hBC.trans hCO).ne'
    let X (x : ℝ) := intermediateCross (F 0 x) d.B d.C d.O
    have hXc : ContinuousAt X (W t) := by
      unfold X intermediateCross
      exact ((hcF.sub_const _).mul continuousAt_const).div
        ((hcF.sub_const _).mul continuousAt_const) (mul_ne_zero (sub_ne_zero.2 hAC) hOB₀)
    have hXR : ∀ᶠ x in 𝓝 (W t),X x∈Ioo (0:ℝ) 1 := hXc.eventually
      (isOpen_Ioo.mem_nhds hcross)
    filter_upwards [hU,hXR,(hcF.sub_const d.C).eventually_ne (sub_ne_zero.2 hAC),
      (hcF.sub_const d.O).eventually_ne (sub_ne_zero.2 hAO),hcF₁.eventually_ne hF₁,
      (continuousAt_id.sub_const (V t)).eventually_ne (sub_ne_zero.2 hWV),
      (continuousAt_id.sub_const (Q t)).eventually_ne (sub_ne_zero.2 hWQ)]
      with x hx hRx hcx hox h1 hxv hxq
    have hF := hFd x hx
    have hXd : DifferentiableAt ℝ X x := by
      unfold X intermediateCross
      exact ((hF.1.sub_const _).mul differentiableAt_const).div
        ((hF.1.sub_const _).mul differentiableAt_const) (mul_ne_zero hcx hOB₀)
    have hVp : ContDiffOn ℝ 1 (intermediateV k weight) (Ioo (0:ℝ) 1) := by
      have hu := (intermediateU_smooth_positive hk hk4 hw).1.mono
        (show Ioo (0:ℝ) 1⊆Ioo (-1:ℝ) 1 from fun u hu=>⟨by linarith [hu.1],hu.2⟩)
      exact ((contDiffOn_id.rpow_const_of_ne (fun _ hu=>hu.1.ne') (p:=weight/k)).mul hu).of_le (by simp)
    have hVd := ((hVp.differentiableOn (by norm_num) _ hRx).differentiableAt (isOpen_Ioo.mem_nhds hRx)).comp x hXd
    refine ⟨?_,(Real.differentiableAt_log (intermediateV_pos hk hk4 hw hRx).ne').comp x hVd,?_⟩
    · exact (intermediateOneLog_space (k:=k) (ρ:=weight) (Z:=V t-Q t) (A:=J t)
        (sub_ne_zero.1 hxv) (sub_ne_zero.1 hxq)).1.differentiableAt
    · unfold N₁ intermediateNFLog
      exact ((((hF.2.log h1).add differentiableAt_const).sub
        ((hF.1.sub_const _).log hox |>.const_mul 2)).const_mul _).sub differentiableAt_const
  obtain ⟨lx,lxx,lt,hx,hxx,htime,hgen,hcorr⟩ := intermediate_actual_log_generator h hI hdisj hWm hq0 ht
    hV hQ hJ hR hη hclear hWV.symm hWQ.symm hVQ hJp.ne' hVF hv hv₀ hζ hOB hBC.ne hDet hk hk4 hw hcross hLocal
  have hx' : HasDerivAt (L.val t) lx (W t) := by
    simpa [L,actualFrozenLogField,intermediateRawLog,intermediateFixedParameter,
      intermediateLogField,oneTimeLog,intermediateCornerAt,frzA,Function.iterate_zero,Function.iterate_one] using hx
  have hxx' : HasDerivAt (deriv (L.val t)) lxx (W t) := by
    simpa [L,actualFrozenLogField,intermediateRawLog,intermediateFixedParameter,
      intermediateLogField,oneTimeLog,intermediateCornerAt,frzA,Function.iterate_zero,Function.iterate_one] using hxx
  have htime' : HasDerivWithinAt (fun s=>L.val s (W t)) lt (Icc b c) t := by
    simpa [L,actualFrozenLogField,intermediateRawLog,intermediateFixedParameter,
      intermediateLogField,oneTimeLog,intermediateCornerAt,frzA,Function.iterate_zero,Function.iterate_one] using htime
  have hdx := (hField.dx t ht (W t) hWy).unique hx'
  have htd := (hField.dt t ht (W t) hWy).unique (uniqueDiffOn_Icc hbc t ht) htime'
  have hnear : deriv (L.val t)=ᶠ[𝓝 (W t)] L.dx t := by
    have hn : ∀ᶠ x : ℝ in 𝓝 (W t),|x-y|<3*ρ :=
      (continuous_id.sub continuous_const).abs.continuousAt.eventually (Iio_mem_nhds hWy)
    exact hn.mono fun x hx=>(hField.dx t ht x hx).deriv
  have hxxL := (hxx'.congr_of_eventuallyEq hnear.symm)
  have hdxx := (hField.dxx t ht (W t) hWy).unique hxxL
  rw [hdx,htd,hdxx]
  refine ⟨hgen,?_⟩
  rw [hcorr]
  exact (frozenExtendedCorrection_eq h (hI ht) hR hdriverClear hWV hL₁.ne'
    (hAB.trans hBC).ne hOB (intermediateU_pos hk hk4 hw ⟨hcross.1.le,hcross.2.le⟩).ne').symm

end IGBlueprint.Lib.N3_2
