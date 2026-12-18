import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_3HadInt
import IGBlueprint.Lib.RadSewC

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N21_3 (diskSol_restrict radialMap_toNNReal solOn_of_diskSol continuousOn_radialMap2)

variable {W : Angle} {T : ℝ≥0}

/-- The analytic factors in the radial Loewner equation. -/
def radialImageFactor (W : Angle) (u : ℝ) (z : ℂ) : ℂ :=
  radialMap W u.toNNReal z*cis (-W u.toNNReal)

theorem radialImageFactor_mem {u : ℝ} (hu : u∈Icc (0:ℝ) (T:ℝ)) {z : ℂ} (hz : z∈radialDomain W T) :
    radialImageFactor W u z∈D := by
  obtain ⟨y,hy⟩ := hz
  have hdom : z∈radialDomain W u.toNNReal := ⟨y,diskSol_restrict hy (Real.toNNReal_le_iff_le_coe.2 hu.2)⟩
  have hh := radialMap_mem hdom
  change radialMap W u.toNNReal z*cis (-W u.toNNReal)∈Metric.ball 0 1
  rw [mem_ball_zero_iff,norm_mul,norm_cis,mul_one]
  exact mem_ball_zero_iff.1 hh

/-- Any continuous disk function of the evolving image factor has a
continuous time integral as a function of its surviving start. -/
theorem radialImageIntegral_continuous (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    {f : ℂ → ℂ} (hf : ContinuousOn f D) :
    ContinuousOn (fun z => ∫ u in (0:ℝ)..T,f (radialImageFactor W u z)) (radialDomain W T) := by
  let U := radialDomain W T
  have hU := RadGen.isOpen_radialDomain hW
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let p (u : ℝ) : ℝ := projIcc 0 (T:ℝ) T.2 u
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpI (u : ℝ) : p u∈Icc 0 (T:ℝ) := (projIcc 0 (T:ℝ) T.2 u).2
  have hcont : Continuous (fun v : U × ℝ => radialImageFactor W (p v.2) v.1.val) := by
    unfold radialImageFactor
    refine ((continuousOn_radialMap2 hU (RadGen.continuousOn_radialMap hW)).comp_continuous
      ((hp.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
      (fun v => ⟨hpI v.2,v.1.2⟩)).mul ?_
    exact (cis_continuousOn hW).comp_continuous (hp.comp continuous_snd) (fun v => hpI v.2)
  have hcomp : Continuous (fun v : U × ℝ => f (radialImageFactor W (p v.2) v.1.val)) :=
    hf.comp_continuous hcont (fun v => radialImageFactor_mem (hpI v.2) v.1.2)
  have hInt : Continuous (fun z : U => ∫ u in Icc 0 (T:ℝ),f (radialImageFactor W (p u) z.val)) :=
    continuous_parametric_integral_of_continuous (f := fun (z : U) (u : ℝ) => f (radialImageFactor W (p u) z.val)) hcomp isCompact_Icc
  rw [continuousOn_iff_continuous_restrict]
  refine hInt.congr ?_
  intro z
  change (∫ u in Icc 0 (T:ℝ),f (radialImageFactor W (p u) z.val))=∫ u in (0:ℝ)..T,f (radialImageFactor W u z.val)
  calc
    _ = ∫ u in Icc 0 (T:ℝ),f (radialImageFactor W u z.val) :=
      setIntegral_congr_fun measurableSet_Icc fun u hu =>
        congrArg (fun r => f (radialImageFactor W r z.val)) (congrArg Subtype.val (projIcc_of_mem T.2 hu))
    _ = _ := integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le T.2).symm

/-- The derivative of the radial vector field in its spatial argument. -/
def radialDerivFactor (x : ℂ) : ℂ := 2/(1-x)^2-1

theorem continuousOn_radialDerivFactor : ContinuousOn radialDerivFactor D := by
  unfold radialDerivFactor
  exact (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) (fun z hz =>
    pow_ne_zero _ (sub_ne_zero.2 fun he => by
      change (1:ℂ)=z at he
      rw [← he] at hz
      simpa [D] using hz))).sub continuousOn_const

/-- The forward derivative is the exponential of its exact integrated
linearization, on every surviving point. -/
theorem radialMap_deriv_exp_integral (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    {z : ℂ} (hz : z∈radialDomain W T) :
    deriv (radialMap W T) z=Complex.exp (∫ u in (0:ℝ)..T,radialDerivFactor (radialImageFactor W u z)) := by
  obtain ⟨y,hy⟩ := hz
  have hs := solOn_of_diskSol hy
  let a (r : ℝ) := revDer W T r (y ((T:ℝ)-r))
  have hm : MapsTo (fun r : ℝ => (T:ℝ)-r) (Icc 0 (T:ℝ)) (Icc 0 (T:ℝ)) :=
    fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hyc : ContinuousOn y (Icc 0 (T:ℝ)) := fun r hr => (hs r hr).2.continuousWithinAt
  have hfac : ContinuousOn (fun r : ℝ => y ((T:ℝ)-r)*cis (-W ((T:ℝ)-r).toNNReal)) (Icc 0 (T:ℝ)) :=
    (hyc.comp (continuousOn_const.sub continuousOn_id) hm).mul
      ((cis_continuousOn hW).comp (continuousOn_const.sub continuousOn_id) hm)
  have ha : ContinuousOn a (Icc 0 (T:ℝ)) := by
    refine (continuousOn_radialDerivFactor.comp hfac ?_).neg
    intro r hr
    have hd : y ((T:ℝ)-r)∈D := (hs _ (hm hr)).1
    change y ((T:ℝ)-r)*cis (-W ((T:ℝ)-r).toNNReal)∈Metric.ball 0 1
    rw [mem_ball_zero_iff,norm_mul,norm_cis,mul_one]
    exact mem_ball_zero_iff.1 hd
  let A := a ∘ fun r : ℝ => (projIcc 0 (T:ℝ) T.2 r:ℝ)
  have hA : Continuous A := ha.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun r => (projIcc 0 (T:ℝ) T.2 r).2)
  have hAe (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : A r=a r := by
    change a (projIcc 0 (T:ℝ) T.2 r:ℝ)=a r
    exact congrArg a (congrArg Subtype.val (projIcc_of_mem (show (0:ℝ)≤(T:ℝ) from T.2) hr))
  let J (r : ℝ) := Complex.exp (∫ u in (0:ℝ)..r,A u)
  have hJ0 : J 0=1 := by simp [J]
  have hJ (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : HasDerivWithinAt J (a r*J r) (Icc 0 (T:ℝ)) r := by
    have hd := ((hA.integral_hasStrictDerivAt 0 r).hasDerivAt).cexp
    change HasDerivWithinAt (fun r => Complex.exp (∫ u in (0:ℝ)..r,A u))
      (a r*Complex.exp (∫ u in (0:ℝ)..r,A u)) (Icc 0 (T:ℝ)) r
    rw [← hAe r hr,mul_comm]
    exact hd.hasDerivWithinAt
  have hder := (radialInv_hasDerivAt hW hs hJ0 hJ).deriv
  have hI : (∫ u in (0:ℝ)..T,A u)= -∫ u in (0:ℝ)..T,radialDerivFactor (radialImageFactor W u z) := by
    have he : (∫ u in (0:ℝ)..T,A u)=∫ u in (0:ℝ)..T,a u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hu
      exact hAe u hu
    rw [he]
    change (∫ u in (0:ℝ)..T,-radialDerivFactor (y ((T:ℝ)-u)*cis (-W ((T:ℝ)-u).toNNReal)))= _
    rw [intervalIntegral.integral_neg]
    let f (u : ℝ) := radialDerivFactor (y u*cis (-W u.toNNReal))
    have hs : (∫ u in (0:ℝ)..T,f ((T:ℝ)-u))=∫ u in (0:ℝ)..T,f u := by
      simpa only [sub_self,sub_zero] using (intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := (T:ℝ)) (T:ℝ))
    change -(∫ u in (0:ℝ)..T,f ((T:ℝ)-u))= _
    rw [hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hu
    change radialDerivFactor (y u*cis (-W u.toNNReal))=radialDerivFactor (radialMap W u.toNNReal z*cis (-W u.toNNReal))
    rw [radialMap_toNNReal hy hu]
  rw [(radialMap_deriv_inverse hW ⟨y,hy⟩).deriv,radialMap_eq hy,hder]
  change (Complex.exp (∫ u in (0:ℝ)..T,A u))⁻¹= _
  rw [hI,Complex.exp_neg,inv_inv]

/-- Two normalized continuous logarithms on the actual surviving domain
are equal, by transfer to the unit disk using its inverse chart. -/
theorem eq_of_exp_eq_on_radialDomain (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    {f g : ℂ → ℂ} (hf : ContinuousOn f (radialDomain W T)) (hg : ContinuousOn g (radialDomain W T))
    (he : ∀ z∈radialDomain W T,Complex.exp (f z)=Complex.exp (g z)) (h0 : f 0=g 0) :
    EqOn f g (radialDomain W T) := by
  have hF := RadGen.bijOn_radialInv hW
  have hc := (radialInv_differentiableOn hW).continuousOn
  have hh := eq_of_exp_eq_on_D (hf.comp hc hF.mapsTo) (hg.comp hc hF.mapsTo)
    (fun _ hz => he _ (hF.mapsTo hz)) (by simp only [Function.comp_apply,radialInv_zero hW,h0])
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hF.surjOn hz
  exact hh x hx

/-- The actual normalized derivative logarithm is the integrated
spatial derivative of the evolving radial field. -/
theorem radialMap_logDeriv_integral (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ))) :
    EqOn (logDeriv (radialDomain W T) (radialMap W T) T)
      (fun z => ∫ u in (0:ℝ)..T,radialDerivFactor (radialImageFactor W u z)) (radialDomain W T) := by
  obtain ⟨hd,h0,he⟩ := radialMap_logDeriv_spec hW
  refine eq_of_exp_eq_on_radialDomain hW hd.continuousOn (radialImageIntegral_continuous hW continuousOn_radialDerivFactor)
    (fun z hz => (he z hz).trans (radialMap_deriv_exp_integral hW hz)) ?_
  rw [h0]
  have hI : (∫ u in (0:ℝ)..T,radialDerivFactor (radialImageFactor W u 0))=∫ _ in (0:ℝ)..T,(1:ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hu
    have huT : u.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hw' := hW.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 huT))
    norm_num [radialImageFactor,RadGen.radialMap_zero hw',radialDerivFactor]
  rw [hI]
  simp

theorem continuousOn_radialQ : ContinuousOn radQ D := by
  unfold radQ
  exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
    (fun z hz => sub_ne_zero.2 fun he => by rw [← he] at hz;simpa [D] using hz)

/-- At the target both analytic radial factors have unit value; this
fixes the time integral on the sheet at the center. -/
theorem radialImageIntegral_zero (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    {f : ℂ → ℂ} (hf : f 0=1) : (∫ u in (0:ℝ)..T,f (radialImageFactor W u 0))=((T:ℝ):ℂ) := by
  have hI : (∫ u in (0:ℝ)..T,f (radialImageFactor W u 0))=∫ _ in (0:ℝ)..T,(1:ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hu
    have huT : u.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hw' := hW.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 huT))
    simp [radialImageFactor,RadGen.radialMap_zero hw',hf]
  rw [hI]
  simp

/-- The forward normalized quotient logarithm is exactly the integrated
radial Loewner factor on the surviving domain. -/
theorem radialMap_logRatio_integral (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ))) :
    EqOn (logRatio (radialDomain W T) (radialMap W T) T)
      (fun z => ∫ u in (0:ℝ)..T,radQ (radialImageFactor W u z)) (radialDomain W T) := by
  obtain ⟨hd,h0,he⟩ := radialMap_logRatio_spec hW
  have hR0 : (∫ u in (0:ℝ)..T,radQ (radialImageFactor W u 0))=((T:ℝ):ℂ) :=
    radialImageIntegral_zero hW (by simp [radQ])
  refine eq_of_exp_eq_on_radialDomain hW hd.continuousOn (radialImageIntegral_continuous hW continuousOn_radialQ) ?_
    (h0.trans hR0.symm)
  intro z hz
  rw [he z hz]
  by_cases hzero : z=0
  · subst z
    rw [if_pos rfl,hR0,RadGen.deriv_radialMap_zero hW,Complex.ofReal_exp]
  · rw [if_neg hzero]
    obtain ⟨y,hy⟩ := hz
    have hs := solOn_integral hW (solOn_of_diskSol hy)
    let I := ∫ u in (0:ℝ)..T,radQ (radialImageFactor W u z)
    have hI : I=∫ u in (0:ℝ)..T,radQ (y u*cis (-W u.toNNReal)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hu
      change radQ (radialImageFactor W u z)=radQ (y u*cis (-W u.toNNReal))
      rw [radialImageFactor,radialMap_toNNReal hy hu]
    rw [hy.1,← hI] at hs
    change radialMap W T z/z=Complex.exp I
    rw [div_eq_iff hzero,radialMap_eq hy]
    calc y T = (y T*Complex.exp (-I))*Complex.exp I := by rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
      _ = _ := by rw [← hs];ring

end IGBlueprint.Lib.N21_1Pair
