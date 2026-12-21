import IGBlueprint.Lib.N21_1DiskObservablePath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

open IGBlueprint.Lib.N21_3 (continuousOn_radialMap2)

/-- The finite-variation coordinates at a surviving point are exactly
integrals of the displayed density up to the finite cut. -/
theorem diskCoordAt_eq_integral {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤r.life) {z : ℂ} (hz : z∈r.dom t) :
    IntervalIntegrable (diskCoordDensity a q b r z) volume 0 t ∧
      diskCoordAt a q r B z t=diskCoordAt a q r B z 0+∫ u in (0:ℝ)..t,diskCoordDensity a q b r z u := by
  let S := Icc (0:ℝ) (t:ℝ)
  let cot (i : a.Idx) (u : ℝ) := Real.cot (r.gap a i u.toNNReal/2)
  have hcot (i : a.Idx) : IntervalIntegrable (cot i) volume 0 t := radial_cot_intervalIntegrable hs ht i
  have hSum : IntervalIntegrable (fun u : ℝ => ∑ i : a.Idx,a.ρ i*cot i u) volume 0 t := by
    have he : (fun u : ℝ => ∑ i : a.Idx,a.ρ i*cot i u) = ∑ i : a.Idx,fun u : ℝ => a.ρ i*cot i u := by funext u; simp
    rw [he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => (hcot i).const_mul (a.ρ i))
  have hC : IntervalIntegrable (fun u : ℝ => Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*cot i u)/2) volume 0 t :=
    intervalIntegrable_const.sub (hSum.div_const 2)
  have hV : IntervalIntegrable (fun u : ℝ => fun i : a.Idx => cot i u) volume 0 t :=
    intervalIntegrable_iff.2 (integrable_pi_iff.2 fun i => intervalIntegrable_iff.1 (hcot i))
  have hW := contW hs.1.1 t
  have hg : ContinuousOn (fun u : ℝ => r.g u.toNNReal z) S :=
    (continuousOn_radialMap2 (RadGen.isOpen_radialDomain hW) (RadGen.continuousOn_radialMap hW)).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hz⟩)
  have hx : ContinuousOn (fun u : ℝ => radialImageFactor r.W u z) S := hg.mul (cis_continuousOn hW)
  have hR := continuousOn_radialQ.comp hx (fun u hu => radialImageFactor_mem hu hz)
  have hL := continuousOn_radialDerivFactor.comp hx (fun u hu => radialImageFactor_mem hu hz)
  have hZi : IntervalIntegrable (fun u : ℝ => r.g u.toNNReal z*radQ (radialImageFactor r.W u z)) volume 0 t :=
    (hg.mul hR).intervalIntegrable_of_Icc t.2
  have hRi : IntervalIntegrable (fun u : ℝ => radQ (radialImageFactor r.W u z)) volume 0 t := hR.intervalIntegrable_of_Icc t.2
  have hLi : IntervalIntegrable (fun u : ℝ => radialDerivFactor (radialImageFactor r.W u z)) volume 0 t := hL.intervalIntegrable_of_Icc t.2
  have hProd {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → E} {g : ℝ → F}
      (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
      IntervalIntegrable (fun u => (f u,g u)) volume 0 t := ⟨hf.1.prodMk hg.1,hf.2.prodMk hg.2⟩
  have hi : IntervalIntegrable (diskCoordDensity a q b r z) volume 0 t := hProd hC (hProd hV (hProd hZi (hProd hRi hLi)))
  refine ⟨hi,?_⟩
  have hPair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → E} {g : ℝ → F}
      (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
      (∫ u in (0:ℝ)..t,(f u,g u))=(∫ u in (0:ℝ)..t,f u,∫ u in (0:ℝ)..t,g u) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ E F).intervalIntegral_comp_comm (hProd hf hg)).symm
    · exact ((ContinuousLinearMap.snd ℝ E F).intervalIntegral_comp_comm (hProd hf hg)).symm
  have hPi : (∫ u in (0:ℝ)..t,fun i : a.Idx => cot i u)=fun i => ∫ u in (0:ℝ)..t,cot i u := by
    funext i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a.Idx => ℝ) i).intervalIntegral_comp_comm hV).symm
  have hz0 : z∈r.dom 0 := radial_dom_subset_before zero_le hz
  have hg0 := radial_image_eq_integral hs.1.1 hz0
  simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at hg0
  have hl0 := radialMap_logRatio_integral (contW hs.1.1 0) hz0
  have hd0 := radialMap_logDeriv_integral (contW hs.1.1 0) hz0
  have hl := radialMap_logRatio_integral hW hz
  have hd := radialMap_logDeriv_integral hW hz
  have hW0 := (hs.2 0 zero_le).2.2.2
  have hWt := (hs.2 t ht).2.2.2
  have hV0 := (hs.2 0 zero_le).2.2.1
  have hVt := (hs.2 t ht).2.2.1
  unfold diskCoordAt diskCoordDensity
  change _ = _ + ∫ u in (0:ℝ)..t,(_,_,_,_,_)
  rw [hPair hC (hProd hV (hProd hZi (hProd hRi hLi))),hPair hV (hProd hZi (hProd hRi hLi)),
    hPair hZi (hProd hRi hLi),hPair hRi hLi,hPi]
  apply Prod.ext
  · simp only [Prod.fst_add]
    rw [hWt,hW0]
    simp only [cotInt,intervalIntegral.integral_same,mul_zero,Finset.sum_const_zero,NNReal.coe_zero,sub_zero]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hSum.div_const 2),
      intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ => (hcot i).const_mul (a.ρ i)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const,sub_zero]
    have hs0 : Real.sqrt q≠0 := Real.sqrt_ne_zero'.2 hq
    have he : q*(b/Real.sqrt q)=Real.sqrt q*b := by
      calc
        _ = (Real.sqrt q)^2*(b/Real.sqrt q) := by rw [Real.sq_sqrt hq.le]
        _ = _ := by field_simp
    rw [he]
    ring
  · apply Prod.ext
    · funext i
      simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply]
      rw [(hVt i).2,(hV0 i).2]
      simp [cotInt,cot]
    · apply Prod.ext
      · simp only [Prod.snd_add,Prod.fst_add]
        rw [hg0,radial_image_eq_integral hs.1.1 hz]
      · apply Prod.ext
        · simp only [Prod.snd_add,Prod.fst_add]
          change logRatio (r.dom t) (r.g t) t z = logRatio (r.dom 0) (r.g 0) 0 z+_
          rw [show logRatio (r.dom t) (r.g t) t z=_ from hl,show logRatio (r.dom 0) (r.g 0) 0 z=_ from hl0]
          simp
        · simp only [Prod.snd_add]
          change logDeriv (r.dom t) (r.g t) t z = logDeriv (r.dom 0) (r.g 0) 0 z+_
          rw [show logDeriv (r.dom t) (r.g t) t z=_ from hd,show logDeriv (r.dom 0) (r.g 0) 0 z=_ from hd0]
          simp

end IGBlueprint.Lib.N21_1Pair
