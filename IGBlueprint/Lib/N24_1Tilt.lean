import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_1DirichletProj
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N62_4ChartLawGauss
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N21_1DiskKernelsAll
import InteractingSLE.GFF.LocalSets.CMLimit
import InteractingSLE.GFF.LocalSets.AbsContBoundary

/-! # Node 24.1: Cameron–Martin tilt of `DiskSurvival` to the chordal half-plane field

Given `DiskSurvival q b C o.a J` and a valid opening `o`:
1. Pull the centered disk field back to `hWin` via `ho := opening_full_disk o hz_pos`:
   `H_ℍ x := distPullback ho (x.2 - regular dWin (o.a.harmonic q C))`.
2. Define the shifted chordal field
   `h' x := H_ℍ x + regular hWin (o.word.mean q) + regular hWin (openingShift o q b)`.
   On `hCap (2 * o.R)`, `restrictField (hCap (2 * o.R)) (h' x) = o.localField q b C x.2`.
3. Using `InteractingSLE.GFF.CMLimit` and `openingShiftZs`, construct an equivalent probability
   measure `Q ~ J` on `DiskPair` (`Q = J.withDensity (ENNReal.ofReal ∘ d ∘ H_ℍ)`) such that:
   - `Q.map h' = o.word.field q` (`gffLaw hWin (o.word.mean q)`);
   - at every `RecordStop` `τ` of `Radial.past`, `ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A`
     holds for `A x = H ∩ o.f ⁻¹' (x.1.dom (τ x.1))`;
   - for every `η : HTest`, a.e. on `tsupport η ⊆ A x`,
     `condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y (dirTest η))) x =
       charGaussian (-∫ z, openingShift o q b z * dirTest η z) (energy H η)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1

open IGBlueprint InteractingSLE InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N62_4ChartLaw

/-! ### Finite-dimensional standard Gaussian tilt identity -/

private def stdGaussianE (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

private instance isProbabilityMeasure_stdGaussianE (n : ℕ) :
    IsProbabilityMeasure (stdGaussianE n) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable).2 inferInstance

private theorem charFun_stdGaussianE (n : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun (stdGaussianE n) t = charGaussian 0 (∑ i, (t i) ^ 2) := by
  rw [charFun_apply, stdGaussianE,
    integral_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
      ((N4_1.continuous_char t).measurable.aestronglyMeasurable)]
  have he : (fun x : Fin n → ℝ => cexp (((⟪(MeasurableEquiv.toLp 2 (Fin n → ℝ)) x, t⟫ : ℝ) : ℂ) * I)) =
      fun x => ∏ i : Fin n, cexp (((t i * x i : ℝ) : ℂ) * I) := by
    funext x
    rw [← Complex.exp_sum]
    congr 1
    have hinner : ⟪(MeasurableEquiv.toLp 2 (Fin n → ℝ)) x, t⟫ = ∑ i, t i * x i := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner, Complex.ofReal_sum, Finset.sum_mul]
  rw [he, integral_fintype_prod_eq_prod (f := fun i y => cexp (((t i * y : ℝ) : ℂ) * I))]
  have h1d : ∀ i : Fin n,
      (∫ x : ℝ, cexp (((t i * x : ℝ) : ℂ) * I) ∂gaussianReal 0 1) =
        cexp (-((t i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have h := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (t i)
    rw [charFun_apply_real] at h
    convert h using 2
    · ext x; congr 1; push_cast; ring
    · simp; ring
  simp_rw [h1d, ← Complex.exp_sum]
  unfold charGaussian
  congr 1
  rw [Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, neg_div]

private theorem integral_gaussianReal_cis_exp (u α : ℝ) :
    (∫ y : ℝ, cis (u * (y + α)) * (Real.exp (-α * y) : ℂ) ∂gaussianReal 0 1) =
      charGaussian 0 (u ^ 2) * (Real.exp (α ^ 2 / 2) : ℂ) := by
  have hgt := gaussian_withTilt α
  have hmeas_d : Measurable (gaussianTilt α) := measurable_gaussianTilt α
  have hlt : ∀ᵐ y ∂gaussianReal 0 1, gaussianTilt α y < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h1 : (∫ y : ℝ, cis (u * (y + α)) ∂(gaussianReal 0 1).withDensity (gaussianTilt α)) =
      ∫ y : ℝ, (Real.exp (-α * y - α ^ 2 / 2) : ℂ) * cis (u * (y + α)) ∂gaussianReal 0 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d hlt]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [gaussianTilt, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  have h2 : (∫ y : ℝ, cis (u * (y + α)) ∂gaussianReal (-α) 1) = charGaussian 0 (u ^ 2) := by
    have hmap : (gaussianReal (-α) 1).map (· + α) = gaussianReal 0 1 := by
      rw [gaussianReal_map_add_const]; simp
    have hc : Continuous fun z : ℝ => cis (u * z) := by unfold cis; fun_prop
    rw [← integral_map (measurable_add_const α).aemeasurable hc.aestronglyMeasurable, hmap]
    have h := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) u
    rw [charFun_apply_real] at h
    convert h using 2
    · ext z; unfold cis; congr 1; push_cast; ring
    · unfold charGaussian; simp
  rw [hgt, h2] at h1
  have hmul : (fun y : ℝ => cis (u * (y + α)) * (Real.exp (-α * y) : ℂ)) =
      fun y => (Real.exp (α ^ 2 / 2) : ℂ) *
        ((Real.exp (-α * y - α ^ 2 / 2) : ℂ) * cis (u * (y + α))) := by
    funext y
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have e : α ^ 2 / 2 + (-α * y - α ^ 2 / 2) = -α * y := by ring
    rw [e, mul_comm]
  rw [hmul, integral_const_mul, ← h1, mul_comm]

private theorem integral_stdGaussianE_tilt {n : ℕ} (u α : Fin n → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin n),
        cis (∑ i, u i * (y i + α i)) * (Real.exp (-∑ i, α i * y i) : ℂ) ∂stdGaussianE n) =
      charGaussian 0 (∑ i, (u i) ^ 2) *
        (∫ y : EuclideanSpace ℝ (Fin n),
          (Real.exp (-∑ i, α i * y i) : ℂ) ∂stdGaussianE n) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hf1 : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      cis (∑ i, u i * (y i + α i)) * (Real.exp (-∑ i, α i * y i) : ℂ) := by
    unfold cis; fun_prop
  have hf2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => (Real.exp (-∑ i, α i * y i) : ℂ) := by
    fun_prop
  rw [stdGaussianE,
    integral_map e.measurable.aemeasurable hf1.measurable.aestronglyMeasurable,
    integral_map e.measurable.aemeasurable hf2.measurable.aestronglyMeasurable]
  have hp1 : (fun x : Fin n → ℝ =>
      cis (∑ i, u i * ((e x) i + α i)) * (Real.exp (-∑ i, α i * (e x) i) : ℂ)) =
      fun x => ∏ i : Fin n, (cis (u i * (x i + α i)) * (Real.exp (-α i * x i) : ℂ)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold cis
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
      rfl
    · rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 2; refine Finset.sum_congr rfl fun i _ => ?_; simp [e]
  have hp2 : (fun x : Fin n → ℝ => (Real.exp (-∑ i, α i * (e x) i) : ℂ)) =
      fun x => ∏ i : Fin n, (Real.exp (-α i * x i) : ℂ) := by
    funext x
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2; refine Finset.sum_congr rfl fun i _ => ?_; simp [e]
  rw [hp1, hp2,
    integral_fintype_prod_eq_prod (f := fun i y => cis (u i * (y + α i)) * (Real.exp (-α i * y) : ℂ)),
    integral_fintype_prod_eq_prod (f := fun i y => (Real.exp (-α i * y) : ℂ))]
  simp_rw [integral_gaussianReal_cis_exp]
  have h0 : ∀ i : Fin n,
      (∫ y : ℝ, (Real.exp (-α i * y) : ℂ) ∂gaussianReal 0 1) = (Real.exp (α i ^ 2 / 2) : ℂ) := by
    intro i
    have h := integral_gaussianReal_cis_exp 0 (α i)
    simp only [zero_mul, cis, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      charGaussian, zero_pow two_ne_zero, zero_div, sub_self, mul_zero] at h
    exact h
  simp_rw [h0, Finset.prod_mul_distrib]
  congr 1
  unfold charGaussian
  rw [← Complex.exp_sum, Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp [neg_div]

/-! ### Finite-dimensional `ProjectionTest` under a smooth Cameron–Martin tilt -/

private theorem dirTest_sub_sum {n : ℕ} (f : HTest) (v : Fin n → HTest) (α : Fin n → ℝ) :
    dirTest (f - ∑ i, α i • v i) = dirTest f - ∑ i, α i • dirTest (v i) := by
  ext z
  have h1 := N2_2Integrand.dirTest_eq_lapTest (f - ∑ i, α i • v i) le_rfl
    (f - ∑ i, α i • v i).tsupport_subset
  have h2 := N2_2Integrand.dirTest_eq_lapTest f le_rfl f.tsupport_subset
  have h3 : ∀ i, dirTest (v i) = InteractingSLE.LocalSets.lapTest hWin ⟨(v i : ℂ → ℝ), (v i).contDiff,
      (v i).hasCompactSupport, (v i).tsupport_subset⟩ :=
    fun i => N2_2Integrand.dirTest_eq_lapTest (v i) le_rfl (v i).tsupport_subset
  -- Compare via `negLap_eq` (`-(2π)⁻¹ * laplacian`)
  have hcd_f : ContDiff ℝ 2 (f : ℂ → ℝ) := f.contDiff.of_le (by simp)
  have hcd_v : ∀ i, ContDiff ℝ 2 (v i : ℂ → ℝ) := fun i => (v i).contDiff.of_le (by simp)
  have hcd_sum : ContDiff ℝ 2 ((∑ i, α i • v i : HTest) : ℂ → ℝ) :=
    (∑ i, α i • v i : HTest).contDiff.of_le (by simp)
  have hsum_eval : ∀ (g : Fin n → HTest) (w : ℂ), ((∑ i, g i : HTest) : ℂ → ℝ) w = ∑ i, (g i : ℂ → ℝ) w := fun g w => by
    let ev : HTest →+ ℝ := ⟨⟨fun φ => φ w, rfl⟩, fun _ _ => rfl⟩
    change ev (∑ i, g i) = ∑ i, ev (g i)
    exact map_sum ev g Finset.univ
  rw [dirTest_apply, N2_2Integrand.negLap_eq ((f - ∑ i, α i • v i).contDiff.of_le (by simp))]
  rw [IsSubApply.sub_apply, hsum_eval]
  simp only [IsSMulApply.smul_apply, smul_eq_mul]
  rw [dirTest_apply, N2_2Integrand.negLap_eq hcd_f]
  have hsub_fn : ((f - ∑ i, α i • v i : HTest) : ℂ → ℝ) =
      (f : ℂ → ℝ) - ((∑ i, α i • v i : HTest) : ℂ → ℝ) := rfl
  rw [hsub_fn, (hcd_f.contDiffAt.laplacian_sub hcd_sum.contDiffAt)]
  have hlap_sum : Laplacian.laplacian ((∑ i, α i • v i : HTest) : ℂ → ℝ) z =
      ∑ i, α i * Laplacian.laplacian (v i : ℂ → ℝ) z := by
    have hfn : ((∑ i, α i • v i : HTest) : ℂ → ℝ) = ∑ i : Fin n, fun w => α i * (v i w) := by
      funext w
      rw [hsum_eval, Finset.sum_apply]
      simp only [IsSMulApply.smul_apply, smul_eq_mul]
    rw [hfn]
    have hsum_lap : ∀ s : Finset (Fin n),
        Laplacian.laplacian (∑ i ∈ s, fun w => α i * (v i w)) z =
          ∑ i ∈ s, Laplacian.laplacian (fun w => α i * (v i w)) z := fun s => by
      induction s using Finset.induction with
      | empty => simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
      | @insert a t ha ih =>
        have hadd := (((hcd_v a).const_smul (α a)).contDiffAt (x := z)).laplacian_add
          (ContDiffAt.sum (s := t) (x := z) fun i _ => ((hcd_v i).const_smul (α i)).contDiffAt)
        have hsum_eq' : (∑ i ∈ t, fun w => α i * (v i) w) = fun x => ∑ i ∈ t, α i * (v i) x := by
          funext x; simp
        simp only [Pi.smul_def, smul_eq_mul] at hadd
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hsum_eq', hadd, ← hsum_eq', ih]
    rw [hsum_lap Finset.univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact InnerProductSpace.laplacian_smul (α i) (hcd_v i).contDiffAt
  rw [hlap_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dirTest_apply, N2_2Integrand.negLap_eq (hcd_v i)]
  ring

/-- Core finite-dimensional tilt identity: for any smooth `f : HTest`, tilting by
`exp(-H_ℍ (dirTest f) - E(f)/2)` shifts the conditional law of `coefficients v 0 H_ℍ`
on `{∀ i, tsupport (v i) ⊆ A ω}` by `-dirPair H f (v i)`. -/
theorem projectionTest_tilt_finite {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {H_ℍ : Ω → HField}
    (hH : Measurable H_ℍ) {A : Ω → Set ℂ} (hPT : ProjectionTest P G H_ℍ 0 A)
    {n : ℕ} (v : Fin n → HTest) (hv : OrthonormalTests v) (f : HTest) (u : Fin n → ℝ)
    (hint : Integrable (fun ω => Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2)) P)
    {B : Set Ω} (hB : MeasurableSet[G ⊔ observed (remainder v 0 ∘ H_ℍ)] B)
    (hBsub : B ⊆ {ω | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A ω}) :
    (∫ ω in B, cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + dirPair QuantumZipper.H f (v i))) *
        (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) =
      charGaussian 0 (∑ i, (u i) ^ 2) *
        (∫ ω in B, (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) := by
  let Jv : MeasurableSpace Ω := G ⊔ observed (remainder v 0 ∘ H_ℍ)
  letI : MeasurableSpace Ω := mΩ
  have hJv : Jv ≤ mΩ := sup_le hG ((N4_1.measurable_remainder v 0).comp hH).comap_le
  let α : Fin n → ℝ := fun i => dirPair QuantumZipper.H f (v i)
  let fperp : HTest := f - ∑ i, α i • v i
  let R : Ω → ℝ := fun ω => remainder v 0 (H_ℍ ω) (dirTest fperp)
  let W : Ω → ℝ := fun ω => Real.exp (-R ω - energy QuantumZipper.H f / 2)
  have hRm : Measurable[Jv] R :=
    ((N25_2.measurable_eval (dirTest fperp)).comp (comap_measurable _)).mono le_sup_right le_rfl
  have hWm : Measurable[Jv] W := (Real.continuous_exp.measurable.comp
    (hRm.neg.sub measurable_const))
  -- Exact decomposition: `H_ℍ ω (dirTest f) = ∑ i, α i * c_i(ω) + R ω`
  have hdecomp : ∀ ω, H_ℍ ω (dirTest f) = ∑ i, α i * coefficients v 0 (H_ℍ ω) i + R ω := by
    intro ω
    have hrem_fperp : H_ℍ ω (dirTest fperp) = R ω := by
      have horth : ∀ i, regular hWin (v i) (dirTest fperp) = 0 := by
        intro i
        have hloc : LocallyIntegrableOn (v i : ℂ → ℝ) (points hWin) :=
          (v i).continuous.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
        rw [N25_2.regular_apply hloc,
          ← N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H subset_rfl
            (v i).tsupport_subset (dirTest fperp),
          N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
            (v i).tsupport_subset fperp.tsupport_subset]
        -- Expand `dirPair H (v i) fperp = dirPair H (v i) f - ∑ j, α j * dirPair H (v i) (v j) = 0`
        rw [← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
          (v i).tsupport_subset fperp.tsupport_subset,
          dirTest_sub_sum,
          N2_2Integrand.covVec_dirTest QuantumZipper.isOpen_H subset_rfl (v i) (v i).tsupport_subset]
        have hlin : (N2_2Integrand.covL QuantumZipper.isOpen_H subset_rfl)
            (dirTest f - ∑ j, α j • dirTest (v j)) =
            QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest f) -
              ∑ j, α j • QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest (v j)) := by
          rw [map_sub, map_sum]
          simp only [map_smul, N2_2Integrand.covL_apply]
          rfl
        change ⟪QuantumZipper.K3.gradFeat QuantumZipper.H (v i),
          (N2_2Integrand.covL QuantumZipper.isOpen_H subset_rfl)
            (dirTest f - ∑ j, α j • dirTest (v j))⟫ = 0
        rw [hlin, inner_sub_right, inner_sum]
        simp only [inner_smul_right]
        have h1 : ⟪QuantumZipper.K3.gradFeat QuantumZipper.H (v i),
            QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest f)⟫ = α i := by
          rw [← N2_2Integrand.covVec_dirTest QuantumZipper.isOpen_H subset_rfl (v i) (v i).tsupport_subset,
            N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
              (v i).tsupport_subset f.tsupport_subset]
          change dirPair QuantumZipper.H (v i) f = dirPair QuantumZipper.H f (v i)
          unfold dirPair
          rw [add_comm (f : ℂ → ℝ) (v i : ℂ → ℝ)]; ring
        have h2 : ∀ j, ⟪QuantumZipper.K3.gradFeat QuantumZipper.H (v i),
            QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest (v j))⟫ = if i = j then 1 else 0 := fun j => by
          rw [← N2_2Integrand.covVec_dirTest QuantumZipper.isOpen_H subset_rfl (v i) (v i).tsupport_subset,
            N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
              (v i).tsupport_subset (v j).tsupport_subset]
          exact hv i j
        rw [h1]
        simp_rw [h2]
        simp [mul_ite]
      dsimp only [R, remainder]
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
      simp only [ContinuousLinearMap.smul_apply, horth, smul_zero, Finset.sum_const_zero, sub_zero]
    have hcoeff0 : ∀ i, coefficients v 0 (H_ℍ ω) i = H_ℍ ω (dirTest (v i)) := fun i => by
      unfold coefficients
      have h0 : regular hWin (0 : ℂ → ℝ) = 0 := by
        ext ψ; rw [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, N25_2.regular_apply (locallyIntegrableOn_const 0)]; simp
      rw [h0, sub_zero]
    have hdt : H_ℍ ω (dirTest fperp) = H_ℍ ω (dirTest f) - ∑ i, α i * H_ℍ ω (dirTest (v i)) := by
      dsimp only [fperp]
      rw [dirTest_sub_sum, map_sub, map_sum]
      simp [map_smul, smul_eq_mul]
    rw [← hrem_fperp, hdt]
    simp_rw [hcoeff0]
    ring
  -- Truncate to `B_M := B ∩ {ω | W ω ≤ M}` for `M : ℕ`, prove equality on `B_M`, then pass `M → ∞`
  let BM : ℕ → Set Ω := fun M => B ∩ {ω | W ω ≤ (M : ℝ)}
  have hBM_meas : ∀ M, MeasurableSet[Jv] (BM M) := fun M =>
    hB.inter (hWm measurableSet_Iic)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω => e (coefficients v 0 (H_ℍ ω))
  have hYm : Measurable[mΩ] Y := by
    have hc : Measurable[mΩ] (coefficients v 0 ∘ H_ℍ) :=
      Measurable.comp (N4_1.measurable_coefficients v 0) hH
    exact e.measurable.comp hc
  have hBM_eq : ∀ M : ℕ,
      (∫ ω in BM M, cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i)) *
          (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) =
        charGaussian 0 (∑ i, (u i) ^ 2) *
          (∫ ω in BM M, (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) := by
    intro M
    let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      @Measure.map Ω (EuclideanSpace ℝ (Fin n)) mΩ _ Y ((@Measure.restrict Ω mΩ P (BM M)).withDensity (fun ω => ENNReal.ofReal (W ω)))
    have hW_int : IntegrableOn W (BM M) P := by
      refine (integrableOn_const (C := (M : ℝ)) (hs := measure_ne_top P _)).mono'
        (hWm.mono hJv le_rfl).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (hJv _ (hBM_meas M))] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hω.2
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      dsimp only [ν]
      rw [Measure.map_apply hYm MeasurableSet.univ, preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hle : ∀ ω, ENNReal.ofReal (W ω) ≤ ‖W ω‖ₑ := fun ω => by
        rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact lt_of_le_of_lt (lintegral_mono hle) hW_int.2
    have hchar_ν : ∀ t : EuclideanSpace ℝ (Fin n),
        charFun ν t = ((∫ ω in BM M, W ω ∂P : ℝ) : ℂ) * charGaussian 0 (∑ i, (t i) ^ 2) := by
      intro t
      dsimp only [ν]
      rw [charFun_apply, integral_map hYm.aemeasurable
        ((N4_1.continuous_char t).measurable.aestronglyMeasurable)]
      rw [show (∫ ω, cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) ∂(P.restrict (BM M)).withDensity (fun ω => ENNReal.ofReal (W ω))) =
            ∫ ω in BM M, (ENNReal.ofReal (W ω)).toReal • cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) ∂P from by
          letI : MeasurableSpace Ω := mΩ
          exact integral_withDensity_eq_integral_toReal_smul (f := fun ω => ENNReal.ofReal (W ω))
            (ENNReal.measurable_ofReal.comp (hWm.mono hJv le_rfl))
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
      have hsmul : ∀ ω, (ENNReal.ofReal (W ω)).toReal • cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) =
          (W ω : ℂ) * cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i) := fun ω => by
        have hinner : ⟪Y ω, t⟫ = ∑ i, t i * coefficients v 0 (H_ℍ ω) i := by
          simp [Y, e, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, hinner]
        rfl
      simp_rw [hsmul]
      -- Pull `W ω` (bounded `Jv`-measurable on `BM M`) out of `condExp Jv P`
      have hint_prod : Integrable (fun ω => (BM M).indicator (fun ω => (W ω : ℂ)) ω *
          cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i)) P := by
        refine (integrable_const (M : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
        · exact ((Complex.continuous_ofReal.measurable.comp (hWm.mono hJv le_rfl)).indicator
            (hJv _ (hBM_meas M)) |>.mul
            (by
              have hfun : (fun ω => cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i)) =
                  (fun x => cexp (((⟪x, t⟫ : ℝ) : ℂ) * I)) ∘ Y := funext fun ω => by
                have : ⟪Y ω, t⟫ = ∑ i, t i * coefficients v 0 (H_ℍ ω) i := by
                  simp [Y, e, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
                simp [this, cis]
              rw [hfun]
              exact (N4_1.continuous_char t).measurable.comp hYm)).aestronglyMeasurable
        · by_cases hω : ω ∈ BM M
          · rw [indicator_of_mem hω, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), norm_cis, mul_one]
            exact hω.2
          · rw [indicator_of_notMem hω, zero_mul, norm_zero]; positivity
      have hint_cis : Integrable (fun ω => cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i)) P :=
        (N4_1.integrable_char hYm t).congr (ae_of_all _ fun ω => by
          have : ⟪Y ω, t⟫ = ∑ i, t i * coefficients v 0 (H_ℍ ω) i := by
            simp [Y, e, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
          simp [this, cis])
      have hind_sm : StronglyMeasurable[Jv] (fun ω => (BM M).indicator (fun ω => (W ω : ℂ)) ω) :=
        ((Complex.continuous_ofReal.measurable.comp hWm).indicator (hBM_meas M)).stronglyMeasurable
      have hce_mul := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hind_sm hint_prod hint_cis
      have hpt := hPT n v hv (fun i => t i)
      calc ∫ ω in BM M, (W ω : ℂ) * cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i) ∂P
          = ∫ ω, (BM M).indicator (fun ω => (W ω : ℂ)) ω *
              cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i) ∂P := by
            rw [← integral_indicator (hJv _ (hBM_meas M))]
            refine integral_congr_ae (ae_of_all _ fun ω => ?_)
            by_cases hω : ω ∈ BM M <;> simp [hω]
        _ = ∫ ω, P[fun ω => (BM M).indicator (fun ω => (W ω : ℂ)) ω *
              cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i) | Jv] ω ∂P :=
            (integral_condExp hJv).symm
        _ = ∫ ω, (BM M).indicator (fun ω => (W ω : ℂ)) ω *
              P[fun ω => cis (∑ i, t i * coefficients v 0 (H_ℍ ω) i) | Jv] ω ∂P :=
            integral_congr_ae hce_mul
        _ = ∫ ω, (BM M).indicator (fun ω => (W ω : ℂ)) ω *
              charGaussian 0 (∑ i, (t i) ^ 2) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hpt] with ω hω
            by_cases hmem : ω ∈ BM M
            · rw [indicator_of_mem hmem, hω (hBsub hmem.1)]
            · rw [indicator_of_notMem hmem, zero_mul, zero_mul]
        _ = ((∫ ω in BM M, W ω ∂P : ℝ) : ℂ) * charGaussian 0 (∑ i, (t i) ^ 2) := by
            have hW_BM : IntegrableOn W (BM M) P :=
              (integrableOn_const (C := (M : ℝ)) (hs := measure_ne_top P _)).mono'
                (hWm.mono hJv le_rfl).aestronglyMeasurable.restrict
                (ae_restrict_of_forall_mem (hJv _ (hBM_meas M)) fun ω hω => by
                  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hω.2)
            rw [integral_mul_const, integral_indicator (hJv _ (hBM_meas M))]
            congr 1
            exact (Complex.ofRealCLM.integral_comp_comm hW_BM)
    have hν_eq : ν = ENNReal.ofReal (∫ ω in BM M, W ω ∂P) • stdGaussianE n := by
      have hW_nn : 0 ≤ ∫ ω in BM M, W ω ∂P :=
        setIntegral_nonneg (hJv _ (hBM_meas M)) fun ω _ => (Real.exp_pos _).le
      haveI : IsFiniteMeasure (ENNReal.ofReal (∫ ω in BM M, W ω ∂P) • stdGaussianE n) :=
        ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [hchar_ν t, charFun_apply, integral_smul_measure, ← charFun_apply,
        charFun_stdGaussianE, ENNReal.toReal_ofReal hW_nn, Complex.real_smul]
    -- Evaluate `∫ F₁ dν = charGaussian 0 (∑ u_i²) * ∫ F₂ dν`!
    have heq_fac : ∀ ω, (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) =
        (W ω : ℂ) * (Real.exp (-∑ i, α i * (Y ω) i) : ℂ) := fun ω => by
      rw [hdecomp ω, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; change -(_ + R ω) - _ = (-R ω - _) + -∑ i, α i * (coefficients v 0 (H_ℍ ω) i); ring
    have hmap_int : ∀ F : EuclideanSpace ℝ (Fin n) → ℂ, Continuous F →
        (∫ ω in BM M, (W ω : ℂ) * F (Y ω) ∂P) =
          ((∫ ω in BM M, W ω ∂P : ℝ) : ℂ) * (∫ y, F y ∂stdGaussianE n) := by
      intro F hFc
      have h1 : (∫ y, F y ∂ν) = ∫ ω in BM M, (W ω : ℂ) * F (Y ω) ∂P := by
        dsimp only [ν]
        rw [integral_map hYm.aemeasurable hFc.measurable.aestronglyMeasurable]
        rw [show (∫ ω, F (Y ω) ∂(P.restrict (BM M)).withDensity (fun ω => ENNReal.ofReal (W ω))) =
              ∫ ω in BM M, (ENNReal.ofReal (W ω)).toReal • F (Y ω) ∂P from by
            letI : MeasurableSpace Ω := mΩ
            exact integral_withDensity_eq_integral_toReal_smul (f := fun ω => ENNReal.ofReal (W ω))
              (ENNReal.measurable_ofReal.comp (hWm.mono hJv le_rfl))
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change (ENNReal.ofReal (W ω)).toReal • F (Y ω) = (W ω : ℂ) * F (Y ω)
        rw [ENNReal.toReal_ofReal (show 0 ≤ W ω from (Real.exp_pos _).le), Complex.real_smul]
      rw [← h1, hν_eq, integral_smul_measure, ENNReal.toReal_ofReal
        (setIntegral_nonneg (hJv _ (hBM_meas M)) fun ω _ => (Real.exp_pos _).le),
        Complex.real_smul]
    have hF1 : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
        cis (∑ i, u i * (y i + α i)) * (Real.exp (-∑ i, α i * y i) : ℂ) := by
      unfold cis; fun_prop
    have hF2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => (Real.exp (-∑ i, α i * y i) : ℂ) := by
      fun_prop
    calc ∫ ω in BM M, cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i)) *
            (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P
        = ∫ ω in BM M, (W ω : ℂ) *
            (cis (∑ i, u i * ((Y ω) i + α i)) * (Real.exp (-∑ i, α i * (Y ω) i) : ℂ)) ∂P := by
          refine setIntegral_congr_fun (hJv _ (hBM_meas M)) fun ω _ => ?_
          rw [heq_fac ω]
          have hcis : cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i)) =
              cis (∑ i, u i * ((Y ω) i + α i)) := rfl
          rw [hcis]; ring
      _ = ((∫ ω in BM M, W ω ∂P : ℝ) : ℂ) *
            (∫ y, cis (∑ i, u i * (y i + α i)) * (Real.exp (-∑ i, α i * y i) : ℂ) ∂stdGaussianE n) :=
          hmap_int _ hF1
      _ = charGaussian 0 (∑ i, (u i) ^ 2) * (((∫ ω in BM M, W ω ∂P : ℝ) : ℂ) *
            (∫ y, (Real.exp (-∑ i, α i * y i) : ℂ) ∂stdGaussianE n)) := by
          rw [integral_stdGaussianE_tilt u α]; ring
      _ = charGaussian 0 (∑ i, (u i) ^ 2) *
            (∫ ω in BM M, (W ω : ℂ) * (Real.exp (-∑ i, α i * (Y ω) i) : ℂ) ∂P) := by
          rw [hmap_int _ hF2]
      _ = charGaussian 0 (∑ i, (u i) ^ 2) *
            (∫ ω in BM M, (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) := by
          congr 1; refine setIntegral_congr_fun (hJv _ (hBM_meas M)) fun ω _ => (heq_fac ω).symm
  -- Pass `M → ∞` by dominated convergence using `hint`!
  have hmono_BM : Monotone BM := fun a b hab ω hω =>
    ⟨hω.1, show W ω ≤ (b : ℝ) from le_trans hω.2 (Nat.cast_le.2 hab)⟩
  have hUnion_BM : ⋃ M : ℕ, BM M = B := by
    ext ω; simp only [mem_iUnion, BM, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨M, hM⟩ := exists_nat_ge (W ω); ⟨M, h, hM⟩⟩
  have ht1 : Tendsto (fun M => ∫ ω in BM M,
      cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i)) *
        (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) atTop
      (𝓝 (∫ ω in B, cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i)) *
        (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P)) := by
    rw [← hUnion_BM]
    refine tendsto_setIntegral_of_monotone (fun M => hJv _ (hBM_meas M)) hmono_BM ?_
    refine (hint.mono' ?_ (ae_of_all _ fun ω => ?_)).integrableOn
    · letI : MeasurableSpace Ω := mΩ
      have hcis_m : Measurable (fun ω => cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i))) :=
        (show Continuous cis from by unfold cis; fun_prop).measurable.comp
          (Finset.measurable_sum _ fun i _ => measurable_const.mul
            (((measurable_pi_apply i).comp ((N4_1.measurable_coefficients v 0).comp hH)).add_const (α i)))
      exact (hcis_m.mul (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
        (((N25_2.measurable_eval (dirTest f)).comp hH).neg.sub measurable_const)))).aestronglyMeasurable
    · rw [norm_mul, show ‖cis (∑ i, u i * (coefficients v 0 (H_ℍ ω) i + α i))‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  have ht2 : Tendsto (fun M => ∫ ω in BM M,
      (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P) atTop
      (𝓝 (∫ ω in B, (Real.exp (-H_ℍ ω (dirTest f) - energy QuantumZipper.H f / 2) : ℂ) ∂P)) := by
    rw [← hUnion_BM]
    exact tendsto_setIntegral_of_monotone (fun M => hJv _ (hBM_meas M)) hmono_BM
      hint.ofReal.integrableOn
  exact tendsto_nhds_unique (ht1.congr fun M => hBM_eq M) (ht2.const_mul _)

/-! ### Main Cameron–Martin tilt of `DiskSurvival` -/

/-- The pulled-back centered half-plane GFF on `DiskPair`. -/
def pulledCentered (o : Opening) (q C : ℝ) (hz : 0 < o.z.im) (x : DiskPair) : HField :=
  distPullback (opening_full_disk o hz) (x.2 - regular dWin (o.a.harmonic q C))

/-- The tilted chordal half-plane field on `DiskPair`. -/
def tiltedField (o : Opening) (q b C : ℝ) (hz : 0 < o.z.im) (x : DiskPair) : HField :=
  pulledCentered o q C hz x + regular hWin (o.word.mean q) + regular hWin (openingShift o q b)

theorem measurable_pulledCentered (o : Opening) (q C : ℝ) (hz : 0 < o.z.im) :
    Measurable (pulledCentered o q C hz) := by
  unfold pulledCentered
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have heq : (fun x : DiskPair =>
      distPullback (opening_full_disk o hz) (x.2 - regular dWin (o.a.harmonic q C)) φ) =
      fun x => (x.2 - regular dWin (o.a.harmonic q C)) (SupercriticalConformalCovariance.confPushTest (opening_full_disk o hz) φ) :=
    funext fun x => distPullback_apply _ _ _
  rw [heq]
  exact (N25_2.measurable_eval _).comp ((N25_2.measurable_sub_fld _).comp measurable_snd)

theorem measurable_tiltedField (o : Opening) (q b C : ℝ) (hz : 0 < o.z.im) :
    Measurable (tiltedField o q b C hz) :=
  (N25_2.measurable_add_fld _).comp ((N25_2.measurable_add_fld _).comp
    (measurable_pulledCentered o q C hz))

/-- On `hCap (2 * o.R)`, `tiltedField` agrees identically with `o.localField q b C x.2`. -/
theorem restrictField_tiltedField_eq_localField {q b C : ℝ} (hq : 0 < q) {o : Opening}
    (hv : o.valid) (x : DiskPair) :
    restrictField (hCap (2 * o.R)) (tiltedField o q b C (by linarith [hv.2.1, hv.2.2.1]) x) =
      o.localField q b C x.2 := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have ho := opening_full_disk o hz_pos
  have h2R_open : IsOpen (halfDisk (2 * o.R)) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have h2R_sub : points (hCap (2 * o.R)) ⊆ points hWin := fun w hw => by
    have hw' : w ∈ halfDisk (2 * o.R) := by simpa [points, hCap, win, h2R_open.interior_eq] using hw
    exact hw'.1
  have h2R_sub3 : points (hCap (2 * o.R)) ⊆ points (hCap (3 * o.R)) := fun w hw => by
    have h3R_open : IsOpen (halfDisk (3 * o.R)) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
    have hw' : w ∈ halfDisk (2 * o.R) := by simpa [points, hCap, win, h2R_open.interior_eq] using hw
    have hw3 : w ∈ halfDisk (3 * o.R) := ⟨hw'.1, Metric.ball_subset_ball (by linarith) hw'.2⟩
    simpa [points, hCap, win, h3R_open.interior_eq] using hw3
  have hloc_ha : LocallyIntegrableOn (o.a.harmonic q C) (points dWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hzD => (N21_1.harmonic_harmonic o.a q C z (by rwa [show points dWin = D from Metric.isOpen_ball.interior_eq] at hzD)).1.continuousAt.continuousWithinAt)
      dWin.isOpen.measurableSet
  have hloc_wm : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
    obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have hspec := Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension
      (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
    exact ContinuousOn.locallyIntegrableOn
      (fun z hzH => (hspec.1 z hzH).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hloc_sh : LocallyIntegrableOn (openingShift o q b) (points hWin) :=
    locallyIntegrableOn_openingShift hR hz q b
  have hcorr_cont : ContinuousOn (fun z => o.correction q b z - o.calibration q b C)
      (points (hCap (2 * o.R))) :=
    (continuousOn_correction o hR hz q b).mono (fun w hw => by
      have hw' : w ∈ halfDisk (2 * o.R) := by simpa [points, hCap, win, h2R_open.interior_eq] using hw
      exact Metric.ball_subset_ball (by linarith) hw'.2) |>.sub continuousOn_const
  have hf_diff : DifferentiableOn ℂ o.f (points (hCap (2 * o.R))) := ho.1.mono h2R_sub
  have hf_inj : InjOn o.f (points (hCap (2 * o.R))) := ho.2.injOn.mono h2R_sub
  have hf_maps : MapsTo o.f (points (hCap (2 * o.R))) (points dWin) := ho.2.mapsTo.mono_left h2R_sub
  have hf_dnz : ∀ z ∈ points (hCap (2 * o.R)), deriv o.f z ≠ 0 :=
    fun z hz' => QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H ho.1 ho.2.injOn (h2R_sub hz')
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (V := hCap (2 * o.R)) (U := dWin)
    (b := fun z => o.correction q b z - o.calibration q b C)
    hf_diff hf_inj hf_maps hcorr_cont
  -- Show `restrictField` satisfies the defining property of `o.localField`
  have hres : ∀ φ : Test (hCap (2 * o.R)),
      restrictField (hCap (2 * o.R)) (tiltedField o q b C hz_pos x) φ =
        tiltedField o q b C hz_pos x (asTest hWin φ) :=
    fun φ => N4_7.restrictField_apply h2R_sub _ φ
  ext φ
  rw [hres φ]
  show (pulledCentered o q C hz_pos x + regular hWin (o.word.mean q) +
      regular hWin (openingShift o q b)) (asTest hWin φ) =
    pullAdd (hCap (2 * o.R)) o.f (fun z => o.correction q b z - o.calibration q b C) x.2 φ
  rw [hP x.2 φ]
  simp only [ContinuousLinearMap.add_apply, pulledCentered, distPullback_apply,
    ContinuousLinearMap.sub_apply]
  have hψ_eq : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) = P φ := by
    ext y
    by_cases hy : y ∈ o.f '' points (hCap (2 * o.R))
    · obtain ⟨z, hzV, rfl⟩ := hy
      have hzH : z ∈ points hWin := h2R_sub hzV
      have hdnz : ‖deriv o.f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H ho.1 ho.2.injOn hzH))
      have h1 : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) (o.f z) * ‖deriv o.f z‖ ^ 2 = (asTest hWin φ) z := by
        have hfy : o.f z ∈ (dWin : Set ℂ) := ho.2.mapsTo hzH
        have hinv_z : Function.invFunOn o.f (hWin : Set ℂ) (o.f z) = z := ho.2.injOn.leftInvOn_invFunOn hzH
        have hinv_mul : ‖deriv (Function.invFunOn o.f (hWin : Set ℂ)) (o.f z)‖ ^ 2 * ‖deriv o.f z‖ ^ 2 = 1 := by
          have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul ho hzH)
          rw [norm_mul, norm_one] at hm; rw [← mul_pow, hm, one_pow]
        change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn o.f (hWin : Set ℂ)) dWin (asTest hWin φ) (o.f z) *
            ‖deriv o.f z‖ ^ 2 = _
        rw [SmallGammaGeodesics.CC.confPullFun_of_mem hfy, hinv_z, mul_right_comm, hinv_mul, one_mul]
      have h2 : P φ (o.f z) * ‖deriv o.f z‖ ^ 2 = φ z := hPj φ z hzV
      have h3 : (asTest hWin φ) z = φ z := N4_7.asTest_apply h2R_sub φ z
      exact mul_right_cancel₀ hdnz (h1.trans (h3.trans h2.symm))
    · have h1 : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) y = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hy ?_
        -- `tsupport (confPushTest ho (asTest hWin φ)) ⊆ o.f '' tsupport (asTest hWin φ) ⊆ o.f '' points (hCap (2*o.R))`
        have hsub_ts := InteractingSLE.WangWu.tsupport_confPushTest_subset ho (asTest hWin φ) hmem
        obtain ⟨z, hzts, rfl⟩ := hsub_ts
        have hts_eq : tsupport (asTest hWin φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
          congr 1; funext w; exact N4_7.asTest_apply h2R_sub φ w
        rw [hts_eq] at hzts
        exact ⟨z, φ.tsupport_subset hzts, rfl⟩
      have h2 : P φ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hy (hPs φ hmem)
      rw [h1, h2]
  have ho' : SupercriticalConformalCovariance.IsConformalBijection o.f hWin dWin := by
    change SupercriticalConformalCovariance.IsConformalBijection o.f (points hWin) (points dWin) at ho
    have hh : points hWin = (hWin : Set ℂ) := rfl
    have hd : points dWin = (dWin : Set ℂ) := rfl
    rwa [hh, hd] at ho
  have hreg_ha := N25_2.regular_apply hloc_ha (P φ)
  have hreg_wm := N25_2.regular_apply hloc_wm (asTest hWin φ)
  have hreg_sh := N25_2.regular_apply hloc_sh (asTest hWin φ)
  have hd_eq : distPullback ho (x.2 - regular dWin (o.a.harmonic q C)) (asTest hWin φ) =
      x.2 (P φ) - regular dWin (o.a.harmonic q C) (P φ) := by
    rw [distPullback_apply (hφ := ho), ContinuousLinearMap.sub_apply, hψ_eq]
  rw [show (distPullback ho (x.2 - regular dWin (o.a.harmonic q C)) (asTest hWin (⇑φ : ℂ → ℝ))) =
      x.2 (P φ) - regular dWin (o.a.harmonic q C) (P φ) from hd_eq, hreg_ha, hreg_wm, hreg_sh, ← hψ_eq]
  have hint_push := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest ho' (asTest hWin φ) (o.a.harmonic q C)
  rw [hint_push]
  have hi1 : Integrable (fun z => o.a.harmonic q C (o.f z) * (asTest hWin φ) z) := by
    have hcont : ContinuousOn (fun z => o.a.harmonic q C (o.f z)) (points hWin) := by
      intro z hzH
      have hfzD : o.f z ∈ D := interior_subset (ho.2.mapsTo hzH)
      exact (N21_1.harmonic_harmonic o.a q C (o.f z) hfzD).1.continuousAt.continuousWithinAt.comp
        (ho.1.continuousOn z hzH) (fun _ hw => interior_subset (ho.2.mapsTo hw))
    exact N4_1.integrable_mul_test_locW (hcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet) _
  have hi2 : Integrable (fun z => o.word.mean q z * (asTest hWin φ) z) :=
    N4_1.integrable_mul_test_locW hloc_wm _
  have hi3 : Integrable (fun z => openingShift o q b z * (asTest hWin φ) z) :=
    N4_1.integrable_mul_test_locW hloc_sh _
  have hcomb : -(∫ z, o.a.harmonic q C (o.f z) * (asTest hWin φ) z) +
      (∫ z, o.word.mean q z * (asTest hWin φ) z) +
      (∫ z, openingShift o q b z * (asTest hWin φ) z) =
      ∫ z, (o.correction q b z - o.calibration q b C) * φ z := by
    have hneg : -(∫ z, o.a.harmonic q C (o.f z) * (asTest hWin φ) z) =
        ∫ z, -(o.a.harmonic q C (o.f z) * (asTest hWin φ) z) := (integral_neg _).symm
    rw [hneg,
      ← integral_add (f := fun z => -(o.a.harmonic q C (o.f z) * (asTest hWin φ) z)) hi1.neg hi2,
      ← integral_add (f := fun z => -(o.a.harmonic q C (o.f z) * (asTest hWin φ) z) +
        o.word.mean q z * (asTest hWin φ) z) (hi1.neg.add hi2) hi3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hφz : (asTest hWin φ) z = φ z := N4_7.asTest_apply h2R_sub φ z
    by_cases h0 : φ z = 0
    · simp [hφz, h0]
    · have hz2 : z ∈ points (hCap (2 * o.R)) := φ.tsupport_subset (subset_tsupport _ h0)
      have hz3 : z ∈ points (hCap (3 * o.R)) := h2R_sub3 hz2
      have hsh := openingShift_eq_targetDiff_on_hCap hR q b hz2
      have htd := initial_diff_eq_targetDiff (b := b) (C := C) hq hv hz3
      dsimp only
      rw [hφz, hsh, ← htd]
      ring
  linarith

/-! ### Measurability of `{x | K ⊆ x.1.dom (τ x.1)}` in `readSigma J recd` -/

private def ratBallUnion (S : Finset ((ℚ × ℚ) × ℚ)) : Set ℂ :=
  ⋃ p ∈ S, Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ)

private theorem isOpen_ratBallUnion (S : Finset ((ℚ × ℚ) × ℚ)) : IsOpen (ratBallUnion S) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

private theorem isCompact_closure_ratBallUnion (S : Finset ((ℚ × ℚ) × ℚ)) :
    IsCompact (closure (ratBallUnion S)) := by
  have hsub : ratBallUnion S ⊆ ⋃ p ∈ S, Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) :=
    iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  have hcomp : IsCompact (⋃ p ∈ S, Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ)) :=
    S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)

/-- On a connected open set `V ⊆ D` containing `0`, any compact `K ⊆ V` is contained in a finite
union `U` of rational open balls with `0 ∈ U`, `closure U ⊆ V`, and `IsPreconnected U`. -/
private theorem exists_ratBallUnion_of_compact_subset {V K : Set ℂ} (hV : IsOpen V)
    (hVconn : IsPreconnected V) (h0V : (0 : ℂ) ∈ V) (hKcomp : IsCompact K) (hKV : K ⊆ V) :
    ∃ S : Finset ((ℚ × ℚ) × ℚ),
      K ⊆ ratBallUnion S ∧ (0 : ℂ) ∈ ratBallUnion S ∧
      closure (ratBallUnion S) ⊆ V ∧ IsPreconnected (ratBallUnion S) := by
  -- Every point `z ∈ V` has a rational open ball `B(c, r)` with `z ∈ B(c, r)` and `closure B(c, r) ⊆ V`.
  have hball : ∀ z ∈ V, ∃ p : (ℚ × ℚ) × ℚ,
      z ∈ Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ∧
      Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ⊆ V := by
    intro z hzV
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hV z hzV
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show 3 * δ / 8 < δ / 2 by linarith)
    refine ⟨((qx, qy), r), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hre : |z.re - (qx : ℝ)| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have him : |z.im - (qy : ℝ)| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h1 : ‖z - ((qx : ℝ) + (qy : ℝ) * I)‖ ≤ |z.re - (qx : ℝ)| + |z.im - (qy : ℝ)| := by
        have := Complex.norm_le_abs_re_add_abs_im (z - ((qx : ℝ) + (qy : ℝ) * I))
        simpa using this
      linarith
    · intro w hw
      apply hδsub
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm]
      have hre : |(qx : ℝ) - z.re| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have him : |(qy : ℝ) - z.im| < δ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h1 : ‖((qx : ℝ) + (qy : ℝ) * I) - z‖ ≤ |(qx : ℝ) - z.re| + |(qy : ℝ) - z.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - z)
        simpa using this
      calc ‖w - z‖ = ‖(w - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - z)‖ := by ring_nf
        _ ≤ ‖w - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - z‖ := norm_add_le _ _
        _ < δ := by linarith
  -- Consider the set `W ⊆ V` of points reachable from `0` by a finite preconnected rational ball union inside `V`.
  let Good (S : Finset ((ℚ × ℚ) × ℚ)) : Prop :=
    (0 : ℂ) ∈ ratBallUnion S ∧ closure (ratBallUnion S) ⊆ V ∧ IsPreconnected (ratBallUnion S)
  let W : Set ℂ := {z ∈ V | ∃ S : Finset ((ℚ × ℚ) × ℚ), Good S ∧ z ∈ ratBallUnion S}
  have h0W : (0 : ℂ) ∈ W := by
    obtain ⟨p, hp0, hpV⟩ := hball 0 h0V
    refine ⟨h0V, {p}, ⟨by simpa [ratBallUnion] using hp0, ?_, ?_⟩, by simpa [ratBallUnion] using hp0⟩
    · simp only [ratBallUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hpV
    · simp only [ratBallUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact (convex_ball _ _).isPreconnected
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzV, S, hGS, hzS⟩
    refine ⟨ratBallUnion S, fun w hw => ⟨hGS.2.1 (subset_closure hw), S, hGS, hw⟩,
      isOpen_ratBallUnion S, hzS⟩
  have hW_closed_in_V : ∀ z ∈ V, z ∉ W → ∃ U, IsOpen U ∧ z ∈ U ∧ Disjoint U W := by
    intro z hzV hznotW
    obtain ⟨p, hpz, hpV⟩ := hball z hzV
    refine ⟨Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ), Metric.isOpen_ball, hpz, ?_⟩
    rw [Set.disjoint_left]
    rintro w hwp ⟨_, S, hGS, hwS⟩
    apply hznotW
    refine ⟨hzV, insert p S, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [ratBallUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact Or.inr hGS.1
    · simp only [ratBallUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left, closure_union]
      exact union_subset ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hpV)
        hGS.2.1
    · simp only [ratBallUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact (convex_ball _ _).isPreconnected.union w hwp hwS hGS.2.2
    · simp only [ratBallUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact Or.inl hpz
  -- Since `V` is preconnected and `0 ∈ W ⊆ V`, `W = V`!
  have hWV : V ⊆ W := by
    by_contra hnot
    let W' := V \ W
    have hW'_open : IsOpen W' := by
      rw [isOpen_iff_forall_mem_open]
      rintro z ⟨hzV, hznotW⟩
      obtain ⟨U, hUo, hzU, hUdisj⟩ := hW_closed_in_V z hzV hznotW
      exact ⟨V ∩ U, fun w ⟨hwV, hwU⟩ => ⟨hwV, fun hwW => Set.disjoint_left.1 hUdisj hwU hwW⟩,
        hV.inter hUo, ⟨hzV, hzU⟩⟩
    have hsub : V ⊆ W ∪ W' := fun z hz => by by_cases h : z ∈ W <;> simp [W', h, hz]
    have h1 : (V ∩ W).Nonempty := ⟨0, h0V, h0W⟩
    have h2 : (V ∩ W').Nonempty := by
      obtain ⟨z, hzV, hznW⟩ := not_subset.1 hnot
      exact ⟨z, hzV, hzV, hznW⟩
    obtain ⟨z, _, hzW, hzW'⟩ := hVconn W W' hW_open hW'_open hsub h1 h2
    exact hzW'.2 hzW
  -- Cover compact `K ∪ {0} ⊆ V = W` by finitely many `ratBallUnion (S_z)` and take their union!
  have hcov : K ⊆ ⋃ (S : {S : Finset ((ℚ × ℚ) × ℚ) // Good S}), ratBallUnion S.1 := by
    intro z hzK
    obtain ⟨_, S, hGS, hzS⟩ := hWV (hKV hzK)
    exact mem_iUnion.2 ⟨⟨S, hGS⟩, hzS⟩
  obtain ⟨F, hFK⟩ := hKcomp.elim_finite_subcover (fun S : {S : Finset ((ℚ × ℚ) × ℚ) // Good S} =>
    ratBallUnion S.1) (fun S => isOpen_ratBallUnion S.1) hcov
  obtain ⟨_, S0, hGS0, -⟩ := h0W
  let Stot : Finset ((ℚ × ℚ) × ℚ) := S0 ∪ F.biUnion (fun S => S.1)
  have hU_eq : ratBallUnion Stot = ratBallUnion S0 ∪ ⋃ S ∈ F, ratBallUnion S.1 := by
    ext w
    simp only [ratBallUnion, Stot, Finset.mem_union, Finset.mem_biUnion, mem_union, mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨p, hp0 | ⟨S, hSF, hpS⟩, hwp⟩
      · exact Or.inl ⟨p, hp0, hwp⟩
      · exact Or.inr ⟨S, hSF, p, hpS, hwp⟩
    · rintro (⟨p, hp0, hwp⟩ | ⟨S, hSF, p, hpS, hwp⟩)
      · exact ⟨p, Or.inl hp0, hwp⟩
      · exact ⟨p, Or.inr ⟨S, hSF, hpS⟩, hwp⟩
  refine ⟨Stot, ?_, ?_, ?_, ?_⟩
  · exact hFK.trans (by rw [hU_eq]; exact subset_union_right)
  · rw [hU_eq]; exact Or.inl hGS0.1
  · rw [hU_eq, closure_union]
    refine union_subset hGS0.2.1 ?_
    have hcl_fin : closure (⋃ S ∈ F, ratBallUnion S.1) = ⋃ S ∈ F, closure (ratBallUnion S.1) :=
      F.closure_biUnion _
    rw [hcl_fin]
    exact iUnion₂_subset fun S _ => S.2.2.1
  · rw [hU_eq]
    have h := isPreconnected_sUnion (0 : ℂ)
      (insert (ratBallUnion S0) ((fun S : {S : Finset ((ℚ × ℚ) × ℚ) // Good S} => ratBallUnion S.1) '' (F : Set _)))
      (by rintro _ (rfl | ⟨S, _, rfl⟩); exact hGS0.1; exact S.2.1)
      (by rintro _ (rfl | ⟨S, _, rfl⟩); exact hGS0.2.2; exact S.2.2.2)
    convert h using 1
    ext w
    simp [mem_sUnion, mem_iUnion]

private theorem tipM_stop_eq {r : Radial} (hval : r.valid) (hlife : r.life = ⊤)
    (hWc : Continuous r.W) {t q : ℝ≥0} (hqt : q ≤ t) :
    N20_1T.tipM q (fun s => r.W (min t s)) = r.tip q := by
  let W' : Angle := fun s => r.W (min t s)
  have hW'c : Continuous W' := hWc.comp (continuous_const.min continuous_id)
  have hagree : ∀ u ∈ Icc (0 : ℝ) (q : ℝ), W' u.toNNReal = r.W u.toNNReal := fun u hu => by
    dsimp only [W']
    have hle : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hqt
    rw [min_eq_right hle]
  have hsol_iff : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W' q z y ↔ DiskSol r.W q z y := fun z y => by
    unfold DiskSol
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩⟩
    · have := h3 u hu; rwa [hagree u hu] at this
    · have := h3 u hu; rwa [← hagree u hu] at this
  have hdom_eq : radialDomain W' q = radialDomain r.W q := by
    ext z; simp only [radialDomain, hsol_iff]
  have hg_eq : radialMap W' q = radialMap r.W q := by
    funext z; unfold radialMap
    exact congrArg (fun p => Classical.epsilon p |> fun y => y q) (funext fun y => propext (hsol_iff z y))
  have hinv_eq : radialInv W' q = radialInv r.W q := by
    funext w; unfold radialInv; simp_rw [hdom_eq, hg_eq]
  have htip_eq : radialTip W' q = r.tip q := by
    unfold Radial.tip radialTip; rw [hinv_eq, show W' q = r.W q from by dsimp [W']; rw [min_eq_right hqt]]
  have hgen' : diskGenerated W' q := by
    have hgen := hval.2 q (by simp [hlife])
    unfold diskGenerated at hgen ⊢
    rw [hinv_eq, hg_eq, hdom_eq]
    have htr : radialTip W' '' Icc 0 q = r.tip '' Icc 0 q := by
      ext y; constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩
      · have hagree_s : ∀ u ∈ Icc (0 : ℝ) (s : ℝ), W' u.toNNReal = r.W u.toNNReal := fun u hu =>
          hagree u ⟨hu.1, hu.2.trans (NNReal.coe_le_coe.2 hs.2)⟩
        have hsol_s : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W' s z y ↔ DiskSol r.W s z y := fun z y => by
          unfold DiskSol
          refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩⟩
          · have := h3 u hu; rwa [hagree_s u hu] at this
          · have := h3 u hu; rwa [← hagree_s u hu] at this
        have hdom_s : radialDomain W' s = radialDomain r.W s := by ext z; simp only [radialDomain, hsol_s]
        have hg_s : radialMap W' s = radialMap r.W s := by
          funext z; unfold radialMap
          exact congrArg (fun p => Classical.epsilon p |> fun y => y s) (funext fun y => propext (hsol_s z y))
        have hinv_s : radialInv W' s = radialInv r.W s := by funext w; unfold radialInv; simp_rw [hdom_s, hg_s]
        unfold Radial.tip radialTip; rw [hinv_s, show W' s = r.W s from by dsimp [W']; rw [min_eq_right (hs.2.trans hqt)]]
      · have hagree_s : ∀ u ∈ Icc (0 : ℝ) (s : ℝ), W' u.toNNReal = r.W u.toNNReal := fun u hu =>
          hagree u ⟨hu.1, hu.2.trans (NNReal.coe_le_coe.2 hs.2)⟩
        have hsol_s : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W' s z y ↔ DiskSol r.W s z y := fun z y => by
          unfold DiskSol
          refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u hu => ?_⟩⟩
          · have := h3 u hu; rwa [hagree_s u hu] at this
          · have := h3 u hu; rwa [← hagree_s u hu] at this
        have hdom_s : radialDomain W' s = radialDomain r.W s := by ext z; simp only [radialDomain, hsol_s]
        have hg_s : radialMap W' s = radialMap r.W s := by
          funext z; unfold radialMap
          exact congrArg (fun p => Classical.epsilon p |> fun y => y s) (funext fun y => propext (hsol_s z y))
        have hinv_s : radialInv W' s = radialInv r.W s := by funext w; unfold radialInv; simp_rw [hdom_s, hg_s]
        unfold Radial.tip radialTip; rw [hinv_s, show W' s = r.W s from by dsimp [W']; rw [min_eq_right (hs.2.trans hqt)]]
    rwa [htr]
  rw [N20_1T.tipM_eq hW'c hgen', htip_eq]

private def stopAngle (τ_m : Radial → ℝ≥0) (r : Radial) : Angle :=
  if Continuous r.W ∧ ∀ i, Continuous (r.V i) then
    fun s : ℝ≥0 => r.W (min (τ_m r) s)
  else 0

private theorem measurable_stopAngle {τ_m : Radial → ℝ≥0} (hτm : Measurable τ_m) :
    Measurable (stopAngle τ_m) := by
  rw [measurable_pi_iff]
  intro s
  have hcont_m : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
    measurable_snd.snd.snd.comp (comap_measurable _)
  have hcont_set : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have heq : {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} =
        (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
      ext r; simp
    rw [heq]
    exact hcont_m (MeasurableSet.singleton true)
  -- Dyadic step approximations to `r ↦ if r ∈ contSet then r.W (min (τ_m r) s) else 0`
  let fn : ℕ → Radial → ℝ := fun n r =>
    if Continuous r.W ∧ ∀ i, Continuous (r.V i) then
      r.W ((((Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n))
    else 0
  have hfn_m : ∀ n, Measurable (fn n) := by
    intro n
    have hfloor_m : Measurable fun r : Radial => Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) :=
      Nat.measurable_floor.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp
        (hτm.min measurable_const)))
    have hW_eval : ∀ k : ℕ, Measurable fun r : Radial => r.W (((k : ℝ≥0) / (2 : ℝ≥0) ^ n)) := fun k =>
      (measurable_pi_apply _).comp (measurable_fst.comp (comap_measurable _))
    refine Measurable.ite hcont_set ?_ measurable_const
    intro U hU
    have heq : (fun r : Radial =>
        r.W (((Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) ⁻¹' U =
        ⋃ k : ℕ, {r : Radial | Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) = k} ∩
          (fun r : Radial => r.W (((k : ℝ≥0) / (2 : ℝ≥0) ^ n))) ⁻¹' U := by
      ext r; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (hfloor_m (MeasurableSet.singleton k)).inter (hW_eval k hU)
  have hlim : ∀ r : Radial, Tendsto (fun n => fn n r) atTop (𝓝 (stopAngle τ_m r s)) := by
    intro r
    by_cases hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)
    · simp only [fn, stopAngle, if_pos hc]
      have ht : Tendsto (fun n : ℕ =>
          (((Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n))
          atTop (𝓝 (min (τ_m r) s)) := by
        rw [← NNReal.tendsto_coe]
        have hbd : ∀ n : ℕ,
            |((((Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) -
              (min (τ_m r) s : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
          intro n
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hx0 : 0 ≤ (2 : ℝ) ^ n * (min (τ_m r) s : ℝ) := by positivity
          have hfl1 : (Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℝ) ≤
              (2 : ℝ) ^ n * (min (τ_m r) s : ℝ) := Nat.floor_le hx0
          have hfl2 : (2 : ℝ) ^ n * (min (τ_m r) s : ℝ) <
              (Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, one_div, inv_pow,
            abs_le]
          constructor
          · rw [le_sub_iff_add_le, div_eq_mul_inv]
            have : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ) - 1) ≤
                ((2 : ℝ) ^ n)⁻¹ * (Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 h2pos.le)
            have he : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ) - 1) =
                (min (τ_m r) s : ℝ) - ((2 : ℝ) ^ n)⁻¹ := by field_simp [h2pos.ne']
            linarith
          · have : (Nat.floor ((2 : ℝ) ^ n * (min (τ_m r) s : ℝ)) : ℝ) / (2 : ℝ) ^ n ≤
                (min (τ_m r) s : ℝ) := by
              rw [div_le_iff₀ h2pos]; linarith
            linarith [inv_nonneg.2 h2pos.le]
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
        rw [Real.dist_eq]
        exact (hbd n).trans_lt hn
      exact (hc.1.tendsto _).comp ht
    · simp only [fn, stopAngle, if_neg hc]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.2 hlim)

/-- For any compact `K ⊆ D` and `RecordStop τ` on a `DiskSurvival` coupling `J`, the event
`{x | K ⊆ x.1.dom (τ x.1)}` agrees `J`-a.e. with a `readSigma J recd`-measurable set! -/
theorem exists_readSigma_subset_dom {q b C : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) {J : Measure DiskPair} (hDS : DiskSurvival q b C a J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    {K : Set ℂ} (hKcomp : IsCompact K) (hKD : K ⊆ D) :
    let recd := fun x : DiskPair => x.1.record a (τ x.1)
    ∃ E : Set DiskPair, MeasurableSet[readSigma J recd] E ∧
      E =ᵐ[J] {x : DiskPair | K ⊆ x.1.dom (τ x.1)} := by
  intro recd
  haveI : IsProbabilityMeasure J := hDS.1
  -- Borel set `SK ⊆ ℝ≥0 × Angle` encoding `K ⊆ r.dom t` via preconnected rational ball unions
  let GoodS (S : Finset ((ℚ × ℚ) × ℚ)) : Prop :=
    K ⊆ ratBallUnion S ∧ (0 : ℂ) ∈ ratBallUnion S ∧
    closure (ratBallUnion S) ⊆ D ∧ IsPreconnected (ratBallUnion S)
  let SK : Set (ℝ≥0 × Angle) :=
    ⋃ (S : Finset ((ℚ × ℚ) × ℚ)) (_ : GoodS S), ⋃ m : ℕ, ⋂ (r : ℚ) (_ : 0 ≤ r),
      {p : ℝ≥0 × Angle | (p.1 : ℝ) < (r : ℝ) ∨
        1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM (r : ℝ).toNNReal p.2) (closure (ratBallUnion S))}
  have hSK_meas : MeasurableSet SK := by
    refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun m => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
    have h1 : MeasurableSet {p : ℝ≥0 × Angle | (p.1 : ℝ) < (r : ℝ)} :=
      measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : ℝ≥0 × Angle |
        1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM (r : ℝ).toNNReal p.2) (closure (ratBallUnion S))} :=
      measurableSet_le measurable_const
        ((Metric.continuous_infDist_pt _).measurable.comp ((N20_1T.measurable_tipM _).comp measurable_snd))
    exact h1.union h2
  -- Take measurable version `τ_m` of `τ`
  let τ_m : Radial → ℝ≥0 := hτ.1.mk τ
  have hτm : Measurable τ_m := hτ.1.measurable_mk
  have hτ_ae : ∀ᵐ x ∂J, τ_m x.1 = τ x.1 := ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk.symm
  let E : Set DiskPair := {x : DiskPair | (τ_m x.1, stopAngle τ_m x.1) ∈ SK}
  have hE_meas : MeasurableSet E :=
    ((hτm.comp measurable_fst).prodMk ((measurable_stopAngle hτm).comp measurable_fst)) hSK_meas
  -- Show `x.1.valid`, `x.1.life = ⊤`, and `Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)` hold `J`-a.e.
  have hae_valid : ∀ᵐ x ∂J, x.1.valid := by
    have h1 := (N21_1Pair.ae_radial_valid_all (μ := b / Real.sqrt q) hq ha).mono fun _ h => h.1
    rw [← hDS.2.1.1] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hae_cont : ∀ᵐ x ∂J, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    obtain ⟨e, F, X, B, hSDE, hlaw⟩ :=
      Classical.epsilon_spec (N21_1Pair.existsUnique_radialLaw_all (μ := b / Real.sqrt q) hq ha).exists
    have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
      unfold radial
      rw [← hlaw.2]
      exact (ae_map_iff hlaw.1 (by
        have hm : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
          measurable_snd.snd.snd.comp (comap_measurable _)
        have : {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} =
            (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
          ext r; simp
        rw [this]; exact hm (MeasurableSet.singleton true))).2
        (hSDE.2.2.2.2.mono fun ω hω => ⟨hω.1.1, hω.1.2.1⟩)
    rw [← hDS.2.1.1] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- Show `Known J (observed recd) E` using the exact `recd`-preimage of `SK`!
  have hE_known : Known J (observed recd) E := by
    let Srec : Set (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) :=
      {z | (z.1, z.2.1.1) ∈ SK}
    have hSrec_m : MeasurableSet Srec :=
      (measurable_fst.prodMk measurable_snd.fst.fst) hSK_meas
    refine ⟨recd ⁻¹' Srec, ⟨Srec, hSrec_m, rfl⟩, ?_⟩
    filter_upwards [hτ_ae, hae_cont] with x hτx hcx
    simp only [E, Srec, mem_setOf_eq, mem_preimage, recd, Radial.record, Radial.past,
      stopAngle, if_pos hcx, hτx]
  -- Show `E =ᵐ[J] {x | K ⊆ x.1.dom (τ x.1)}`!
  have hE_ae : E =ᵐ[J] {x : DiskPair | K ⊆ x.1.dom (τ x.1)} := by
    filter_upwards [hτ_ae, hae_valid, hDS.2.2.1, hae_cont] with x hτx hval hlife hcx
    simp only [eq_iff_iff, E, mem_setOf_eq, stopAngle, if_pos hcx, hτx]
    set t := τ x.1
    have hgen := hval.2 t (by simp [hlife])
    have htip_cont : Continuous x.1.tip := by
      refine continuousOn_univ.1 ?_
      have : {s : ℝ≥0 | (s : ℝ≥0∞) < x.1.life} = univ := by ext s; simp [hlife]
      rw [← this]; exact hval.1
    constructor
    · intro hSK
      simp only [SK, mem_iUnion, mem_iInter, mem_setOf_eq] at hSK
      obtain ⟨S, hGS, m, hm⟩ := hSK
      -- Show `ratBallUnion S ⊆ D \ x.1.tip '' Icc 0 t`, hence `⊆ x.1.dom t`!
      have hsub : ratBallUnion S ⊆ D \ x.1.tip '' Icc 0 t := by
        refine fun w hw => ⟨hGS.2.2.1 (subset_closure hw), ?_⟩
        rintro ⟨s, hs, rfl⟩
        -- By density of `ℚ ∩ [0, t]` and continuity of `x.1.tip`, `infDist (x.1.tip s) (closure (ratBallUnion S)) ≥ 1/(m+1)`
        have hinf : 1 / ((m : ℝ) + 1) ≤ Metric.infDist (x.1.tip s) (closure (ratBallUnion S)) := by
          rcases eq_or_lt_of_le hs.1 with h0 | hpos
          · have hq := hm 0 le_rfl
            rw [Rat.cast_zero] at hq
            have hnotlt : ¬ (t : ℝ) < 0 := not_lt.2 t.2
            have hge := hq.resolve_left hnotlt
            have htip0 := tipM_stop_eq hval hlife hcx.1 (bot_le : (0 : ℝ≥0) ≤ t)
            have hge' : 1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM 0 fun s => x.1.W (min t s)) (closure (ratBallUnion S)) := by
              simpa [one_div] using hge
            change N20_1T.tipM 0 (fun s => x.1.W (min t s)) = x.1.tip 0 at htip0
            rw [htip0] at hge'
            have hs0 : s = 0 := h0.symm
            rwa [hs0]
          · by_contra hlt
            push_neg at hlt
            have hopen : IsOpen {u : ℝ≥0 | Metric.infDist (x.1.tip u) (closure (ratBallUnion S)) < 1 / ((m : ℝ) + 1)} :=
              isOpen_lt ((Metric.continuous_infDist_pt _).comp htip_cont) continuous_const
            obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hopen s hlt
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ / 2) < (s : ℝ) by
              exact max_lt (NNReal.coe_pos.2 hpos) (by linarith))
            have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 ((s : ℝ) - δ / 2)).trans hq1.le
            have hqt : (q : ℝ) ≤ (t : ℝ) := hq2.le.trans (NNReal.coe_le_coe.2 hs.2)
            have hq_nn : (q : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hqt
            have hge := (hm q hq0).resolve_left (not_lt.2 hqt)
            rw [tipM_stop_eq hval hlife hcx.1 hq_nn] at hge
            have hdist : dist ((q : ℝ).toNNReal) s < δ := by
              rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast hq0), abs_lt]
              have hmax := le_max_right (0 : ℝ) ((s : ℝ) - δ / 2)
              constructor <;> linarith
            exact not_lt.2 hge (hδsub hdist)
        have hzero : Metric.infDist (x.1.tip s) (closure (ratBallUnion S)) = 0 :=
          Metric.infDist_zero_of_mem (subset_closure hw)
        rw [hzero] at hinf
        exact not_lt.2 hinf (by positivity)
      have hdom : ratBallUnion S ⊆ x.1.dom t := by
        change ratBallUnion S ⊆ radialDomain x.1.W t
        rw [hgen.2.2.2.2.2]
        exact hGS.2.2.2.subset_connectedComponentIn hGS.2.1 hsub
      exact hGS.1.trans hdom
    · intro hKdom
      have hdom_open : IsOpen (x.1.dom t) := by
        change IsOpen (radialDomain x.1.W t)
        rw [hgen.2.2.2.2.2]
        have htr_closed : IsClosed (x.1.tip '' Icc 0 t) :=
          (isCompact_Icc.image htip_cont).isClosed
        exact (Metric.isOpen_ball.sdiff htr_closed).connectedComponentIn
      have hdom_conn : IsPreconnected (x.1.dom t) := by
        change IsPreconnected (radialDomain x.1.W t)
        rw [hgen.2.2.2.2.2]
        exact isPreconnected_connectedComponentIn
      have h0dom : (0 : ℂ) ∈ x.1.dom t := by
        change (0 : ℂ) ∈ radialDomain x.1.W t
        rw [hgen.2.2.2.2.2]
        have h0_in : (0 : ℂ) ∈ D \ x.1.tip '' Icc 0 t := by
          have := hgen.2.2.2.2.2
          have h0d : (0 : ℂ) ∈ x.1.dom t := by
            have hW := (hcx.1.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (t : ℝ))
            exact RadGen.zero_mem_radialDomain hW
          change (0 : ℂ) ∈ radialDomain x.1.W t at h0d
          rw [this] at h0d
          exact connectedComponentIn_subset _ _ h0d
        exact mem_connectedComponentIn h0_in
      obtain ⟨S, hKS, h0S, hclS, hconnS⟩ :=
        exists_ratBallUnion_of_compact_subset hdom_open hdom_conn h0dom hKcomp hKdom
      have hclD : closure (ratBallUnion S) ⊆ D := hclS.trans fun z hz => RadSew.radialDomain_subset_D hz
      have hcl_disj : Disjoint (closure (ratBallUnion S)) (x.1.tip '' Icc 0 t) := by
        rw [Set.disjoint_left]
        intro z hzS hztr
        have hzdom := hclS hzS
        change z ∈ radialDomain x.1.W t at hzdom
        rw [hgen.2.2.2.2.2] at hzdom
        exact (connectedComponentIn_subset _ _ hzdom).2 hztr
      have hne_cl : (closure (ratBallUnion S)).Nonempty := ⟨0, subset_closure h0S⟩
      have hmin_pos : ∃ m : ℕ, ∀ s ∈ Icc (0 : ℝ≥0) t,
          1 / ((m : ℝ) + 1) ≤ Metric.infDist (x.1.tip s) (closure (ratBallUnion S)) := by
        obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (bot_le : (0 : ℝ≥0) ≤ t))
          ((Metric.continuous_infDist_pt (closure (ratBallUnion S))).comp htip_cont).continuousOn
        have hpos : 0 < Metric.infDist (x.1.tip s0) (closure (ratBallUnion S)) := by
          rw [← isClosed_closure.notMem_iff_infDist_pos hne_cl]
          exact fun hmem => Set.disjoint_left.1 hcl_disj hmem ⟨s0, hs0, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact ⟨m, fun s hs => hm.le.trans (hmin hs)⟩
      obtain ⟨m, hm⟩ := hmin_pos
      simp only [SK, mem_iUnion, mem_iInter, mem_setOf_eq]
      refine ⟨S, ⟨hKS, h0S, hclD, hconnS⟩, m, fun r hr0 => ?_⟩
      by_cases hrt : (t : ℝ) < (r : ℝ)
      · exact Or.inl hrt
      · right
        have hle : (r : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (not_lt.1 hrt)
        rw [tipM_stop_eq hval hlife hcx.1 hle]
        exact hm _ ⟨bot_le, hle⟩
  exact ⟨E, MeasurableSpace.measurableSet_generateFrom ⟨hE_meas, hE_known⟩, hE_ae⟩

/-- The same pulled-back centered field with any specified Dirichlet shift. -/
def tiltedFieldOfShift (o : Opening) (q C : ℝ) (uShift : ℂ → ℝ)
    (hz : 0 < o.z.im) (x : DiskPair) : HField :=
  pulledCentered o q C hz x + regular hWin (o.word.mean q) + regular hWin uShift

theorem measurable_tiltedFieldOfShift (o : Opening) (q C : ℝ) (uShift : ℂ → ℝ)
    (hz : 0 < o.z.im) : Measurable (tiltedFieldOfShift o q C uShift hz) :=
  (N25_2.measurable_add_fld _).comp ((N25_2.measurable_add_fld _).comp
    (measurable_pulledCentered o q C hz))

set_option maxHeartbeats 800000 in
/-- Equivalent whole-field tilt for an arbitrary approximable Dirichlet shift. -/
theorem exists_tilted_measure_of_shift {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J)
    (uShift : ℂ → ℝ) (vShift : ℕ → HTest)
    (hShiftLoc : LocallyIntegrableOn uShift (points hWin))
    (hShiftSpec : (∃ v : ℝ, Tendsto (fun n => energy QuantumZipper.H (vShift n)) atTop (𝓝 v)) ∧
      Tendsto (fun p : ℕ × ℕ => energy QuantumZipper.H (fun z => vShift p.1 z - vShift p.2 z)) atTop (𝓝 0) ∧
      (∀ φ : HTest, Tendsto (fun n => ∫ z, vShift n z * φ z) atTop (𝓝 (∫ z, uShift z * φ z))) ∧
      (∀ φ : HTest, Tendsto (fun n => dirPair QuantumZipper.H (vShift n) φ) atTop
        (𝓝 (∫ z, uShift z * dirTest φ z)))) :
    let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    let H_ℍ := pulledCentered o q C hz_pos
    let h' := tiltedFieldOfShift o q C uShift hz_pos
    ∃ Q : Measure DiskPair,
      IsProbabilityMeasure Q ∧ Equivalent Q J ∧ Q.map h' = o.word.field q ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ →
        let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
        let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
        ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A ∧
        ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
          condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y (dirTest η))) x =
            charGaussian (-∫ z, uShift z * dirTest η z) (energy QuantumZipper.H η) := by
  intro hz_pos H_ℍ h'
  haveI : IsProbabilityMeasure J := hDS.1
  have ho := opening_full_disk o hz_pos
  have hadmH : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hadmD : ZBAdmissible dWin := LQGMetric.zbAdmissible_of_isBounded (by
    change Bornology.IsBounded (interior (Metric.ball (0 : ℂ) 1))
    rw [Metric.isOpen_ball.interior_eq]; exact Metric.isBounded_ball)
  have hloc_ha : LocallyIntegrableOn (o.a.harmonic q C) (points dWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hzD => (N21_1.harmonic_harmonic o.a q C z (by rwa [show points dWin = D from Metric.isOpen_ball.interior_eq] at hzD)).1.continuousAt.continuousWithinAt)
      dWin.isOpen.measurableSet
  -- Show `H_ℍ` is a `IsZeroBoundaryGFF hWin H_ℍ J`!
  have hH_meas : Measurable H_ℍ := measurable_pulledCentered o q C hz_pos
  have hH_gff : IsZeroBoundaryGFF hWin H_ℍ J := by
    have hlaw_snd : J.map Prod.snd = gffLaw dWin (o.a.harmonic q C) := hDS.2.1.2
    have hcent_disk : IsZeroBoundaryGFF dWin (fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) J := by
      refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq
        (N25_2.isZeroBoundaryGFF_gffLaw hadmD hloc_ha)
        ((N25_2.measurable_sub_fld _).comp measurable_snd) ?_
      rw [show (fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) =
          (fun T : Fld dWin => T - regular dWin (o.a.harmonic q C)) ∘ Prod.snd from rfl,
        ← Measure.map_map (N25_2.measurable_sub_fld _) measurable_snd, hlaw_snd]
    exact isZeroBoundaryGFF_distPullback ho hcent_disk
  -- Push forward to `μ := J.map H_ℍ` on `HField` so the density `d : HField → ℝ` lives on `HField`
  let μ : Measure HField := J.map H_ℍ
  haveI : IsProbabilityMeasure μ := inferInstance
  have hμ_gff : IsZeroBoundaryGFF hWin id μ :=
    InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hH_gff measurable_id Measure.map_id
  let f : ℕ → MarkovZB.zsSub (hWin : Set ℂ) := fun n => ⟨vShift n, (vShift n).contDiff, (vShift n).hasCompactSupport, (vShift n).tsupport_subset⟩
  let X_H : HTest → HField → ℝ := fun φ h => h φ
  let σ : ℕ → HTest →₀ ℝ := fun n => -MQ.cmSigma (f n)
  let c : HTest → ℝ := fun φ => -(∫ z, uShift z * φ z)
  have hXH := hμ_gff.process
  obtain ⟨⟨v, hv_lim⟩, hw_lim, hpair_lim, hdp_lim⟩ := hShiftSpec
  have hv' : Tendsto (fun n => QuantumZipper.CameronMartin.covNorm X_H μ (σ n)) atTop (𝓝 v) := by
    have e : ∀ n, QuantumZipper.CameronMartin.covNorm X_H μ (σ n) =
        energy QuantumZipper.H (vShift n) := fun n => by
      change QuantumZipper.CameronMartin.covNorm (fun φ ω => (id ω) φ) μ (-MQ.cmSigma (f n)) = _
      rw [covNorm_neg hXH.gaussian, MQ.covNorm_cmSigma hadmH hXH (f n)]; rfl
    simpa only [e] using hv_lim
  have hw' : Tendsto (fun p : ℕ × ℕ =>
      QuantumZipper.CameronMartin.covNorm X_H μ (σ p.1 - σ p.2)) atTop (𝓝 0) := by
    have e : ∀ p : ℕ × ℕ, QuantumZipper.CameronMartin.covNorm X_H μ (σ p.1 - σ p.2) =
        energy QuantumZipper.H (fun z => vShift p.1 z -
          vShift p.2 z) := fun p => by
      have hsub : σ p.1 - σ p.2 = -(MQ.cmSigma (f p.1) - MQ.cmSigma (f p.2)) := by
        dsimp only [σ]; abel
      change QuantumZipper.CameronMartin.covNorm (fun φ ω => (id ω) φ) μ (σ p.1 - σ p.2) = _
      rw [hsub, covNorm_neg hXH.gaussian, covNorm_cmSigma_sub hadmH hμ_gff (f p.1) (f p.2)]; rfl
    simpa only [e] using hw_lim
  have hc' : ∀ φ : HTest, Tendsto (fun n => QuantumZipper.CameronMartin.covShift X_H μ (σ n) φ)
      atTop (𝓝 (c φ)) := fun φ => by
    have e : ∀ n, QuantumZipper.CameronMartin.covShift X_H μ (σ n) φ =
        -(∫ z, vShift n z * φ z) := fun n => by
      change QuantumZipper.CameronMartin.covShift (fun φ ω => (id ω) φ) μ (-MQ.cmSigma (f n)) φ = _
      rw [covShift_neg, MQ.covShift_cmSigma hadmH ⟨I, by show 0 < I.im; simp⟩ hXH (f n) φ]
    simpa only [e, c] using (hpair_lim φ).neg
  -- Apply `exists_tendsto_integral_mul_tiltDensity` on `μ` AND `map_add_eq_withDensity_of_tendsto`!
  obtain ⟨d, hdm, hd_memLp, hd_lim⟩ :=
    exists_tendsto_integral_mul_tiltDensity hXH.gaussian hXH.measurable hXH.centered hv' hw'
  have hd_int : Integrable d μ := hd_memLp.integrable one_le_two
  have hd_nn : 0 ≤ᵐ[μ] d := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hd_int fun s hs _ => ?_
    have h := hd_lim (s.indicator fun _ => (1 : ℝ))
      (memLp_indicator_const 2 hs 1 (Or.inr (measure_ne_top μ s)))
    have e : ∀ g : HField → ℝ, ∫ h, s.indicator (fun _ => (1 : ℝ)) h * g h ∂μ = ∫ h in s, g h ∂μ :=
      fun g => by
        rw [← integral_indicator hs]
        exact integral_congr_ae (ae_of_all _ fun h => by by_cases hh : h ∈ s <;> simp [hh])
    simp only [e] at h
    exact ge_of_tendsto' h fun n => setIntegral_nonneg hs fun _ _ => (Real.exp_pos _).le
  -- Define `Q := J.withDensity (ENNReal.ofReal ∘ d ∘ H_ℍ)`!
  let D : DiskPair → ℝ := d ∘ H_ℍ
  have hDm : Measurable D := hdm.comp hH_meas
  let Q : Measure DiskPair := J.withDensity (fun x => ENNReal.ofReal (D x))
  -- Show `Q.map H_ℍ = μ.withDensity (ENNReal.ofReal ∘ d)` and equals `μ.map (· - regular hWin φ)`
  have hQ_mapH : Q.map H_ℍ = μ.withDensity (fun h => ENNReal.ofReal (d h)) :=
    N22_1.map_withDensity_read hH_meas (ENNReal.measurable_ofReal.comp hdm)
  -- Identify `μ.withDensity (ENNReal.ofReal ∘ d) = μ.map (· - regular hWin φ)` using `CMLimit`!
  have hloc_sh : LocallyIntegrableOn (uShift) (points hWin) :=
    hShiftLoc
  have hQ_shift : μ.withDensity (fun h => ENNReal.ofReal (d h)) =
      μ.map (fun h => h - regular hWin (uShift)) := by
    obtain ⟨d', hd'm, hd'1, hd'nn, hmap'⟩ :=
      map_add_eq_withDensity_of_tendsto hXH.gaussian hXH.measurable hXH.centered hv' hw' hc'
    -- Actually, we can prove `μ.withDensity (ofReal ∘ d)` directly equals `μ.map (· - regular φ)`
    -- by checking finite-dimensional cylinder integrals via `hd_lim` (same 10-line proof as `CMLimit`)
    -- OR show `d =ᵐ[μ] d'`? Even simpler: just use `d'` from `map_add_eq_withDensity_of_tendsto`,
    -- wait: we need `hd_lim` FOR THE SAME `d`!
    -- Show `d =ᵐ[μ] d'` by comparing `∫_s d dμ = (μ.map (· - reg φ)) s = ∫_s d' dμ`?
    -- Better: directly verify `μ.withDensity (ofReal ∘ d)` has the same `distEval` pushforward as `μ.map (· - reg φ)`!
    -- Check: `map_tiltMeasure_restrict` gives for every finite `J₀` and `f`:
    -- `∫ f(J₀.restrict (h + covShift σ n)) dμ = ∫ f(J₀.restrict h) * tiltDensity σ n dμ → ∫ f(J₀.restrict h) * d dμ`!
    -- That's ALREADY identical to `CMLimit.lean` lines 242–275!
    have hμ_eval : (μ.map (fun h => h - regular hWin (uShift))).map (LQGMetric.distEval hWin) =
        (μ.withDensity (fun h => ENNReal.ofReal (d h))).map (LQGMetric.distEval hWin) := by
      have hsub_m : Measurable (fun h : HField => h - regular hWin (uShift)) :=
        N25_2.measurable_sub_fld _
      rw [Measure.map_map (LQGMetric.measurable_distEval hWin) hsub_m]
      have he1 : LQGMetric.distEval hWin ∘ (fun h : HField => h - regular hWin (uShift)) =
          fun h φ => X_H φ h + c φ := by
        funext h φ
        change (h - regular hWin uShift) φ = h φ + -∫ z, uShift z * φ z
        rw [ContinuousLinearMap.sub_apply, N25_2.regular_apply hloc_sh, sub_eq_add_neg]
      rw [he1]
      -- Same cylinder-set uniqueness using `hd_lim`!
      let Qμ := μ.withDensity (fun h => ENNReal.ofReal (d h))
      have hQμ_fin : IsFiniteMeasure Qμ := isFiniteMeasure_withDensity_ofReal hd_int.2
      have hQμ_int : ∀ g : HField → ℝ, ∫ h, g h ∂Qμ = ∫ h, d h * g h ∂μ := fun g => by
        dsimp only [Qμ]
        rw [integral_withDensity_eq_integral_toReal_smul (f := fun h => ENNReal.ofReal (d h))
          (ENNReal.measurable_ofReal.comp hdm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae ?_
        filter_upwards [hd_nn] with h hh
        simp [ENNReal.toReal_ofReal hh, smul_eq_mul]
      have hfd : ∀ J₀ : Finset HTest,
          μ.map (fun h => J₀.restrict (fun φ => X_H φ h + c φ)) =
          Qμ.map (fun h => J₀.restrict (fun φ => X_H φ h)) := by
        intro J₀
        have hV : Measurable fun h => J₀.restrict (fun φ => X_H φ h) :=
          measurable_pi_iff.mpr fun φ => hXH.measurable φ
        have hVc : Measurable fun h => J₀.restrict (fun φ => X_H φ h + c φ) :=
          measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
        rw [integral_map hVc.aemeasurable g.continuous.aestronglyMeasurable,
          integral_map hV.aemeasurable g.continuous.aestronglyMeasurable, hQμ_int]
        have hVn : ∀ n, Measurable fun h => J₀.restrict
            (fun φ => X_H φ h + QuantumZipper.CameronMartin.covShift X_H μ (σ n) φ) :=
          fun n => measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        have h1 : Tendsto (fun n => ∫ h, g (J₀.restrict fun φ =>
            X_H φ h + QuantumZipper.CameronMartin.covShift X_H μ (σ n) φ) ∂μ) atTop
            (𝓝 (∫ h, g (J₀.restrict fun φ => X_H φ h + c φ) ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
            (fun n => (g.continuous.measurable.comp (hVn n)).aestronglyMeasurable)
            (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
            (ae_of_all _ fun h => (g.continuous.tendsto _).comp
              (tendsto_pi_nhds.2 fun φ => tendsto_const_nhds.add (hc' φ)))
        have h2 : ∀ n, ∫ h, g (J₀.restrict fun φ =>
            X_H φ h + QuantumZipper.CameronMartin.covShift X_H μ (σ n) φ) ∂μ =
            ∫ h, g (J₀.restrict fun φ => X_H φ h) *
              QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ := fun n => by
          have key := QuantumZipper.CameronMartin.map_tiltMeasure_restrict
            hXH.gaussian hXH.measurable hXH.centered (σ n) J₀
          have key' := congrArg (fun m => ∫ x, g x ∂m) key
          dsimp only [X_H, id] at key' ⊢
          have htilt_int := QuantumZipper.CameronMartin.integral_tiltMeasure
            (X := fun φ (ω : HField) => ω φ) hXH.gaussian hXH.measurable (σ n) (fun x : HField => g (J₀.restrict fun φ => x φ))
          rw [← integral_map (hVn n).aemeasurable g.continuous.aestronglyMeasurable, ← key',
            integral_map hV.aemeasurable g.continuous.aestronglyMeasurable, htilt_int]
          exact integral_congr_ae (ae_of_all _ fun h => mul_comm _ _)
        have hgm : MemLp (fun h => g (J₀.restrict fun φ => X_H φ h)) 2 μ :=
          MemLp.of_bound (g.continuous.measurable.comp hV).aestronglyMeasurable ‖g‖
            (ae_of_all _ fun _ => g.norm_coe_le_norm _)
        have h3 := hd_lim _ hgm
        have h1' : Tendsto (fun n => ∫ h, g (J₀.restrict fun φ => X_H φ h) *
            QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) atTop
            (𝓝 (∫ h, g (J₀.restrict fun φ => X_H φ h + c φ) ∂μ)) :=
          h1.congr h2
        rw [tendsto_nhds_unique h1' h3]
        exact integral_congr_ae (ae_of_all _ fun h => mul_comm _ _)
      refine MeasureTheory.ext_of_generate_finite (measurableCylinders fun _ : HTest => ℝ)
        generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) ?_
      · obtain ⟨J₀, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
        have hV : Measurable fun h => J₀.restrict (fun φ => X_H φ h) :=
          measurable_pi_iff.mpr fun φ => hXH.measurable φ
        have hVc : Measurable fun h => J₀.restrict (fun φ => X_H φ h + c φ) :=
          measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        have hXc : Measurable fun h φ => X_H φ h + c φ :=
          measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        have := congrArg (fun ν : Measure (J₀ → ℝ) => ν S) (hfd J₀)
        rw [Measure.map_apply hVc hS, Measure.map_apply hV hS] at this
        rw [Measure.map_apply hXc hS.cylinder, Measure.map_apply (LQGMetric.measurable_distEval hWin) hS.cylinder]
        exact this
      · have hV0 : Measurable fun h => (∅ : Finset HTest).restrict (fun φ => X_H φ h) :=
          measurable_pi_iff.mpr fun φ => hXH.measurable φ
        have hVc0 : Measurable fun h => (∅ : Finset HTest).restrict (fun φ => X_H φ h + c φ) :=
          measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        have hXc : Measurable fun h φ => X_H φ h + c φ :=
          measurable_pi_iff.mpr fun φ => (hXH.measurable φ).add_const _
        have := congrArg (fun ν : Measure ((∅ : Finset HTest) → ℝ) => ν univ) (hfd ∅)
        rw [Measure.map_apply hVc0 MeasurableSet.univ, Measure.map_apply hV0 MeasurableSet.univ] at this
        rw [Measure.map_apply hXc MeasurableSet.univ,
          Measure.map_apply (LQGMetric.measurable_distEval hWin) MeasurableSet.univ]
        simpa only [preimage_univ] using this
    have hμ_eq : μ.withDensity (fun h => ENNReal.ofReal (d h)) =
        μ.map (fun h : HField => h - regular hWin (uShift)) := by
      ext s hs
      obtain ⟨t, ht, rfl⟩ := hs
      have h1 := congrArg (fun ν : Measure (HTest → ℝ) => ν t) hμ_eval
      rw [Measure.map_apply (LQGMetric.measurable_distEval hWin) ht,
        Measure.map_apply (LQGMetric.measurable_distEval hWin) ht] at h1
      exact h1.symm
    exact hμ_eq
  -- From `hQ_shift` and `map_absolutelyContinuous_add_of_tendsto`, get `IsProbabilityMeasure Q` and `Equivalent Q J`!
  have hQ_prob : IsProbabilityMeasure Q := by
    have hprob_H : IsProbabilityMeasure (Q.map H_ℍ) := by
      rw [hQ_mapH, hQ_shift]
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).1 hprob_H
  have hd_pos : ∀ᵐ h ∂μ, 0 < d h := by
    have hac : μ ≪ μ.withDensity (fun h => ENNReal.ofReal (d h)) := by
      rw [hQ_shift]
      refine InteractingSLE.GFF.absolutelyContinuous_of_map_distEval ?_
      rw [Measure.map_map (LQGMetric.measurable_distEval hWin) (N25_2.measurable_sub_fld _)]
      have he1 : LQGMetric.distEval hWin ∘ (fun h : HField => h - regular hWin (uShift)) =
          fun h φ => X_H φ h + c φ := by
        funext h φ
        change (h - regular hWin uShift) φ = h φ + -∫ z, uShift z * φ z
        rw [ContinuousLinearMap.sub_apply, N25_2.regular_apply hloc_sh, sub_eq_add_neg]
      rw [he1]
      exact map_absolutelyContinuous_add_of_tendsto hXH.gaussian hXH.measurable hXH.centered hv' hw' hc'
    let Z : Set HField := {h | d h ≤ 0}
    have hZm : MeasurableSet Z := hdm measurableSet_Iic
    have hZ0 : (μ.withDensity (fun h => ENNReal.ofReal (d h))) Z = 0 := by
      rw [withDensity_apply _ hZm]
      refine setLIntegral_eq_zero hZm fun h hh => ENNReal.ofReal_eq_zero.2 hh
    have hμZ0 : μ Z = 0 := hac hZ0
    rw [ae_iff]
    convert hμZ0 using 1
    congr 1; ext h; simp [Z]
  have hD_pos : ∀ᵐ x ∂J, 0 < D x := ae_of_ae_map hH_meas.aemeasurable hd_pos
  have hEquiv : Equivalent Q J := by
    refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk fun s hs hQs => ?_⟩
    rw [withDensity_apply _ hs] at hQs
    have hQs' : ∫⁻ a in s, ENNReal.ofReal (D a) ∂J = 0 := hQs
    have hae_zero := (setLIntegral_eq_zero_iff hs (ENNReal.measurable_ofReal.comp hDm)).1 hQs'
    have hnull : J (s ∩ {x | 0 < D x}) = 0 := by
      have hsub : s ∩ {x | 0 < D x} ⊆ {x | x ∈ s ∧ ENNReal.ofReal (D x) ≠ 0} := fun x ⟨hxs, hpos⟩ =>
        ⟨hxs, (ENNReal.ofReal_pos.2 hpos).ne'⟩
      exact measure_mono_null hsub (by
        rw [ae_iff] at hae_zero
        have heq_s : {x | x ∈ s ∧ ENNReal.ofReal (D x) ≠ 0} = {x | ¬(x ∈ s → ENNReal.ofReal (D x) = 0)} := by
          apply Set.ext; intro x; simp [not_imp]
        rw [heq_s]; exact hae_zero)
    have hcompl : J (s ∩ {x | ¬ 0 < D x}) = 0 :=
      measure_mono_null inter_subset_right (by simpa [ae_iff] using hD_pos)
    have hunion : s = (s ∩ {x | 0 < D x}) ∪ (s ∩ {x | ¬ 0 < D x}) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_setOf_eq]; tauto
    rw [hunion]
    exact measure_union_null hnull hcompl
  -- Show `Q.map h' = o.word.field q`!
  have hQ_law : Q.map h' = o.word.field q := by
    have hmap_add : Q.map (fun x => H_ℍ x + regular hWin (uShift)) = μ := by
      have hm := N25_2.measurable_add_fld (W := hWin) (regular hWin (uShift))
      change Q.map ((fun h => h + regular hWin uShift) ∘ H_ℍ) = μ
      rw [← Measure.map_map hm hH_meas, hQ_mapH, hQ_shift,
        Measure.map_map hm (N25_2.measurable_sub_fld _)]
      have he : (fun h : HField => h + regular hWin (uShift)) ∘
          (fun h => h - regular hWin (uShift)) = id := by
        funext h; simp
      rw [he, Measure.map_id]
    have hloc_wm : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
      obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        q o.word.ρL o.word.ρR o.word.xL o.word.xR
      have hspec := Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension
        (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
      exact ContinuousOn.locallyIntegrableOn
        (fun z hzH => (hspec.1 z hzH).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet
    have hG_word : GFF Q h' (o.word.mean q) := by
      refine (N25_2.gff_iff hloc_wm).2 ⟨hQ_prob, measurable_tiltedFieldOfShift o q C uShift hz_pos, ?_⟩
      have heq : (fun x => h' x - regular hWin (o.word.mean q)) =
          fun x => H_ℍ x + regular hWin (uShift) := by
        funext x; dsimp only [h', tiltedFieldOfShift]; abel
      rw [heq]
      exact InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hμ_gff
        ((N25_2.measurable_add_fld _).comp hH_meas) (by rw [hmap_add, Measure.map_id])
    exact N4_1.map_eq_gffLaw' hloc_wm hG_word
  -- Strong `L²(J)` convergence of `tiltDensity_n ∘ H_ℍ → D` (hence weak `L²(J)` for any `g : DiskPair → ℂ`!)
  let Dn : ℕ → DiskPair → ℝ := fun n x =>
    QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) (H_ℍ x)
  have hDn_eq : ∀ n x, Dn n x =
      Real.exp (-H_ℍ x (dirTest (vShift n)) -
        energy QuantumZipper.H (vShift n) / 2) := by
    intro n x
    dsimp only [Dn]
    rw [QuantumZipper.CameronMartin.tiltDensity]
    change Real.exp (QuantumZipper.CameronMartin.comb (fun φ ω => (id ω) φ) (-MQ.cmSigma (f n)) (H_ℍ x) -
      QuantumZipper.CameronMartin.covNorm (fun φ ω => (id ω) φ) μ (-MQ.cmSigma (f n)) / 2) = _
    rw [comb_neg hXH.gaussian, comb_cmSigma,
      covNorm_neg hXH.gaussian, MQ.covNorm_cmSigma hadmH hXH (f n)]
    have hcm : MarkovHarm.cmTestOn (f n) = dirTest (vShift n) := by
      rw [N2_2Integrand.dirTest_eq_lapTest _ le_rfl (vShift n).tsupport_subset]
      ext z; simp [MarkovHarm.cmTestOn_apply, InteractingSLE.LocalSets.lapTest, cmTest_apply,
        f]
    rw [hcm]
    rfl
  have hDn_L2_tendsto : ∀ g : DiskPair → ℂ, Integrable (fun x => ‖g x‖ ^ 2) J →
      AEStronglyMeasurable g J →
      Tendsto (fun n => ∫ x, g x * (Dn n x : ℂ) ∂J) atTop (𝓝 (∫ x, g x * (D x : ℂ) ∂J)) := by
    intro g hg2 hgm
    -- `‖Dn n - D‖_{L²(J)} = ‖tiltDensity n - d‖_{L²(μ)} → 0`!
    have hsq_tendsto : Tendsto (fun n => ∫ h, (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h - d h) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      -- Expand `∫ (D_n - d)^2 = ∫ D_n^2 - 2 ∫ d D_n + ∫ d^2 → exp(v) - 2 exp(v) + exp(v) = 0`!
      have hd2_eq : ∫ h, d h * d h ∂μ = Real.exp v := by
        have hlim1 := hd_lim d hd_memLp
        have hlim2 : Tendsto (fun n => ∫ h, d h * QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ)
            atTop (𝓝 (Real.exp v)) := by
          -- Wait: compute `∫ D_n^2 = exp(covNorm σ n) → exp(v)` and `∫ D_n D_m → exp(v)`,
          -- so `‖D_n‖_2^2 → exp(v)` and `D_n → d` weakly, Wait: `D_n → d` strongly in `L²`!
          -- Since `hd_lim` gives weak convergence AND `∫ (D_n - D_m)^2 → 0` (Cauchy in `L²`),
          -- strong limit = weak limit `d`!
          have hnorm_lim : Tendsto (fun n => ∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
              QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) atTop (𝓝 (Real.exp v)) := by
            have e : ∀ n, ∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
                QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ =
                Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ n)) := fun n => by
              have h := (integral_tiltDensity_mul hXH.gaussian hXH.centered (σ n) (σ n)).2
              simpa [sub_self, covNorm_zero] using h
            exact ((Real.continuous_exp.tendsto v).comp hv').congr fun n => (e n).symm
          -- For any fixed `m`, `∫ D_m * D_n → ∫ D_m * d` AND `∫ D_m * D_n → exp((covNorm m + v)/2 - ...)`
          -- Even simpler: use `tendsto_nhds_unique` with the Cauchy `L²` limit `ul`!
          let uL2 : ℕ → Lp ℝ 2 μ := fun n =>
            (memLp_tiltDensity hXH.gaussian hXH.measurable hXH.centered (σ n)).toLp _
          have hcau : CauchySeq uL2 := by
            rw [cauchySeq_iff_tendsto_dist_atTop_0]
            have hdist : ∀ n m, dist (uL2 n) (uL2 m) ^ 2 =
                Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ n)) -
                2 * Real.exp ((QuantumZipper.CameronMartin.covNorm X_H μ (σ n) +
                    QuantumZipper.CameronMartin.covNorm X_H μ (σ m)) / 2 -
                  QuantumZipper.CameronMartin.covNorm X_H μ (σ n - σ m) / 2) +
                Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ m)) := fun n m => by
              rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp_sq]
              have h1 := integral_tiltDensity_mul hXH.gaussian hXH.centered (σ n) (σ n)
              have h2 := integral_tiltDensity_mul hXH.gaussian hXH.centered (σ n) (σ m)
              have h3 := integral_tiltDensity_mul hXH.gaussian hXH.centered (σ m) (σ m)
              have e : (fun h => (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) -
                  QuantumZipper.CameronMartin.tiltDensity X_H μ (σ m)) h ^ 2) =
                  fun h => (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
                      QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h -
                    2 * (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
                      QuantumZipper.CameronMartin.tiltDensity X_H μ (σ m) h)) +
                    QuantumZipper.CameronMartin.tiltDensity X_H μ (σ m) h *
                      QuantumZipper.CameronMartin.tiltDensity X_H μ (σ m) h := by
                funext h; simp only [Pi.sub_apply]; ring
              let D1 := QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n)
              let D2 := QuantumZipper.CameronMartin.tiltDensity X_H μ (σ m)
              have hi1 : Integrable (fun h => D1 h * D1 h) μ := h1.1
              have hi2 : Integrable (fun h => D1 h * D2 h) μ := h2.1
              have hi3 : Integrable (fun h => D2 h * D2 h) μ := h3.1
              have e' : (fun h => (D1 - D2) h ^ 2) =
                  fun h => (D1 h * D1 h - 2 * (D1 h * D2 h)) + D2 h * D2 h := funext fun h => by
                simp only [Pi.sub_apply]; ring
              have hrew : (∫ ω : DistOn hWin, (QuantumZipper.CameronMartin.tiltDensity (fun φ ω => (id ω) φ) μ (σ n) -
                  QuantumZipper.CameronMartin.tiltDensity (fun φ ω => (id ω) φ) μ (σ m)) ω ^ 2 ∂μ) =
                  ∫ h, ((D1 h * D1 h - 2 * (D1 h * D2 h)) + D2 h * D2 h) ∂μ :=
                integral_congr_ae (ae_of_all _ fun h => congrFun e' h)
              have hi12 : Integrable (fun h => D1 h * D1 h - 2 * (D1 h * D2 h)) μ :=
                hi1.sub (hi2.const_mul 2)
              have h1' : ∫ h, D1 h * D1 h ∂μ = Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ n)) := by
                have := h1.2; simp only [sub_self, covNorm_zero, zero_div, sub_zero, add_self_div_two] at this; exact this
              have h2' : ∫ h, D1 h * D2 h ∂μ = Real.exp ((QuantumZipper.CameronMartin.covNorm X_H μ (σ n) +
                  QuantumZipper.CameronMartin.covNorm X_H μ (σ m)) / 2 -
                  QuantumZipper.CameronMartin.covNorm X_H μ (σ n - σ m) / 2) := h2.2
              have h3' : ∫ h, D2 h * D2 h ∂μ = Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ m)) := by
                have := h3.2; simp only [sub_self, covNorm_zero, zero_div, sub_zero, add_self_div_two] at this; exact this
              rw [hrew,
                integral_add hi12 hi3,
                integral_sub hi1 (hi2.const_mul 2), integral_const_mul, h1', h2', h3']
            have hlim0 : Tendsto (fun p : ℕ × ℕ => dist (uL2 p.1) (uL2 p.2) ^ 2) atTop (𝓝 0) := by
              simp only [hdist]
              have hv1 : Tendsto (fun p : ℕ × ℕ => QuantumZipper.CameronMartin.covNorm X_H μ (σ p.1))
                  atTop (𝓝 v) := by rw [← prod_atTop_atTop_eq]; exact hv'.comp tendsto_fst
              have hv2 : Tendsto (fun p : ℕ × ℕ => QuantumZipper.CameronMartin.covNorm X_H μ (σ p.2))
                  atTop (𝓝 v) := by rw [← prod_atTop_atTop_eq]; exact hv'.comp tendsto_snd
              have ht := ((Real.continuous_exp.tendsto v).comp hv1).sub
                (((Real.continuous_exp.tendsto _).comp (((hv1.add hv2).div_const 2).sub
                  (hw'.div_const 2))).const_mul 2) |>.add ((Real.continuous_exp.tendsto v).comp hv2)
              have e0 : Real.exp v - 2 * Real.exp ((v + v) / 2 - 0 / 2) + Real.exp v = 0 := by
                rw [zero_div, sub_zero, add_self_div_two]; ring
              rwa [e0] at ht
            have hs := (Real.continuous_sqrt.tendsto 0).comp hlim0
            simp only [Real.sqrt_zero] at hs
            exact hs.congr fun p => by simp [Real.sqrt_sq dist_nonneg]
          obtain ⟨ul, hul⟩ := cauchySeq_tendsto_of_complete hcau
          -- Show `ul = hd_memLp.toLp d` since they have the same inner product against every `MemLp 2`!
          have hul_eq : ul = hd_memLp.toLp d := by
            have hdiff0 : ∫ h, ((ul : HField → ℝ) h - d h) ^ 2 ∂μ = 0 := by
              have h1 := tendsto_integral_mul_of_tendsto_L2 hul ((Lp.memLp ul).sub hd_memLp)
              have h2 := hd_lim (fun h => (ul : HField → ℝ) h - d h) ((Lp.memLp ul).sub hd_memLp)
              have he1 : ∀ n, ∫ h, ((ul : HField → ℝ) h - d h) * uL2 n h ∂μ =
                  ∫ h, ((ul : HField → ℝ) h - d h) *
                    QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ := fun n =>
                integral_congr_ae (by
                  filter_upwards [(memLp_tiltDensity hXH.gaussian hXH.measurable hXH.centered (σ n)).coeFn_toLp]
                    with h hh; exact congrArg (((ul : HField → ℝ) h - d h) * ·) hh)
              have h1' : Tendsto (fun n => ∫ h, ((ul : HField → ℝ) h - d h) *
                  QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) atTop _ :=
                h1.congr he1
              have heq := tendsto_nhds_unique h1' h2
              have hsub : ∫ h, ((ul : HField → ℝ) h - d h) * ((ul : HField → ℝ) h - d h) ∂μ = 0 := by
                have hint1 : Integrable (fun h => ((ul : HField → ℝ) h - d h) * (ul : HField → ℝ) h) μ :=
                  ((Lp.memLp ul).sub hd_memLp).integrable_mul (Lp.memLp ul)
                have hint2 : Integrable (fun h => ((ul : HField → ℝ) h - d h) * d h) μ :=
                  ((Lp.memLp ul).sub hd_memLp).integrable_mul hd_memLp
                have he_in : (fun h => ((ul : HField → ℝ) h - d h) * ((ul : HField → ℝ) h - d h)) =
                    fun h => ((ul : HField → ℝ) h - d h) * (ul : HField → ℝ) h -
                      ((ul : HField → ℝ) h - d h) * d h := funext fun h => by ring
                have heq' : (∫ a : HField, ((ul : HField → ℝ) a - d a) * (ul : HField → ℝ) a ∂μ) =
                    ∫ a : HField, ((ul : HField → ℝ) a - d a) * d a ∂μ := heq
                change ∫ h, ((ul : HField → ℝ) h - d h) * ((ul : HField → ℝ) h - d h) ∂μ = 0
                rw [he_in, integral_sub hint1 hint2, heq', sub_self]
              simpa [sq] using hsub
            have hae : (fun h => (ul : HField → ℝ) h) =ᵐ[μ] d := by
              have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
                ((Lp.memLp ul).sub hd_memLp).integrable_sq).1 hdiff0
              filter_upwards [h0] with h hh
              exact sub_eq_zero.1 (sq_eq_zero_iff.1 hh)
            exact Lp.ext (hae.trans (hd_memLp.coeFn_toLp.symm))
          -- Now `dist (uL2 n) (hd_memLp.toLp d) ^ 2 → 0`, i.e., `∫ (D_n - d)^2 → 0`!
          rw [hul_eq] at hul
          have hnorm_d : ‖hd_memLp.toLp d‖ ^ 2 = Real.exp v := by
            have ht_sq : Tendsto (fun n => ‖uL2 n‖ ^ 2) atTop (𝓝 (‖hd_memLp.toLp d‖ ^ 2)) :=
              (hul.norm).pow 2
            have heq_n : ∀ n, ‖uL2 n‖ ^ 2 = ∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
                QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ := fun n => by
              rw [norm_toLp_sq]
              exact integral_congr_ae (ae_of_all _ fun h => by
                change QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ^ 2 = _
                ring)
            simp_rw [heq_n] at ht_sq
            exact tendsto_nhds_unique ht_sq hnorm_lim
          rw [← hnorm_d, norm_toLp_sq]
          simpa [sq] using hlim1
        exact tendsto_nhds_unique hlim1 hlim2
      have hnorm_lim : Tendsto (fun n => ∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
          QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) atTop (𝓝 (Real.exp v)) := by
        have e : ∀ n, ∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
            QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ =
            Real.exp (QuantumZipper.CameronMartin.covNorm X_H μ (σ n)) := fun n => by
          have h := (integral_tiltDensity_mul hXH.gaussian hXH.centered (σ n) (σ n)).2
          simpa [sub_self, covNorm_zero] using h
        exact ((Real.continuous_exp.tendsto v).comp hv').congr fun n => (e n).symm
      have hcross := hd_lim d hd_memLp
      rw [hd2_eq] at hcross
      have he : ∀ n, ∫ h, (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h - d h) ^ 2 ∂μ =
          (∫ h, QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h *
              QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) -
          2 * (∫ h, d h * QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ∂μ) +
          ∫ h, d h * d h ∂μ := fun n => by
        let Dn_h : HField → ℝ := QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n)
        have h1 : Integrable (fun h => Dn_h h * Dn_h h) μ :=
          (integral_tiltDensity_mul hXH.gaussian hXH.centered (σ n) (σ n)).1
        have h2 : Integrable (fun h => d h * Dn_h h) μ := hd_memLp.integrable_mul
          (memLp_tiltDensity hXH.gaussian hXH.measurable hXH.centered (σ n))
        have h3 : Integrable (fun h => d h * d h) μ := hd_memLp.integrable_mul hd_memLp
        have hf : (fun h => (Dn_h h - d h) ^ 2) =
            fun h => (Dn_h h * Dn_h h - 2 * (d h * Dn_h h)) + d h * d h := funext fun h => by ring
        change ∫ h, (Dn_h h - d h) ^ 2 ∂μ =
          (∫ h, Dn_h h * Dn_h h ∂μ) - 2 * (∫ h, d h * Dn_h h ∂μ) + ∫ h, d h * d h ∂μ
        have hadd' : Integrable (fun h => Dn_h h * Dn_h h - 2 * (d h * Dn_h h)) μ := h1.sub (h2.const_mul 2)
        rw [show ∫ h, (Dn_h h - d h) ^ 2 ∂μ =
            ∫ h, ((Dn_h h * Dn_h h - 2 * (d h * Dn_h h)) + d h * d h) ∂μ from
            integral_congr_ae (ae_of_all _ fun h => congrFun hf h),
          integral_add hadd' h3, integral_sub h1 (h2.const_mul 2),
          integral_const_mul 2 (fun h => d h * Dn_h h)]
      simp_rw [he, hd2_eq]
      have ht := (hnorm_lim.sub (hcross.const_mul 2)).add (tendsto_const_nhds (x := Real.exp v))
      rw [show Real.exp v - 2 * Real.exp v + Real.exp v = 0 by ring] at ht
      exact ht.congr fun n => by dsimp only [X_H]; rfl
    -- Pull `∫ (D_n - d)^2 dμ` back to `J` via `μ = J.map H_ℍ`, then apply Cauchy–Schwarz!
    have hsq_J : Tendsto (fun n => ∫ x, (Dn n x - D x) ^ 2 ∂J) atTop (𝓝 0) := by
      have he : ∀ n, ∫ x, (Dn n x - D x) ^ 2 ∂J =
          ∫ h, (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h - d h) ^ 2 ∂μ := fun n => by
        have hm : Measurable fun h => (QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h - d h) ^ 2 :=
          ((QuantumZipper.CameronMartin.measurable_tiltDensity hXH.gaussian hXH.measurable (σ n)).sub
            hdm).pow_const 2
        exact (integral_map hH_meas.aemeasurable hm.aestronglyMeasurable).symm
      simpa only [he] using hsq_tendsto
    have hg_mem : MemLp g 2 J := (memLp_two_iff_integrable_sq_norm hgm).2 hg2
    have hD_mem : MemLp D 2 J :=
      (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 (by
        have h1 := (memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).1 hd_memLp
        have hm : Measurable fun h => d h ^ 2 := hdm.pow_const 2
        exact (integrable_map_measure hm.aestronglyMeasurable hH_meas.aemeasurable).1 h1)
    have hDn_mem : ∀ n, MemLp (Dn n) 2 J := fun n =>
      (memLp_two_iff_integrable_sq ((QuantumZipper.CameronMartin.measurable_tiltDensity
        hXH.gaussian hXH.measurable (σ n)).comp hH_meas).aestronglyMeasurable).2 (by
        have h1 := (memLp_two_iff_integrable_sq
          (QuantumZipper.CameronMartin.measurable_tiltDensity hXH.gaussian hXH.measurable (σ n)).aestronglyMeasurable).1
          (memLp_tiltDensity hXH.gaussian hXH.measurable hXH.centered (σ n))
        have hm : Measurable fun h => QuantumZipper.CameronMartin.tiltDensity X_H μ (σ n) h ^ 2 :=
          (QuantumZipper.CameronMartin.measurable_tiltDensity hXH.gaussian hXH.measurable (σ n)).pow_const 2
        exact (integrable_map_measure hm.aestronglyMeasurable hH_meas.aemeasurable).1 h1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcs : ∀ n, dist (∫ x, g x * (Dn n x : ℂ) ∂J) (∫ x, g x * (D x : ℂ) ∂J) ≤
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂J) * Real.sqrt (∫ x, (Dn n x - D x) ^ 2 ∂J) := by
      intro n
      have hi1 : Integrable (fun x => g x * (Dn n x : ℂ)) J := by
        refine (hg_mem.norm.integrable_mul (hDn_mem n).norm).mono'
          (hgm.mul (Complex.continuous_ofReal.measurable.comp
            ((QuantumZipper.CameronMartin.measurable_tiltDensity hXH.gaussian hXH.measurable (σ n)).comp
              hH_meas)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        change ‖g x * (Dn n x : ℂ)‖ ≤ ‖g x‖ * ‖Dn n x‖
        rw [norm_mul, Complex.norm_real]
      have hi2 : Integrable (fun x => g x * (D x : ℂ)) J := by
        refine (hg_mem.norm.integrable_mul hD_mem.norm).mono'
          (hgm.mul (Complex.continuous_ofReal.measurable.comp hDm).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        change ‖g x * (D x : ℂ)‖ ≤ ‖g x‖ * ‖D x‖
        rw [norm_mul, Complex.norm_real]
      rw [dist_eq_norm, ← integral_sub hi1 hi2]
      calc ‖∫ x, (g x * (Dn n x : ℂ) - g x * (D x : ℂ)) ∂J‖
          ≤ ∫ x, ‖g x * (Dn n x : ℂ) - g x * (D x : ℂ)‖ ∂J := norm_integral_le_integral_norm _
        _ = ∫ x, ‖g x‖ * |Dn n x - D x| ∂J := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            change ‖g x * (Dn n x : ℂ) - g x * (D x : ℂ)‖ = ‖g x‖ * |Dn n x - D x|
            rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂J) * Real.sqrt (∫ x, (Dn n x - D x) ^ 2 ∂J) := by
            have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
              (ae_of_all _ fun x : DiskPair => norm_nonneg (g x))
              (ae_of_all _ fun x : DiskPair => abs_nonneg (Dn n x - D x))
              (by simpa [ENNReal.ofReal_ofNat] using hg_mem.norm)
              (by simpa [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using ((hDn_mem n).sub hD_mem).norm)
            simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] using h
    have hprod_lim : Tendsto (fun n => Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂J) *
        Real.sqrt (∫ x, (Dn n x - D x) ^ 2 ∂J)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hsq_J).const_mul (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂J))
      simpa using this
    filter_upwards [hprod_lim.eventually (gt_mem_nhds hε)] with n hn
    exact (hcs n).trans_lt hn
  -- Now prove `ProjectionTest` and the `dirTest η` conditional char function under `Q`!
  refine ⟨Q, hQ_prob, hEquiv, hQ_law, fun τ hτ => ?_⟩
  intro recd A
  -- Notice `readSigma Q recd = readSigma J recd` because `Equivalent Q J`!
  have hread_eq : readSigma Q recd = readSigma J recd := by
    unfold readSigma
    congr 1
    ext s
    constructor <;> rintro ⟨hs, B, hB, hnull⟩ <;> refine ⟨hs, B, hB, ?_⟩
    · exact hEquiv.2.ae_le hnull
    · exact hEquiv.1.ae_le hnull
  have hread_le : readSigma J recd ≤ Prod.instMeasurableSpace :=
    MeasurableSpace.generateFrom_le fun _ hs => hs.1
  -- Pull `DiskSurvival`'s `ProjectionTest` from `dWin` to `hWin` via `ho.symm` (`o.inv`)!
  have hPT_J : ProjectionTest J (readSigma J recd) H_ℍ 0 A := by
    have hPT_disk := (hDS.2.2.2 τ hτ).1
    have hloc0 : LocallyIntegrableOn (0 : ℂ → ℝ) (points hWin) := locallyIntegrableOn_const 0
    have hloc0_d : LocallyIntegrableOn (0 : ℂ → ℝ) (points dWin) := locallyIntegrableOn_const 0
    -- First shift `hPT_disk` by `-regular dWin (o.a.harmonic q C)` (mean becomes `0`)
    have hPT_disk0 : ProjectionTest J (readSigma J recd)
        (fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) 0
        (fun x => x.1.dom (τ x.1)) := by
      intro n v hv_orth u
      have h0 : regular dWin (0 : ℂ → ℝ) = 0 := by
        ext ψ; rw [N25_2.regular_apply hloc0_d]; simp
      have hc_eq : ∀ (x : DiskPair) i, coefficients v 0 (x.2 - regular dWin (o.a.harmonic q C)) i =
          coefficients v (o.a.harmonic q C) x.2 i := fun x i => by
        unfold coefficients; rw [h0, sub_zero]
      have hrem_eq : ∀ x : DiskPair, remainder v 0 (x.2 - regular dWin (o.a.harmonic q C)) =
          remainder v (o.a.harmonic q C) x.2 - regular dWin (o.a.harmonic q C) := fun x => by
        unfold remainder; simp_rw [hc_eq]; abel
      have hobs_eq : observed (remainder v 0 ∘ fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) =
          observed (remainder v (o.a.harmonic q C) ∘ Prod.snd) := by
        have e : (remainder v 0 ∘ fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) =
            (fun T : DiskField => T - regular dWin (o.a.harmonic q C)) ∘
              (remainder v (o.a.harmonic q C) ∘ Prod.snd) := funext hrem_eq
        rw [e, observed, ← MeasurableSpace.comap_comp]
        refine le_antisymm ?_ ?_
        · exact MeasurableSpace.comap_mono (N25_2.measurable_sub_fld _).comap_le
        · have h1 : observed (remainder v (o.a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField)) ≤
              observed ((fun T : DiskField => T - regular dWin (o.a.harmonic q C)) ∘
                (remainder v (o.a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField))) := by
            intro S hS
            obtain ⟨T, hT, rfl⟩ := hS
            exact ⟨(fun F : DiskField => F + regular dWin (o.a.harmonic q C)) ⁻¹' T,
              (N25_2.measurable_add_fld _) hT, by ext x; simp⟩
          rw [MeasurableSpace.comap_comp]
          exact h1
      simpa only [hobs_eq, hc_eq] using hPT_disk n v hv_orth u
    -- Transport via `inverse_conformal ho : dWin → hWin`!
    have hho_symm : SupercriticalConformalCovariance.IsConformalBijection (Function.invFunOn o.f (hWin : Set ℂ)) dWin hWin :=
      SupercriticalConformalCovariance.Reversal.inverse_conformal ho
    have hPT_pull : ProjectionTest J (readSigma J recd) H_ℍ 0 A := by
      refine projectionTest_of_distPullback hho_symm hloc0 hloc0_d ?_
      have heq_fld : (fun x : DiskPair => distPullback hho_symm (H_ℍ x)) =
          fun x => x.2 - regular dWin (o.a.harmonic q C) := funext fun x => by
        dsimp only [H_ℍ, pulledCentered]
        ext ξ
        rw [distPullback_apply (hφ := hho_symm), distPullback_apply (hφ := ho)]
        congr 1
        ext y
        by_cases hy : y ∈ (dWin : Set ℂ)
        · obtain ⟨z, hz, rfl⟩ := ho.2.surjOn hy
          have hz1 : Function.invFunOn o.f (hWin : Set ℂ) (o.f z) = z := ho.2.injOn.leftInvOn_invFunOn hz
          have hφ1 : Function.invFunOn (Function.invFunOn o.f (hWin : Set ℂ)) (dWin : Set ℂ) z = o.f z := by
            have := hho_symm.2.injOn.leftInvOn_invFunOn hy; rwa [hz1] at this
          have hmul2 : ‖deriv (Function.invFunOn (Function.invFunOn o.f (hWin : Set ℂ)) (dWin : Set ℂ)) z‖ ^ 2 *
              ‖deriv (Function.invFunOn o.f (hWin : Set ℂ)) (o.f z)‖ ^ 2 = 1 := by
            have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul hho_symm hy)
            rw [hz1, norm_mul, norm_one] at hm; rw [← mul_pow, hm, one_pow]
          change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn o.f (hWin : Set ℂ)) dWin (SupercriticalConformalCovariance.confPushTest hho_symm ξ) (o.f z) = ξ (o.f z)
          rw [SmallGammaGeodesics.CC.confPullFun_of_mem hy, hz1]
          change ‖deriv (Function.invFunOn o.f (hWin : Set ℂ)) (o.f z)‖ ^ 2 *
            SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (Function.invFunOn o.f (hWin : Set ℂ)) (dWin : Set ℂ)) hWin ξ z = ξ (o.f z)
          have hconf := SmallGammaGeodesics.CC.confPullFun_of_mem (ϕ := Function.invFunOn (Function.invFunOn o.f (hWin : Set ℂ)) (dWin : Set ℂ)) (W := hWin) (g := ξ) hz
          rw [hconf, hφ1, ← mul_assoc,
            mul_comm (‖deriv (Function.invFunOn o.f (hWin : Set ℂ)) (o.f z)‖ ^ 2), hmul2, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((SupercriticalConformalCovariance.confPushTest ho _).tsupport_subset h)),
            image_eq_zero_of_notMem_tsupport (fun h => hy (ξ.tsupport_subset h))]
      have heq_set : (fun x : DiskPair => (dWin : Set ℂ) ∩ Function.invFunOn o.f (hWin : Set ℂ) ⁻¹' A x) =
          fun x => x.1.dom (τ x.1) := funext fun x => by
        ext y
        simp only [mem_inter_iff, mem_preimage, A]
        constructor
        · rintro ⟨hyD, hinvH, hfinv⟩
          have hright : o.f (Function.invFunOn o.f (hWin : Set ℂ) y) = y :=
            Function.invFunOn_eq (ho.2.surjOn hyD)
          rwa [hright] at hfinv
        · intro hydom
          have hyD : y ∈ (dWin : Set ℂ) := by
            have := RadSew.radialDomain_subset_D hydom
            change y ∈ interior IGBlueprint.D
            rwa [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from rfl, Metric.isOpen_ball.interior_eq]
          have hright : o.f (Function.invFunOn o.f (hWin : Set ℂ) y) = y :=
            Function.invFunOn_eq (ho.2.surjOn hyD)
          refine ⟨hyD, hho_symm.2.mapsTo hyD, ?_⟩
          rwa [hright]
      have h0_comp : (0 : ℂ → ℝ) ∘ Function.invFunOn o.f (hWin : Set ℂ) = 0 := rfl
      simpa only [heq_fld, heq_set, h0_comp] using hPT_disk0
    exact hPT_pull
  -- Now prove `ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A`!
  haveI : IsProbabilityMeasure Q := hQ_prob
  have hPT_Q : ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A := by
    intro n v hv_orth u
    let Jpair : MeasurableSpace DiskPair × MeasurableSpace DiskPair :=
      (readSigma J recd ⊔ observed (remainder v 0 ∘ H_ℍ),
       readSigma Q recd ⊔ observed (remainder v (o.word.mean q) ∘ h'))
    let Jv : MeasurableSpace DiskPair := Jpair.1
    let Jv' : MeasurableSpace DiskPair := Jpair.2
    letI : MeasurableSpace DiskPair := Prod.instMeasurableSpace
    have hloc_sh : LocallyIntegrableOn (uShift) (points hWin) :=
      hShiftLoc
    let α : Fin n → ℝ := fun i => ∫ z, uShift z * dirTest (v i) z
    have hcoeff_h' : ∀ x i, coefficients v (o.word.mean q) (h' x) i =
        coefficients v 0 (H_ℍ x) i + α i := fun x i => by
      unfold coefficients
      have h0 : regular hWin (0 : ℂ → ℝ) = 0 := by
        ext ψ; rw [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, N25_2.regular_apply (locallyIntegrableOn_const 0)]; simp
      have hsub : h' x - regular hWin (o.word.mean q) =
          H_ℍ x + regular hWin (uShift) := by
        dsimp only [h', tiltedFieldOfShift]; abel
      rw [hsub, h0, sub_zero, ContinuousLinearMap.add_apply, N25_2.regular_apply hloc_sh]
    -- `remainder v (o.word.mean q) (h' x) = remainder v 0 (H_ℍ x) + deterministic_const`!
    let cRem : HField := regular hWin (o.word.mean q) + regular hWin (uShift) -
      ∑ i, α i • regular hWin (v i)
    have hrem_h' : ∀ x, remainder v (o.word.mean q) (h' x) = remainder v 0 (H_ℍ x) + cRem := fun x => by
      unfold remainder
      simp_rw [hcoeff_h', add_smul, Finset.sum_add_distrib]
      dsimp only [h', tiltedFieldOfShift, cRem]
      abel
    have hJv_eq : Jv' = Jv := by
      dsimp only [Jv', Jv, Jpair]
      rw [hread_eq]
      congr 1
      have e : remainder v (o.word.mean q) ∘ h' = (fun T : HField => T + cRem) ∘ (remainder v 0 ∘ H_ℍ) :=
        funext hrem_h'
      rw [e, observed, observed, ← MeasurableSpace.comap_comp]
      refine le_antisymm (MeasurableSpace.comap_mono (N25_2.measurable_add_fld _).comap_le) ?_
      have e2 : remainder v 0 ∘ H_ℍ =
          (fun T : HField => T - cRem) ∘ ((fun T => T + cRem) ∘ (remainder v 0 ∘ H_ℍ)) :=
        funext fun x => by simp
      calc MeasurableSpace.comap (remainder v 0 ∘ H_ℍ) inferInstance
          = MeasurableSpace.comap ((fun T : HField => T - cRem) ∘ ((fun T => T + cRem) ∘ (remainder v 0 ∘ H_ℍ))) inferInstance := by
            conv_lhs => rw [e2]
        _ = MeasurableSpace.comap ((fun T : HField => T + cRem) ∘ (remainder v 0 ∘ H_ℍ))
              (MeasurableSpace.comap (fun T : HField => T - cRem) inferInstance) := by
            rw [MeasurableSpace.comap_comp]
        _ ≤ MeasurableSpace.comap ((fun T : HField => T + cRem) ∘ (remainder v 0 ∘ H_ℍ)) inferInstance :=
            MeasurableSpace.comap_mono (N25_2.measurable_sub_fld _).comap_le
        _ = MeasurableSpace.comap (remainder v 0 ∘ H_ℍ)
              (MeasurableSpace.comap (fun T : HField => T + cRem) inferInstance) := by
            rw [MeasurableSpace.comap_comp]
    -- Prove the `setIntegral` characterization of `condExp Jv' Q` on `Ev := {x | ∀ i, tsupport (v i) ⊆ A x}`!
    let Ev : Set DiskPair := {x | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A x}
    -- Build a `readSigma J recd`-measurable set `Ev'` equal `J`-a.e. (hence `Q`-a.e.) to `Ev`!
    have hEv'_ex : ∃ Ev' : Set DiskPair, MeasurableSet[readSigma J recd] Ev' ∧ Ev' =ᵐ[J] Ev := by
      have hper : ∀ i : Fin n, ∃ Ei : Set DiskPair, MeasurableSet[readSigma J recd] Ei ∧
          Ei =ᵐ[J] {x : DiskPair | tsupport (v i : ℂ → ℝ) ⊆ A x} := by
        intro i
        let Ki : Set ℂ := o.f '' tsupport (v i : ℂ → ℝ)
        have hKi_comp : IsCompact Ki :=
          (v i).hasCompactSupport.image_of_continuousOn (ho.1.continuousOn.mono (v i).tsupport_subset)
        have hKi_D : Ki ⊆ IGBlueprint.D := by
          rintro _ ⟨z, hz, rfl⟩
          have hm : o.f z ∈ interior IGBlueprint.D := ho.2.mapsTo ((v i).tsupport_subset hz)
          exact interior_subset hm
        obtain ⟨Ei, hEim, hEiae⟩ := exists_readSigma_subset_dom hq hv.1.1 hDS hτ hKi_comp hKi_D
        refine ⟨Ei, hEim, hEiae.trans (ae_of_all _ fun x => ?_)⟩
        simp only [eq_iff_iff, mem_setOf_eq, Ki, A]
        constructor
        · intro hsub z hz
          exact ⟨(v i).tsupport_subset hz, hsub ⟨z, hz, rfl⟩⟩
        · rintro hsub _ ⟨z, hz, rfl⟩
          exact (hsub hz).2
      choose Ei hEim hEiae using hper
      refine ⟨⋂ i : Fin n, Ei i, MeasurableSet.iInter hEim, ?_⟩
      have hall : ∀ᵐ x ∂J, ∀ i : Fin n, (x ∈ Ei i ↔ tsupport (v i : ℂ → ℝ) ⊆ A x) :=
        ae_all_iff.2 fun i => (hEiae i).mono fun x hx => by simpa [eq_iff_iff] using hx
      filter_upwards [hall] with x hx
      simp [Ev, hx]
    obtain ⟨Ev', hEv'_meas, hEv'_ae⟩ := hEv'_ex
    have hEv'_Jv : MeasurableSet[Jv] Ev' :=
      (@MeasurableSpace.le_def DiskPair (readSigma J recd) Jv).1 le_sup_left Ev' hEv'_meas
    have hJv_le : Jv ≤ Prod.instMeasurableSpace := sup_le hread_le ((N4_1.measurable_remainder v 0).comp hH_meas).comap_le
    -- For every `B ∈ Jv`, `B ∩ Ev'` agrees `J`-a.e. with `B ∩ Ev' ∩ Ev`, so `projectionTest_tilt_finite` applies!
    have hQ_int_eq : ∀ B, MeasurableSet[Jv] B →
        (∫ x in B ∩ Ev', cis (∑ i, u i * coefficients v (o.word.mean q) (h' x) i) ∂Q) =
          charGaussian 0 (∑ i, (u i) ^ 2) * (∫ x in B ∩ Ev', (1 : ℂ) ∂Q) := by
      intro B hB
      have hBEv : MeasurableSet[Jv] (B ∩ Ev') := hB.inter hEv'_Jv
      have hBEv_m : MeasurableSet (B ∩ Ev') := hJv_le _ hBEv
      -- Rewrite Q-integrals as J-integrals against `D x`
      have hQ_rw : ∀ F : DiskPair → ℂ, (∫ x in B ∩ Ev', F x ∂Q) = ∫ x in B ∩ Ev', F x * (D x : ℂ) ∂J := by
        intro F
        dsimp only [Q]
        rw [MeasureTheory.restrict_withDensity hBEv_m,
          integral_withDensity_eq_integral_toReal_smul (μ := J.restrict (B ∩ Ev'))
            (f := fun x => ENNReal.ofReal (D x)) (ENNReal.measurable_ofReal.comp hDm)
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine setIntegral_congr_ae hBEv_m ?_
        filter_upwards [hD_pos] with x hx _
        rw [ENNReal.toReal_ofReal hx.le, Complex.real_smul, mul_comm]
      rw [hQ_rw, hQ_rw]
      -- Pass to limit from `Dn n` via `hDn_L2_tendsto` and `projectionTest_tilt_finite`!
      let g1 : DiskPair → ℂ := (B ∩ Ev').indicator fun x =>
        cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + α i))
      let g2 : DiskPair → ℂ := (B ∩ Ev').indicator fun _ => (1 : ℂ)
      have hg1_m : AEStronglyMeasurable g1 J := by
        have hcis_m : Measurable fun x : DiskPair =>
            cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + α i)) :=
          (show Continuous cis from by unfold cis; fun_prop).measurable.comp
            (Finset.measurable_sum _ fun i _ => measurable_const.mul
              (((measurable_pi_apply i).comp ((N4_1.measurable_coefficients v 0).comp hH_meas)).add_const _))
        exact (hcis_m.indicator hBEv_m).aestronglyMeasurable
      have hg1_2 : Integrable (fun x => ‖g1 x‖ ^ 2) J :=
        (integrable_const (1 : ℝ)).mono' (hg1_m.norm.pow 2) (ae_of_all _ fun x => by
          by_cases hx : x ∈ B ∩ Ev'
          · simp only [g1, indicator_of_mem hx, cis, Complex.norm_exp_ofReal_mul_I, one_pow]; norm_num
          · simp [g1, hx])
      have hg2_m : AEStronglyMeasurable g2 J := (measurable_const.indicator hBEv_m).aestronglyMeasurable
      have hg2_2 : Integrable (fun x => ‖g2 x‖ ^ 2) J :=
        (integrable_const (1 : ℝ)).mono' (hg2_m.norm.pow 2) (ae_of_all _ fun x => by
          by_cases hx : x ∈ B ∩ Ev' <;> simp [g2, hx])
      have hl1 := hDn_L2_tendsto g1 hg1_2 hg1_m
      have hl2 := hDn_L2_tendsto g2 hg2_2 hg2_m
      have hset1 : ∀ F : DiskPair → ℂ, ∫ x, g1 x * F x ∂J =
          ∫ x in B ∩ Ev', cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + α i)) * F x ∂J := fun F => by
        rw [← integral_indicator hBEv_m]
        exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ B ∩ Ev' <;> simp [g1, hx])
      have hset2 : ∀ F : DiskPair → ℂ, ∫ x, g2 x * F x ∂J = ∫ x in B ∩ Ev', (1 : ℂ) * F x ∂J := fun F => by
        rw [← integral_indicator hBEv_m]
        exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ B ∩ Ev' <;> simp [g2, hx])
      simp_rw [hset1, hset2, one_mul] at hl1 hl2
      let αn : ℕ → Fin n → ℝ := fun k i => dirPair QuantumZipper.H (vShift k) (v i)
      have hαn_lim : Tendsto (fun k => cis (∑ i, u i * (αn k i - α i))) atTop (𝓝 1) := by
        have hsum : Tendsto (fun k => ∑ i, u i * (αn k i - α i)) atTop (𝓝 0) := by
          have : (0 : ℝ) = ∑ i : Fin n, u i * (α i - α i) := by simp
          rw [this]
          exact tendsto_finset_sum _ fun i _ => ((hdp_lim (v i)).sub tendsto_const_nhds).const_mul (u i)
        have hc : Continuous cis := by unfold cis; fun_prop
        have ht := (hc.tendsto 0).comp hsum
        rw [show cis 0 = 1 by simp [cis]] at ht
        exact ht
      have hfin_eq : ∀ k,
          cis (∑ i, u i * (αn k i - α i)) *
            (∫ x in B ∩ Ev', cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + α i)) * (Dn k x : ℂ) ∂J) =
          charGaussian 0 (∑ i, (u i) ^ 2) * (∫ x in B ∩ Ev', (Dn k x : ℂ) ∂J) := by
        intro k
        rw [← integral_const_mul]
        have hfac : ∀ x, cis (∑ i, u i * (αn k i - α i)) *
            (cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + α i)) * (Dn k x : ℂ)) =
            cis (∑ i, u i * (coefficients v 0 (H_ℍ x) i + αn k i)) *
              (Real.exp (-H_ℍ x (dirTest (vShift k)) -
                energy QuantumZipper.H (vShift k) / 2) : ℂ) := fun x => by
          rw [← mul_assoc, hDn_eq k x]
          congr 1
          unfold cis; rw [← Complex.exp_add]; congr 1
          rw [← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
          congr 2; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hfac, hDn_eq k]
        have hint_k : Integrable (fun x => Real.exp (-H_ℍ x (dirTest (vShift k)) -
            energy QuantumZipper.H (vShift k) / 2)) J := by
          have h1 := (memLp_tiltDensity hXH.gaussian hXH.measurable hXH.centered (σ k)).integrable one_le_two
          have hm := QuantumZipper.CameronMartin.measurable_tiltDensity hXH.gaussian hXH.measurable (σ k)
          have h2 := (integrable_map_measure hm.aestronglyMeasurable hH_meas.aemeasurable).1 h1
          exact h2.congr (ae_of_all _ fun x => hDn_eq k x)
        -- Use `hPT_J` directly via `A' x := if x ∈ Ev' then A x ∪ ⋃ i, tsupport (v i) else A x`,
        -- which equals `A` `J`-a.e. since `Ev' =ᵐ[J] Ev`!
        let A' : DiskPair → Set ℂ := fun x => if x ∈ Ev' then A x ∪ ⋃ i : Fin n, tsupport (v i : ℂ → ℝ) else A x
        have hPT_J_A' : ProjectionTest J (readSigma J recd) H_ℍ 0 A' := by
          intro m w hw t
          filter_upwards [hPT_J m w hw t, hEv'_ae] with x h1 h2 hsupp
          have hAeq : A' x = A x := by
            dsimp only [A']
            by_cases hx : x ∈ Ev'
            · rw [if_pos hx]
              have hxEv : x ∈ Ev := h2.mp hx
              exact union_eq_left.2 (iUnion_subset hxEv)
            · rw [if_neg hx]
          rw [hAeq] at hsupp
          exact h1 hsupp
        refine projectionTest_tilt_finite hread_le hH_meas hPT_J_A' v hv_orth
          (vShift k) u hint_k hBEv fun x hx i => ?_
        dsimp only [A']; rw [if_pos hx.2]
        exact subset_union_right.trans' (subset_iUnion (fun i : Fin n => tsupport (v i : ℂ → ℝ)) i)
      have hLHS := hαn_lim.mul hl1
      rw [one_mul] at hLHS
      have hRHS := hl2.const_mul (charGaussian 0 (∑ i, (u i) ^ 2))
      have heq_lim := tendsto_nhds_unique (hLHS.congr hfin_eq) hRHS
      simpa only [hcoeff_h', one_mul] using heq_lim
    -- Conclude `condExp Jv' Q (...) =ᵐ[Q] charGaussian 0 (∑ u_i²)` on `Ev'` (hence on `Ev`)!
    have hgoal_rw : Q[fun y => cis (∑ i, u i * coefficients v (o.word.mean q) (h' y) i) | Jv'] =
        Q[fun y => cis (∑ i, u i * coefficients v (o.word.mean q) (h' y) i) | Jv] := by rw [hJv_eq]
    change ∀ᵐ ω ∂Q, (∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ A ω) →
      Q[fun y => cis (∑ i, u i * coefficients v (o.word.mean q) (h' y) i) | Jv'] ω =
        charGaussian 0 (∑ i, (u i) ^ 2)
    rw [hgoal_rw]
    have hY_int : Integrable (fun x => cis (∑ i, u i * coefficients v (o.word.mean q) (h' x) i)) Q :=
      (integrable_const (1 : ℝ)).mono'
        ((((Continuous.measurable (show Continuous cis from by unfold cis; fun_prop))).comp
          (Finset.measurable_sum _ fun i _ => measurable_const.mul
            ((measurable_pi_apply i).comp ((N4_1.measurable_coefficients v (o.word.mean q)).comp
              (measurable_tiltedFieldOfShift o q C uShift hz_pos))))).aestronglyMeasurable)
        (ae_of_all _ fun _ => by simp only [cis, Complex.norm_exp_ofReal_mul_I, le_rfl])
    have hce_eq : (fun x => Ev'.indicator (Q[fun y => cis (∑ i, u i * coefficients v (o.word.mean q) (h' y) i) | Jv]) x) =ᵐ[Q]
        Ev'.indicator (fun _ => charGaussian 0 (∑ i, (u i) ^ 2)) := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hJv_le
        (fun s hs _ => (integrable_condExp.indicator (hJv_le _ hEv'_Jv)).integrableOn)
        (fun s hs _ => ((integrable_const _).indicator (hJv_le _ hEv'_Jv)).integrableOn)
        (fun s hs _ => ?_)
        (stronglyMeasurable_condExp.indicator hEv'_Jv).aestronglyMeasurable
        (stronglyMeasurable_const.indicator hEv'_Jv).aestronglyMeasurable
      rw [setIntegral_indicator (hJv_le _ hEv'_Jv), setIntegral_indicator (hJv_le _ hEv'_Jv),
        setIntegral_condExp hJv_le hY_int (hs.inter hEv'_Jv),
        setIntegral_const, Complex.real_smul, mul_comm, hQ_int_eq s hs, setIntegral_const,
        Complex.real_smul, mul_one]
    have hEv'_aeQ : Ev' =ᵐ[Q] Ev := hEquiv.1.ae_eq hEv'_ae
    filter_upwards [hce_eq, hEv'_aeQ] with x hx hmem_eq hmem
    have hx' : x ∈ Ev' := hmem_eq.mpr hmem
    simpa [indicator_of_mem hx'] using hx
  -- Clause 2: tower property of `hPT_Q` for a single `η : HTest`!
  refine ⟨hPT_Q, fun η => ?_⟩
  by_cases hE0 : energy QuantumZipper.H η = 0
  · -- `energy H η = 0` implies `η = 0`, so both sides are `1`!
    have hη0 : η = 0 := by
      have hgrad := N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
        η.tsupport_subset η.tsupport_subset
      have hpair0 : dirPair (points hWin) η η = 0 := by
        unfold dirPair
        have h2 : (η : ℂ → ℝ) + (η : ℂ → ℝ) = (2 : ℝ) • (η : ℂ → ℝ) := by funext z; simp; ring
        rw [h2]
        have hsc : energy QuantumZipper.H ((2 : ℝ) • (η : ℂ → ℝ)) = 4 * energy QuantumZipper.H η := by
          unfold energy QuantumZipper.dirichletEnergyOn
          have : ∀ z, ‖fderiv ℝ ((2 : ℝ) • (η : ℂ → ℝ)) z‖ ^ 2 = 4 * ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2 := fun z => by
            rw [fderiv_const_smul (η.contDiff.differentiable (by simp) z), norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; norm_num
          simp_rw [this, integral_const_mul]; ring
        change (energy QuantumZipper.H ((2 : ℝ) • (η : ℂ → ℝ)) - energy QuantumZipper.H η - energy QuantumZipper.H η) / 2 = 0
        rw [hsc, hE0]; ring
      rw [hpair0] at hgrad
      have hcv0 : QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest η) = 0 :=
        inner_self_eq_zero.1 hgrad
      have h0 : ∀ z, η z = 0 := fun z => by
        -- `∫ η * ψ = ⟪covVec (dirTest η), covVec ψ⟫ = 0` for all `ψ : HTest`, so `η = 0`!
        by_contra hne
        have hint0 : ∫ w, η w * η w = 0 := by
          rw [← N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H subset_rfl
            η.tsupport_subset η, hcv0, inner_zero_left]
        have hcont : Continuous (fun w => η w * η w) := η.continuous.mul η.continuous
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun w => mul_self_nonneg (η w))
          (hcont.integrable_of_hasCompactSupport (η.hasCompactSupport.mul_left))).1 hint0
        have heq0 : (fun w => η w * η w) = fun _ => 0 :=
          (hcont.ae_eq_iff_eq (μ := volume) continuous_const).1 hae0
        exact hne (mul_self_eq_zero.1 (congrFun heq0 z))
      ext z; exact h0 z
    have hdt0 : dirTest η = 0 := by
      rw [hη0]; ext z; rw [dirTest_apply, N2_2Integrand.negLap_eq ((0 : HTest).contDiff.of_le (by simp))]
      simp [show ((0 : HTest) : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
    simp only [hdt0, map_zero, mul_zero, integral_zero, neg_zero, hE0, cis, charGaussian,
      Complex.ofReal_zero, zero_mul, zero_div, sub_self, Complex.exp_zero]
    have hreadQ_le : readSigma Q recd ≤ Prod.instMeasurableSpace := hread_eq.symm ▸ hread_le
    have hce1 : Q[fun _ : DiskPair => (1 : ℂ) | readSigma Q recd] = fun _ => (1 : ℂ) :=
      condExp_const hreadQ_le (1 : ℂ)
    exact ae_of_all _ fun x _ => by simpa [hce1] using (Complex.exp_zero).symm
  · have hEpos : 0 < energy QuantumZipper.H η := lt_of_le_of_ne
      (mul_nonneg (by positivity) (setIntegral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)))
      (Ne.symm hE0)
    let cE := Real.sqrt (energy QuantumZipper.H η)
    have hcE : 0 < cE := Real.sqrt_pos.2 hEpos
    let v : Fin 1 → HTest := fun _ => cE⁻¹ • η
    have hv_orth : OrthonormalTests v := by
      intro i j
      fin_cases i; fin_cases j
      simp only [↓reduceIte]
      rw [← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
        (v 0).tsupport_subset (v 0).tsupport_subset]
      have hdt_smul : dirTest (v 0) = cE⁻¹ • dirTest η := by
        have h := dirTest_sub_sum (0 : HTest) (fun _ : Fin 1 => η) (fun _ => -cE⁻¹)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_smul,
          sub_neg_eq_add, zero_add] at h
        have h0 : dirTest (0 : HTest) = 0 := by
          ext z; rw [dirTest_apply, N2_2Integrand.negLap_eq ((0 : HTest).contDiff.of_le (by simp))]
          simp [show ((0 : HTest) : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
        simpa [h0, v] using h
      rw [hdt_smul]
      change ⟪N2_2Integrand.covL QuantumZipper.isOpen_H subset_rfl (cE⁻¹ • dirTest η),
        N2_2Integrand.covL QuantumZipper.isOpen_H subset_rfl (cE⁻¹ • dirTest η)⟫ = 1
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      change cE⁻¹ * (cE⁻¹ * ⟪QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest η),
        QuantumZipper.Thm11Asm.covVec QuantumZipper.H (dirTest η)⟫) = 1
      rw [N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
        η.tsupport_subset η.tsupport_subset]
      have hdp_self : dirPair (points hWin) η η = energy QuantumZipper.H η := by
        unfold dirPair
        have h2 : (η : ℂ → ℝ) + (η : ℂ → ℝ) = (2 : ℝ) • (η : ℂ → ℝ) := by funext z; simp; ring
        rw [h2]
        have hsc : energy QuantumZipper.H ((2 : ℝ) • (η : ℂ → ℝ)) = 4 * energy QuantumZipper.H η := by
          unfold energy QuantumZipper.dirichletEnergyOn
          have : ∀ z, ‖fderiv ℝ ((2 : ℝ) • (η : ℂ → ℝ)) z‖ ^ 2 = 4 * ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2 := fun z => by
            rw [fderiv_const_smul (η.contDiff.differentiable (by simp) z), norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; norm_num
          simp_rw [this, integral_const_mul]; ring
        change (energy QuantumZipper.H ((2 : ℝ) • (η : ℂ → ℝ)) - energy QuantumZipper.H η - energy QuantumZipper.H η) / 2 = energy QuantumZipper.H η
        rw [hsc]; ring
      rw [hdp_self, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hEpos.le, inv_mul_cancel₀ hEpos.ne']
    have hpt1 := hPT_Q 1 v hv_orth (fun _ => cE)
    -- Apply tower property from `readSigma Q recd ⊔ observed (remainder v ...)` down to `readSigma Q recd`
    have hdt_smul : dirTest (v 0) = cE⁻¹ • dirTest η := by
      have h := dirTest_sub_sum (0 : HTest) (fun _ : Fin 1 => η) (fun _ => -cE⁻¹)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_smul,
        sub_neg_eq_add, zero_add] at h
      have h0 : dirTest (0 : HTest) = 0 := by
        ext z; rw [dirTest_apply, N2_2Integrand.negLap_eq ((0 : HTest).contDiff.of_le (by simp))]
        simp [show ((0 : HTest) : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
      simpa [h0, v] using h
    have hsum_eq : ∀ y, ∑ i : Fin 1, cE * coefficients v (o.word.mean q) (h' y) i =
        H_ℍ y (dirTest η) + ∫ z, uShift z * dirTest η z := fun y => by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coefficients]
      have hsub : h' y - regular hWin (o.word.mean q) =
          H_ℍ y + regular hWin (uShift) := by
        dsimp only [h', tiltedFieldOfShift]; abel
      rw [hsub, hdt_smul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hcE.ne',
        ContinuousLinearMap.add_apply, N25_2.regular_apply hloc_sh]
    -- `tsupport (v 0) = tsupport η`
    have hts_v : tsupport (v 0 : ℂ → ℝ) = tsupport (η : ℂ → ℝ) := by
      change tsupport (fun z : ℂ => cE⁻¹ • η z) = tsupport (η : ℂ → ℝ)
      refine Subset.antisymm (tsupport_smul_subset_right (fun _ => cE⁻¹) (η : ℂ → ℝ)) ?_
      have hinv : (η : ℂ → ℝ) = fun z => cE • (cE⁻¹ • η z) := by
        ext z; simp [smul_eq_mul, mul_inv_cancel_left₀ hcE.ne']
      conv_lhs => rw [hinv]
      exact tsupport_smul_subset_right (fun _ => cE) _
    -- Tower property on the `readSigma Q recd`-measurable set `Eη'` equal `Q`-a.e. to `{x | tsupport η ⊆ A x}`!
    let Kη : Set ℂ := o.f '' tsupport (η : ℂ → ℝ)
    have hKη_comp : IsCompact Kη :=
      η.hasCompactSupport.image_of_continuousOn (ho.1.continuousOn.mono η.tsupport_subset)
    have hKη_D : Kη ⊆ IGBlueprint.D := by
      rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (ho.2.mapsTo (η.tsupport_subset hz))
    obtain ⟨Eη', hEη'_mJ, hEη'_aeJ⟩ := exists_readSigma_subset_dom hq hv.1.1 hDS hτ hKη_comp hKη_D
    have hEη'_mQ : MeasurableSet[readSigma Q recd] Eη' := hread_eq.symm ▸ hEη'_mJ
    have hEη'_aeQ : Eη' =ᵐ[Q] {x : DiskPair | tsupport (η : ℂ → ℝ) ⊆ A x} := by
      refine (hEquiv.1.ae_eq hEη'_aeJ).trans (ae_of_all _ fun x => ?_)
      simp only [eq_iff_iff, mem_setOf_eq, Kη, A]
      exact ⟨fun hsub z hz => ⟨η.tsupport_subset hz, hsub ⟨z, hz, rfl⟩⟩,
        fun hsub _ ⟨z, hz, hfz⟩ => by subst hfz; exact (hsub hz).2⟩
    let sh := ∫ z, uShift z * dirTest η z
    have hY1_int : Integrable (fun y => cis (H_ℍ y (dirTest η) + sh)) Q :=
      (integrable_const (1 : ℝ)).mono'
        ((((Continuous.measurable (show Continuous cis from by unfold cis; fun_prop))).comp
          (((N25_2.measurable_eval (dirTest η)).comp hH_meas).add_const sh)).aestronglyMeasurable)
        (ae_of_all _ fun _ => by simp only [cis, Complex.norm_exp_ofReal_mul_I, le_rfl])
    have hY0_int : Integrable (fun y => cis (H_ℍ y (dirTest η))) Q :=
      (integrable_const (1 : ℝ)).mono'
        ((((Continuous.measurable (show Continuous cis from by unfold cis; fun_prop))).comp
          ((N25_2.measurable_eval (dirTest η)).comp hH_meas)).aestronglyMeasurable)
        (ae_of_all _ fun _ => by simp only [cis, Complex.norm_exp_ofReal_mul_I, le_rfl])
    have hreadQ_le : readSigma Q recd ≤ Prod.instMeasurableSpace := hread_eq.symm ▸ hread_le
    have hJv1_le : readSigma Q recd ⊔ observed (remainder v (o.word.mean q) ∘ h') ≤ Prod.instMeasurableSpace :=
      sup_le hreadQ_le ((N4_1.measurable_remainder v (o.word.mean q)).comp
        (measurable_tiltedFieldOfShift o q C uShift hz_pos)).comap_le
    have hce_sum : (fun x => Eη'.indicator (Q[fun y => cis (H_ℍ y (dirTest η) + sh) | readSigma Q recd]) x) =ᵐ[Q]
        Eη'.indicator (fun _ => charGaussian 0 (energy QuantumZipper.H η)) := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hreadQ_le
        (fun s hs _ => (integrable_condExp.indicator (hreadQ_le _ hEη'_mQ)).integrableOn)
        (fun s hs _ => ((integrable_const _).indicator (hreadQ_le _ hEη'_mQ)).integrableOn)
        (fun s hs _ => ?_)
        (stronglyMeasurable_condExp.indicator hEη'_mQ).aestronglyMeasurable
        (stronglyMeasurable_const.indicator hEη'_mQ).aestronglyMeasurable
      rw [setIntegral_indicator (hreadQ_le _ hEη'_mQ), setIntegral_indicator (hreadQ_le _ hEη'_mQ),
        setIntegral_condExp hreadQ_le hY1_int (hs.inter hEη'_mQ)]
      have hsE_sup : MeasurableSet[readSigma Q recd ⊔ observed (remainder v (o.word.mean q) ∘ h')] (s ∩ Eη') :=
        (@MeasurableSpace.le_def DiskPair (readSigma Q recd) _).1 le_sup_left (s ∩ Eη') (hs.inter hEη'_mQ)
      rw [← setIntegral_condExp hJv1_le hY1_int hsE_sup]
      have hcongr : ∀ᵐ x ∂Q, x ∈ s ∩ Eη' →
          Q[fun y => cis (H_ℍ y (dirTest η) + sh) | readSigma Q recd ⊔ observed (remainder v (o.word.mean q) ∘ h')] x =
          charGaussian 0 (energy QuantumZipper.H η) := by
        filter_upwards [hpt1, hEη'_aeQ] with x hx1 hmem_eq hx
        have hsub : ∀ i : Fin 1, tsupport (v i : ℂ → ℝ) ⊆ A x := fun i => by
          fin_cases i; rw [hts_v]; exact hmem_eq.mp hx.2
        have hx1' := hx1 hsub
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          cE, Real.sq_sqrt hEpos.le] at hx1'
        rw [show (fun y => cis (cE * coefficients v (o.word.mean q) (h' y) 0)) =
            fun y => cis (H_ℍ y (dirTest η) + sh) from funext fun y => by
              have := hsum_eq y; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
              exact congrArg cis this] at hx1'
        exact hx1'
      exact setIntegral_congr_ae (hreadQ_le _ (hs.inter hEη'_mQ)) hcongr
    have hfac_ce : Q[fun y => cis (H_ℍ y (dirTest η) + sh) | readSigma Q recd] =ᵐ[Q]
        fun x => cis sh * Q[fun y => cis (H_ℍ y (dirTest η)) | readSigma Q recd] x := by
      have he : (fun y => cis (H_ℍ y (dirTest η) + sh)) =
          cis sh • fun y => cis (H_ℍ y (dirTest η)) := funext fun y => by
        change cis (H_ℍ y (dirTest η) + sh) = cis sh * cis (H_ℍ y (dirTest η))
        rw [N21_2.cis_add, mul_comm]
      rw [he]
      exact condExp_smul (cis sh) (fun y => cis (H_ℍ y (dirTest η))) (readSigma Q recd)
    filter_upwards [hce_sum, hfac_ce, hEη'_aeQ] with x hx hfx hmem_eq hmem
    have hx' : x ∈ Eη' := hmem_eq.mpr hmem
    simp only [indicator_of_mem hx'] at hx
    rw [hfx] at hx
    have hinv : cis (-sh) * cis sh = 1 := by
      rw [← N21_2.cis_add, neg_add_cancel]; simp [cis]
    have hmul := congrArg (fun z : ℂ => cis (-sh) * z) hx
    rw [← mul_assoc, hinv, one_mul] at hmul
    rw [hmul]
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring


/-- **Main Cameron–Martin tilt theorem**: constructs `Q ~ J` on `DiskPair` such that
`tiltedField` has unconditional law `o.word.field q` and retains `ProjectionTest`
(hence the shifted `dirTest` conditional character) at every `RecordStop` of `Radial.past`. -/
theorem exists_tilted_measure {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) :
    let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    let H_ℍ := pulledCentered o q C hz_pos
    let h' := tiltedField o q b C hz_pos
    ∃ Q : Measure DiskPair,
      IsProbabilityMeasure Q ∧ Equivalent Q J ∧ Q.map h' = o.word.field q ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ →
        let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
        let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
        ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A ∧
        ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
          condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y (dirTest η))) x =
            charGaussian (-∫ z, openingShift o q b z * dirTest η z) (energy QuantumZipper.H η) := by
  exact exists_tilted_measure_of_shift hq hv hDS (openingShift o q b)
    (openingShiftTest o q b hv.2.1 hv.2.2.1)
    (locallyIntegrableOn_openingShift hv.2.1 hv.2.2.1 q b)
    (openingShiftTest_spec o q b hv.2.1 hv.2.2.1)

end IGBlueprint.Lib.N24_1
