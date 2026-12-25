import IGBlueprint.Lib.PrintedR4AGoKernel
import IGBlueprint.Lib.PrintedR4AGoGauss
import IGBlueprint.Lib.PrintedR4ACanon
import IGBlueprint.Lib.PrintedR4APSide
import IGBlueprint.Lib.N1_2Stage

/-!
# The characteristic function of the ordinary field in a window, under the tilted law

For one window of the countable family, the law of the ordinary coupling tilted by the field on the test
function of `K` gives the field moved by the mirror term less `K` the same conditional characteristic
functional of the stopped drive as the singular line has.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate ContDiff
open QuantumZipper (H fwdHull fwdMap logDerivFwd)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Ito LQGMetric ProbabilityTheory

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ} {κ α β : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ}

/-- The functional of the state path is the characteristic functional of the singular line. -/
theorem canonVal_eq_singular (f : C(ℝ≥0, DState nL nR)) (r : ℝ≥0) (φ : TestOn upperHalfPlaneOpens)
    (hz : z ∈ H \ fwdHull (drvC f r) r) (hφ : Disjoint (tsupport φ) (fwdHull (drvC f r) r)) :
    canonVal κ α β 1 ρL ρR z φ (f, r)
      = cexp (I * ((∫ y, singularMean κ α β (drvC f r) r (stateExt κ ρL ρR (f r)) z y * φ y : ℝ) : ℂ)
          - (loewnerGreenEnergy (drvC f r) r φ : ℂ) / 2) := by
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hcont := continuous_drvC f r
  have h0 := drvC_zero f r
  have he : loewnerGreenEnergy (drvC f r) r φ = canonEnergy (f, r) φ := by
    simp only [loewnerGreenEnergy, canonEnergy]
  have hm : (∫ y, singularMean κ α β (drvC f r) r (stateExt κ ρL ρR (f r)) z y * φ y)
      = ∫ w, canonMean κ α β ρL ρR z (f, r) w * φ w := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ tsupport φ
    swap
    · simp only [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hwa : w ∈ H \ fwdHull (drvC f r) r :=
      ⟨φ.tsupport_subset hw, disjoint_left.1 hφ hw⟩
    have hld : logDerivFwd (drvC f r) r w = -quotInt (drvC f r) r w w := by
      rw [quotInt_eq _ hr, logDerivFwd]
      simp only [sq]
    have hq : quotLog (drvC f r) r z w = -quotInt (drvC f r) r z w := by
      rw [quotInt_eq _ hr, quotLog_eq hcont h0 hr hz hwa]
    refine congrArg (· * φ w) ?_
    simp only [singularMean, couplingMean, canonMean, hq, hld]
  simp only [canonVal, hm, he, Complex.ofReal_one, one_pow, mul_one, one_mul]

/-- **The kernel of one window.** The ordinary field `h`, the drive stopped at the times `σ n` and the
window `(l, m)`: there is an equivalent probability under which the field moved by the mirror term less
`K` has the characteristic functional of the singular line, on the events of the stopped drive where the
hull lies in the window. -/
theorem exists_tilt_kernel_window {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {u0 : ℂ → ℝ} {C : ℝ}
    (hu0 : ContinuousOn u0 H) (hu0b : ∀ y ∈ H, |u0 y| ≤ C)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (hhm : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun o => h o φ)
    {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)} {σ : ℕ → Ω → ℝ≥0} (mY : ∀ n, Measurable (Y n))
    (mσ : ∀ n, Measurable (σ n)) (n : ℕ) {l : List (ℚ × ℚ)} {m : ℕ} {K : ℂ → ℝ}
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m))
    (𝒢 : {m : MeasurableSpace Ω // m ≤ mΩ})
    (hS𝒢 : ∀ G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)), MeasurableSet G →
      MeasurableSet[𝒢.1] ((fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G))
    (hopt : ∀ χ : TestOn upperHalfPlaneOpens, ∀ᵐ o ∂P,
      Disjoint (tsupport χ) (fwdHull (drvC (Y n o) (σ n o)) (σ n o)) →
      (P[fun o' => cexp (I * (h o' χ : ℂ)) | 𝒢.1]) o
        = cexp (I * ((∫ y, couplingMean κ (drvC (Y n o) (σ n o)) (σ n o)
              (stateExt κ ρL ρR (Y n o (σ n o))) y * χ y : ℝ) : ℂ)
            - (((1 / 2 : ℝ) * loewnerGreenEnergy (drvC (Y n o) (σ n o)) (σ n o) χ : ℝ) : ℂ))) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ (φ : TestOn upperHalfPlaneOpens) (G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
        MeasurableSet G →
        (∀ s ∈ G, Disjoint (tsupport φ) (fwdHull (drvC s.1 (s.2 n)) (s.2 n)) ∧
          fwdHull (drvC s.1 (s.2 n)) (s.2 n) ⊆ winC z l m ∧
          z ∈ H \ fwdHull (drvC s.1 (s.2 n)) (s.2 n)) →
        ∫ o in (fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G,
            cexp (I * ((h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y : ℝ) : ℂ)) ∂Q
          = ∫ o in (fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G,
              canonVal κ α β 1 ρL ρR z φ (Y n o, σ n o) ∂Q := by
  have hψ : ContDiff ℝ ∞ (testOf K) := contDiff_testOf hK.smooth
  have hψc : HasCompactSupport (testOf K) := hasCompactSupport_testOf hK.supp
  obtain ⟨Yf, ns, hYm, hns, hYl⟩ := exists_field_limit hu0 hu0b hX hψ hψc
  have hv0c : Continuous (rpath (0 : ℝ≥0 → ℝ)) := by
    have : rpath (0 : ℝ≥0 → ℝ) = fun _ => 0 := by
      funext s
      simp [rpath]
    rw [this]
    exact continuous_const
  have hull0 : fwdHull (rpath (0 : ℝ≥0 → ℝ)) ((0 : ℝ≥0) : ℝ) ⊆ winC z l m := by
    have : rpath (0 : ℝ≥0 → ℝ) = fun _ => 0 := by
      funext s
      simp [rpath]
    rw [this, NNReal.coe_zero, IGBlueprint.Lib.N1_2.fwdHull_zero_eq le_rfl]
    intro w hw
    exfalso
    simp only [IGBlueprint.Lib.N1_2.seg, Real.sqrt_zero, mul_zero, mem_setOf_eq] at hw
    linarith [hw.2.1, hw.2.2]
  obtain ⟨⟨M, R, hflow0⟩, -⟩ := flow_hyps_of_window hK hv0c hull0
  set w0r : ℝ := flowPair (rpath (0 : ℝ≥0 → ℝ)) ((0 : ℝ≥0) : ℝ) (testOf K) (testOf K) with hw0r
  set E : ℕ → ℝ := fun k => loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0)
    (cutTest (ns k) (testOf K) hψ hψc) with hE
  have hsq : ∀ k, MemLp (fun o => h o (cutTest (ns k) (testOf K) hψ hψc)
        - ∫ y, u0 y * cutTest (ns k) (testOf K) hψ hψc y) 2 P ∧
      ∫ o, (h o (cutTest (ns k) (testOf K) hψ hψc)
        - ∫ y, u0 y * cutTest (ns k) (testOf K) hψ hψc y) ^ 2 ∂P = E k :=
    fun k => integral_sq_zbgff hX _
  have hE0 : ∀ k, 0 ≤ E k := fun k => (hsq k).2 ▸ integral_nonneg fun _ => sq_nonneg _
  have hElim : Tendsto E atTop (𝓝 w0r) := by
    have h1 := (tendsto_flowPair_cutUp hψ hflow0 hv0c (NNReal.coe_nonneg 0)).comp
      (hns.tendsto_atTop.prodMk hns.tendsto_atTop)
    refine h1.congr fun k => ?_
    have h2 := hflow0.cutUp (ns k) hψ
    exact (loewnerGreenEnergy_eq_flowPair (cutTest (ns k) (testOf K) hψ hψc) h2).symm
  have hw0n : 0 ≤ w0r := ge_of_tendsto' hElim hE0
  set w0 : ℝ≥0 := w0r.toNNReal with hw0d
  have hw0 : Tendsto E atTop (𝓝 (w0 : ℝ)) := by
    rw [hw0d, Real.coe_toNNReal _ hw0n]
    exact hElim
  -- the limit is a centred Gaussian
  have hlaw : P.map Yf = gaussianReal 0 w0 := by
    set X : ℕ → Ω → ℝ := fun k o => h o (cutTest (ns k) (testOf K) hψ hψc)
      - ∫ y, u0 y * cutTest (ns k) (testOf K) hψ hψc y with hXd
    have hXm : ∀ k, Measurable (X k) := fun k => hX.measurable _
    have hXlaw : ∀ k, P.map (X k) = gaussianReal 0 (E k).toNNReal := by
      intro k
      have hg : HasGaussianLaw (X k) P := hX.gaussian.hasGaussianLaw_eval _
      have hc : ∫ o, X k o ∂P = 0 := hX.centered _
      have hv : Var[X k; P] = E k := by
        rw [variance_of_integral_eq_zero (hXm k).aemeasurable hc]
        exact (hsq k).2
      rw [hg.map_eq_gaussianReal, hc, hv]
    refine map_eq_gaussianReal_of_ae_tendsto hXm hYm hXlaw ?_ hYl
    exact (continuous_real_toNNReal.tendsto _).comp hw0 |>.trans_eq (by
      rw [Real.toNNReal_coe])
  obtain ⟨-, hQ⟩ := tilt_of_gaussian hYm hlaw
  set dens : Ω → ℝ≥0∞ := fun o => ENNReal.ofReal (Real.exp (Yf o - w0 / 2)) with hdens
  have hdm : Measurable dens := ((hYm.sub_const _).exp).ennreal_ofReal
  refine ⟨P.withDensity dens, hQ, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hdm.aemeasurable (ae_of_all _ fun o => by
      simp only [hdens, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _), fun φ G hG hGs => ?_⟩
  set S : Ω → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) := fun o => (Y n o, fun k => σ (min k n) o) with hS
  have hEm : MeasurableSet[𝒢.1] (S ⁻¹' G) := hS𝒢 G hG
  have hsn : ∀ o, (S o).2 n = σ n o := fun o => by simp only [hS, min_self]
  have hfacts : ∀ o ∈ S ⁻¹' G,
      Disjoint (tsupport φ) (fwdHull (drvC (Y n o) (σ n o)) (σ n o)) ∧
        fwdHull (drvC (Y n o) (σ n o)) (σ n o) ⊆ winC z l m ∧
        z ∈ H \ fwdHull (drvC (Y n o) (σ n o)) (σ n o) := by
    intro o ho
    have := hGs (S o) ho
    rwa [hsn] at this
  have hk := condExp_tilted_singular (α := α) (β := β) (z := z) (l := l) (m := m) (K := K)
    (G := 𝒢.1) (P := P) 𝒢.2 (κ := κ) hu0 hu0b hX hK hYm hns hψ hψc hYl hw0
    (v := fun o => drvC (Y n o) (σ n o)) (r := fun o => (σ n o : ℝ))
    (u := fun o => stateExt κ ρL ρR (Y n o (σ n o))) hEm
    (fun o => continuous_drvC _ _) (fun o => drvC_zero _ _) (fun o => NNReal.coe_nonneg _)
    (fun o => (extension_stateExt _).1) φ (fun o ho => (hfacts o ho).1)
    (fun o ho => (hfacts o ho).2.1) (fun o ho => (hfacts o ho).2.2)
    (fun χ => (hopt χ).mono fun o ho _ hd => ho hd)
  have := hQ
  set f : Ω → ℂ := fun o => cexp (I * ((h o φ + ∫ y, (mirrorPart α β z y - K y) * φ y : ℝ) : ℂ))
    with hf
  have hfm : Measurable[mΩ] f :=
    (measurable_const.mul (Complex.measurable_ofReal.comp ((hhm φ).add_const _))).cexp
  have hfi : Integrable f (P.withDensity dens) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun o => by
      simp only [hf, mul_comm I, Complex.norm_exp_ofReal_mul_I, le_refl])
  rw [← setIntegral_condExp 𝒢.2 hfi hEm]
  refine setIntegral_congr_ae (𝒢.2 _ hEm) ?_
  filter_upwards [hk] with o ho hoE
  rw [ho hoE, canonVal_eq_singular _ _ _ (hfacts o hoE).2.2 (hfacts o hoE).1]

end IGBlueprint.PrintedIV.R4A
