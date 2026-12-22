import IGBlueprint.Lib.N34_2_DriverNoise
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N21_3GreenRad
import IGBlueprint.Lib.N21_3Avg
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N20_2ColD
import InteractingSLE.GFF.LocalSets.SubdomainCov

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

open QuantumZipper (zeroGFFTestCov)
open InteractingSLE (upperHalfPlaneOpens)

/-- A nonnegative radial test of mass one in a small disc. -/
theorem exists_radial_test {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ b : DiskTest, (∀ z, 0 ≤ b z) ∧ (∀ z : ℂ, δ < ‖z‖ → b z = 0) ∧
      (∀ z : ℂ, z ∈ tsupport b → z ∈ closedBall (0 : ℂ) δ) ∧
      (∀ (c : Circle) (y : ℂ), b (c * y) = b y) ∧ ∫ z, b z = 1 := by
  set b0 : ℂ → ℝ := fun z => Real.smoothTransition (1 - Complex.normSq z / δ ^ 2) with hb0
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hzero (z : ℂ) (hz : δ < ‖z‖) : b0 z = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : δ ^ 2 ≤ Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ hδ.le hz.le 2
    have h2 : (1 : ℝ) ≤ Complex.normSq z / δ ^ 2 := (one_le_div hδ2).2 h1
    linarith
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b0 := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => Complex.normSq z := by
      have h2 : (fun z : ℂ => Complex.normSq z) =
          fun z => Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
        funext z
        simp [Complex.normSq_apply]
      rw [h2]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (h1.div_const _))
  have hsupp : tsupport b0 ⊆ closedBall (0 : ℂ) δ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hz (hzero z (not_le.1 h))
  have hcomp : HasCompactSupport b0 :=
    (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hnonneg (z : ℂ) : 0 ≤ b0 z := Real.smoothTransition.nonneg _
  have hb00 : b0 0 ≠ 0 := by
    have : b0 0 = 1 := by
      simp [hb0, Real.smoothTransition.one_of_one_le]
    rw [this]
    exact one_ne_zero
  have hpos : 0 < ∫ z, b0 z :=
    hsmooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp hnonneg hb00
  set N : ℝ := ∫ z, b0 z with hN
  set b1 : ℂ → ℝ := fun z => N⁻¹ * b0 z with hb1
  have hsupp1 : tsupport b1 ⊆ closedBall (0 : ℂ) δ :=
    (tsupport_mul_subset_right (f := fun _ => N⁻¹) (g := b0)).trans hsupp
  have hD : closedBall (0 : ℂ) δ ⊆ (dWin : Set ℂ) := by
    intro z hz
    change z ∈ interior (ball (0 : ℂ) 1)
    rw [isOpen_ball.interior_eq]
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt hδ1
  let b : DiskTest := ⟨b1, contDiff_const.mul hsmooth,
    (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport _) hsupp1,
    hsupp1.trans hD⟩
  refine ⟨b, fun z => mul_nonneg (inv_nonneg.2 hpos.le) (hnonneg z), fun z hz => ?_,
    fun z hz => hsupp1 hz, fun c y => ?_, ?_⟩
  · change N⁻¹ * b0 z = 0
    rw [hzero z hz, mul_zero]
  · change N⁻¹ * Real.smoothTransition (1 - Complex.normSq (c * y) / δ ^ 2) =
      N⁻¹ * Real.smoothTransition (1 - Complex.normSq y / δ ^ 2)
    rw [Complex.normSq_mul, Circle.normSq_coe, one_mul]
  · change ∫ z, N⁻¹ * b0 z = 1
    rw [integral_const_mul, ← hN, inv_mul_cancel₀ hpos.ne']

/-- Koebe: a fixed small disc survives up to time `t`. -/
theorem closedBall_subset_dom (r : Radial) (hW : Continuous r.W) (t : ℝ≥0) :
    closedBall (0 : ℂ) (Real.exp (-(t : ℝ)) / 8) ⊆ r.dom t := by
  have hW' : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hD : (D : Set ℂ) = ball (0 : ℂ) 1 := rfl
  have h := IGBlueprint.Lib.KoebeAreaBound.ball_subset_image_quarter
    (f := radialInv r.W t) (hD ▸ IGBlueprint.Lib.radialInv_differentiableOn hW')
    (hD ▸ IGBlueprint.Lib.RadGen.injOn_radialInv hW')
  have h0 : radialInv r.W t 0 = 0 := IGBlueprint.Lib.radialInv_zero hW'
  have h1 : ‖deriv (radialInv r.W t) 0‖ = Real.exp (-(t : ℝ)) := by
    rw [(IGBlueprint.Lib.radialInv_hasDerivAt_zero hW').deriv, Complex.norm_exp]
    simp
  rw [h0, h1, ← hD, (IGBlueprint.Lib.RadGen.bijOn_radialInv hW').image_eq] at h
  refine (closedBall_subset_ball ?_).trans h
  have := Real.exp_pos (-(t : ℝ))
  linarith

/-- The variance of a radial test of mass one in the surviving domain. -/
theorem variance_dom (r : Radial) (hW : Continuous r.W) (t : ℝ≥0) (b : DiskTest)
    (a : LQGMetric.TestOn upperHalfPlaneOpens) (hab : ∀ z, a z = b (z - 2 * Complex.I))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.exp (-(t : ℝ)) / 8) (hb0 : ∀ z, 0 ≤ b z)
    (hsupp : ∀ z : ℂ, δ < ‖z‖ → b z = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (hb1 : ∫ z, b z = 1) (c : ℝ)
    (φ : DiskTest) (hφ : ∀ z, φ z = c * b z) :
    zeroGFFTestCov (r.dom t) φ φ =
      c ^ 2 * (zeroGFFTestCov upperHalfPlaneOpens a a - (Real.log 4 + t)) := by
  have hW' : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  set sh : ℂ := 2 * Complex.I with hsh
  have hopen : IsOpen (r.dom t) := IGBlueprint.Lib.RadGen.isOpen_radialDomain hW'
  let U : Opens ℂ := ⟨(fun z => z - sh) ⁻¹' r.dom t, hopen.preimage (continuous_sub_right _)⟩
  have hdomD : r.dom t ⊆ ball (0 : ℂ) 1 := fun z hz => IGBlueprint.Lib.N20_2.mem_D_of_mem hz
  have hUH : (U : Set ℂ) ⊆ QuantumZipper.H :=
    IGBlueprint.Lib.N21_3.preimage_sub_shiftH_subset_H hdomD
  set ψ : ℂ → ℂ := fun z => r.g t (z - sh) with hψdef
  have hbij : BijOn (r.g t) (r.dom t) (ball (0 : ℂ) 1) :=
    (IGBlueprint.Lib.RadGen.bijOn_radialInv hW').symm
      (IGBlueprint.Lib.RadGen.invOn_radial hW').symm
  have hψ : SupercriticalConformalCovariance.IsConformalBijection ψ U (ball 0 1) := by
    refine ⟨fun z hz => ?_, hbij.comp (IGBlueprint.Lib.N21_3.bijOn_sub_preimage (r.dom t) sh)⟩
    have h1 : DifferentiableAt ℂ (r.g t) (z - sh) :=
      (IGBlueprint.Lib.N21_1Pair.radialMap_deriv_inverse hW' hz).differentiableAt
    exact (h1.comp z (differentiableAt_id.sub_const sh)).differentiableWithinAt
  have hg0 : r.g t 0 = 0 := IGBlueprint.Lib.RadGen.radialMap_zero hW'
  have hψz : ψ sh = 0 := by
    change r.g t (sh - sh) = 0
    rw [sub_self, hg0]
  have hd : deriv ψ sh = (Real.exp t : ℂ) := by
    have h1 := IGBlueprint.Lib.RadGen.hasDerivAt_radialMap_zero hW'
    have h2 : HasDerivAt ψ (Real.exp t : ℂ) sh := by
      have h3 : HasDerivAt (r.g t) (Real.exp t : ℂ) (sh - sh) := by
        rw [sub_self]
        exact h1
      exact h3.comp_sub_const sh sh
    exact h2.deriv
  have hball : closedBall (0 : ℂ) δ ⊆ r.dom t :=
    (closedBall_subset_closedBall hδ).trans (closedBall_subset_dom r hW t)
  have hB : closedBall sh δ ⊆ (U : Set ℂ) := by
    intro z hz
    refine hball ?_
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hz
  have hasupp (x : ℂ) (hx : δ < ‖x - sh‖) : a x = 0 := by
    rw [hab]
    exact hsupp _ hx
  have htsupp : tsupport a ⊆ (U : Set ℂ) := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans hB
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hasupp x (not_le.1 h))
  let aU : LQGMetric.TestOn U := ⟨a, a.contDiff, a.hasCompactSupport, htsupp⟩
  have haU : ⇑aU = ⇑a := rfl
  have hid := IGBlueprint.Lib.N21_3.zeroGFFTestCov_sub_eq_log_confRadius_radial (U := U) hUH hψ
    hψz hδ0 hB aU (fun x => by rw [haU, hab]; exact hb0 _) (fun x hx => hasupp x hx)
    (fun c' y => by
      rw [haU, hab, hab, add_sub_cancel_left, add_sub_cancel_left]
      exact hrad c' y)
  have hmass : ∫ x, aU x = 1 := by
    rw [haU]
    have : ⇑a = fun z => b (z - sh) := funext hab
    rw [this, integral_sub_right_eq_self (fun z => b z) sh, hb1]
  have him : sh.im = 2 := by simp [hsh]
  have hnorm : ‖deriv ψ sh‖ = Real.exp t := by
    rw [hd, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hmass, him, hnorm, Real.log_exp, one_pow, one_mul, haU] at hid
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4] at hid
  have hsm := InteractingSLE.LocalSets.zeroGFFTestCov_smul_self (V := (U : Set ℂ)) U.isOpen hUH c a
  have htr := IGBlueprint.Lib.N21_3.zeroGFFTestCov_translate (r.dom t) sh (a := φ) φ.continuous
  have hfun : (fun z => φ (z - sh)) = ⇑(c • a) := by
    funext z
    rw [hφ]
    change c * b (z - sh) = c * a z
    rw [hab]
  change zeroGFFTestCov (U : Set ℂ) (fun z => φ (z - sh)) (fun z => φ (z - sh)) =
    zeroGFFTestCov (r.dom t) φ φ at htr
  rw [hfun, hsm] at htr
  rw [← htr]
  congr 1
  linarith

/-- The harmonic mean of the reciprocal word at the target. -/
theorem survivorMean_reciprocal_zero (r : Radial) (hW : Continuous r.W) (w v ρ q b C : ℝ)
    (t : ℝ≥0) :
    r.survivorMean (CircleWord.reciprocal w v ρ) q b C t 0 =
      C - 1 / Real.sqrt q * r.W t - ρ / (2 * Real.sqrt q) * r.V 0 t + b * t := by
  have hW' : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hl : logRatio (r.dom t) (r.g t) t 0 = ((t : ℝ) : ℂ) :=
    (IGBlueprint.Lib.N21_1Pair.radialMap_logRatio_spec hW').2.1
  have hd : logDeriv (r.dom t) (r.g t) t 0 = ((t : ℝ) : ℂ) :=
    (IGBlueprint.Lib.N21_1Pair.radialMap_logDeriv_spec hW').2.1
  have hg : r.g t 0 = 0 := IGBlueprint.Lib.RadGen.radialMap_zero hW'
  have hcut : r.atCut (CircleWord.reciprocal w v ρ) t =
      CircleWord.reciprocal (r.W t) (r.V 0 t) ρ := rfl
  rw [Radial.survivorMean, hg, hl, hd, hcut, IGBlueprint.Lib.N21_3.harmonic_reciprocal_zero]
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero, sub_zero]

/-- The unstopped past as a sigma-algebra on pairs. -/
def pastSpace (s : ℝ≥0) : MeasurableSpace DiskPair :=
  observed fun x : DiskPair => x.1.past s

/-- 34.2, card 20 from the stopped transforms at constant times. -/
theorem center_of_stop (p : Seed) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hc : ∀ᵐ x ∂M, let r := x.1
      w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧ r.frozen w)
    (h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record w t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean w p.q p.b (p.C+p.P) t) φ)
          (greenCov (x.1.dom t) φ φ))
    (s t : ℝ≥0) (hst : s ≤ t) (u : ℝ) :
    condExp (observed (fun x : DiskPair => x.1.past s)) M
        (fun x => cis (u * (driver p t x - driver p s x))) =ᵐ[M]
      fun _ => charGaussian 0 (u^2 * ((t:ℝ) - s)) := by
  obtain ⟨x0, hx0⟩ := hc.exists
  set w0 : ℝ := x0.1.W 0
  set v0 : ℝ := x0.1.V 0 0
  have hw : w = CircleWord.reciprocal w0 v0 p.ρ := hx0.1
  have hgood : ∀ᵐ x ∂M, Continuous x.1.W ∧ x.1.W 0 = w0 ∧ x.1.V 0 0 = v0 := by
    filter_upwards [hc] with x hx
    have h : CircleWord.reciprocal w0 v0 p.ρ = CircleWord.reciprocal (x.1.W 0) (x.1.V 0 0) p.ρ :=
      hw ▸ hx.1
    have h1 := congrArg CircleWord.w h
    have h2 := congrArg CircleWord.data h
    simp only [CircleWord.reciprocal, List.cons.injEq, Prod.mk.injEq, and_true] at h1 h2
    exact ⟨hx.2.1, h1.symm, h2.symm⟩
  -- the radial test
  set δ : ℝ := Real.exp (-(t : ℝ)) / 8 with hδdef
  have hδ : 0 < δ := div_pos (Real.exp_pos _) (by norm_num)
  have hδ1 : δ < 1 := by
    have : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    rw [hδdef]
    linarith
  have hδs : δ ≤ Real.exp (-(s : ℝ)) / 8 := by
    have : Real.exp (-(t : ℝ)) ≤ Real.exp (-(s : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 hst))
    rw [hδdef]
    linarith
  obtain ⟨b, hb0, hbsupp, hbts, hbrad, hb1⟩ := exists_radial_test hδ hδ1
  -- the same test moved into the half plane
  set sh : ℂ := 2 * Complex.I with hsh
  have hasm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => b (z - sh) :=
    b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hats : tsupport (fun z => b (z - sh)) ⊆ closedBall sh δ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hbsupp _ (not_le.1 h))
  have haH : closedBall sh δ ⊆ (upperHalfPlaneOpens : Set ℂ) := by
    intro z hz
    have h1 : z ∈ (fun z => z - sh) ⁻¹' ball (0 : ℂ) 1 := by
      change z - sh ∈ ball (0 : ℂ) 1
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      exact (mem_closedBall.1 hz).trans_lt hδ1
    exact IGBlueprint.Lib.N21_3.preimage_sub_shiftH_subset_H Subset.rfl h1
  let a : LQGMetric.TestOn upperHalfPlaneOpens := ⟨fun z => b (z - sh), hasm,
    (isCompact_closedBall sh δ).of_isClosed_subset (isClosed_tsupport _) hats,
    hats.trans haH⟩
  -- the test of mass `-u`
  let φ : DiskTest := (-u) • b
  have hφ (z : ℂ) : φ z = (-u) * b z := rfl
  have hφts : tsupport φ ⊆ closedBall (0 : ℂ) δ := by
    have h1 : tsupport (fun z => (-u) * b z) ⊆ tsupport b :=
      tsupport_mul_subset_right (f := fun _ => -u) (g := b)
    exact h1.trans hbts
  set G : ℝ := zeroGFFTestCov upperHalfPlaneOpens a a - Real.log 4 with hG
  set K : ℝ := p.C + p.P - (w0 + p.ρ / 2 * v0) / Real.sqrt p.q with hK
  set const : ℝ≥0 → ℂ := fun τ =>
    Complex.exp (Complex.I * ((-u * K : ℝ) : ℂ) - ((u^2 * (G - τ) : ℝ) : ℂ) / 2) with hconst
  set Z : DiskPair → ℂ := fun y => cis (y.2 φ) with hZ
  have hZm : Measurable Z := by
    have h1 : Measurable fun y : DiskPair => y.2 φ :=
      (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
    exact Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp h1).mul_const _)
  have hZi : Integrable Z M := by
    refine Integrable.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [hZ]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hcisB (τ : ℝ≥0) (x : DiskPair) :
      cis (u * driver p τ x) = Complex.exp (Complex.I * ((u * driver p τ x : ℝ) : ℂ)) := by
    unfold cis
    rw [mul_comm]
  -- the transform at one time
  have hat (τ : ℝ≥0) (hτt : τ ≤ t) (hτ : δ ≤ Real.exp (-(τ : ℝ)) / 8) :
      condExp (readSigma M (fun x : DiskPair => x.1.record w τ)) M Z =ᵐ[M]
        fun x => const τ * cis (u * driver p τ x) := by
    filter_upwards [h19 τ φ, hgood] with x hx hg
    have hball : closedBall (0 : ℂ) δ ⊆ x.1.dom τ :=
      (closedBall_subset_closedBall hτ).trans (closedBall_subset_dom x.1 hg.1 τ)
    rw [hZ, hx (hφts.trans hball)]
    have hW' : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ : ℝ)) :=
      (hg.1.comp continuous_real_toNNReal).continuousOn
    have hopen : IsOpen (x.1.dom τ) := IGBlueprint.Lib.RadGen.isOpen_radialDomain hW'
    have hmean : against (x.1.survivorMean w p.q p.b (p.C+p.P) τ) φ =
        -u * (K - driver p τ x) := by
      have hharm := IGBlueprint.Lib.N21_1Pair.survivorMean_harmonic x.1 hg.1 w p.q p.b
        (p.C+p.P) τ
      have hmv := IGBlueprint.Lib.N21_3.integral_mul_radial hopen hharm (z := 0) hball
        (a := b) b.continuous (fun y hy => hbsupp y (by rwa [sub_zero] at hy))
        (fun c y => by rw [zero_add, zero_add]; exact hbrad c y)
      rw [hb1, mul_one] at hmv
      have h0 : x.1.survivorMean w p.q p.b (p.C+p.P) τ 0 = K - driver p τ x := by
        rw [hw, survivorMean_reciprocal_zero x.1 hg.1, hK]
        unfold driver
        rw [hg.2.1, hg.2.2]
        ring
      unfold against
      rw [← h0, ← hmv, ← integral_const_mul]
      congr 1
      funext z
      rw [hφ]
      ring
    have hvar : greenCov (x.1.dom τ) φ φ = u^2 * (G - τ) := by
      have h := variance_dom x.1 hg.1 τ b a (fun z => rfl) hδ.le hτ hb0 hbsupp hbrad hb1
        (-u) φ hφ
      change zeroGFFTestCov (x.1.dom τ) φ φ = _
      rw [h, hG]
      ring
    rw [hmean, hvar, hconst]
    unfold charGaussian
    rw [hcisB, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- conditioning on the past
  have hpast : Measurable fun x : DiskPair => x.1.past s := (measurable_past s).comp measurable_fst
  change condExp (pastSpace s) M (fun x => cis (u * (driver p t x - driver p s x))) =ᵐ[M] _
  have hPle : pastSpace s ≤ (inferInstance : MeasurableSpace DiskPair) := hpast.comap_le
  have hPG (τ : ℝ≥0) (hsτ : s ≤ τ) :
      (pastSpace s) ≤ readSigma M (fun x : DiskPair => x.1.record w τ) := by
    intro A hA
    have hA' := hPle A hA
    obtain ⟨C, hC, rfl⟩ := hA
    refine MeasurableSpace.measurableSet_generateFrom ⟨hA', ?_⟩
    refine ⟨(fun x : DiskPair => x.1.record w τ) ⁻¹'
      ((fun z => clipPast s z.2.1) ⁻¹' C),
      ⟨_, ((measurable_clipPast s).comp measurable_snd.fst) hC, rfl⟩, ae_of_all _ fun x => ?_⟩
    change x.1.past s ∈ C ↔ clipPast s (x.1.past τ) ∈ C
    rw [← past_clip x.1 hsτ]
  have hGle (τ : ℝ≥0) :
      readSigma M (fun x : DiskPair => x.1.record w τ) ≤
        (inferInstance : MeasurableSpace DiskPair) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hdriverm : Measurable[(pastSpace s)] (driver p s) := by
    have h1 : driver p s = driverRead p s ∘ fun x : DiskPair => x.1.past s :=
      funext fun x => driver_eq_read p s x
    rw [h1]
    exact (measurable_driverRead p s).comp (comap_measurable _)
  have hdm (τ : ℝ≥0) : Measurable (driver p τ) := by
    have h1 : driver p τ = driverRead p τ ∘ fun x : DiskPair => x.1.past τ :=
      funext fun x => driver_eq_read p τ x
    rw [h1]
    exact (measurable_driverRead p τ).comp ((measurable_past τ).comp measurable_fst)
  have hcism (v : ℝ) : Continuous fun y : ℝ => cis (v * y) := by
    unfold cis
    fun_prop
  have hcisn (y : ℝ) : ‖cis y‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  have hcisi (τ : ℝ≥0) : Integrable (fun x => cis (u * driver p τ x)) M :=
    Integrable.of_bound ((hcism u).measurable.comp (hdm τ)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (hcisn _).le)
  have htower (τ : ℝ≥0) (hsτ : s ≤ τ) (hτt : τ ≤ t) (hτ : δ ≤ Real.exp (-(τ : ℝ)) / 8) :
      condExp (pastSpace s) M Z =ᵐ[M] fun x => const τ * condExp (pastSpace s) M (fun x => cis (u * driver p τ x)) x := by
    refine (condExp_condExp_of_le (hPG τ hsτ) (hGle τ)).symm.trans ?_
    refine (condExp_congr_ae (hat τ hτt hτ)).trans ?_
    exact condExp_smul (const τ) (fun x => cis (u * driver p τ x)) (pastSpace s)
  have hsm : StronglyMeasurable[(pastSpace s)] fun x => cis (u * driver p s x) :=
    ((hcism u).measurable.comp hdriverm).stronglyMeasurable
  have hselfs : condExp (pastSpace s) M (fun x => cis (u * driver p s x)) =
      fun x => cis (u * driver p s x) :=
    condExp_of_stronglyMeasurable hPle hsm (hcisi s)
  have h1 := (htower s le_rfl hst hδs).symm.trans (htower t hst le_rfl le_rfl)
  rw [hselfs] at h1
  -- remove the phase at time `s`
  have hsm' : StronglyMeasurable[(pastSpace s)] fun x => cis (-u * driver p s x) :=
    ((hcism (-u)).measurable.comp hdriverm).stronglyMeasurable
  have hprod : (fun x => cis (u * (driver p t x - driver p s x))) =
      (fun x => cis (-u * driver p s x)) * fun x => cis (u * driver p t x) := by
    funext x
    rw [Pi.mul_apply]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun x => cis (u * (driver p t x - driver p s x))) M :=
    Integrable.of_bound ((hcism u).measurable.comp
      ((hdm t).sub (hdm s))).aestronglyMeasurable 1 (ae_of_all _ fun x => (hcisn _).le)
  rw [hprod] at hint
  have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := M)
    (ContinuousLinearMap.mul ℝ ℂ) hsm' hint (hcisi t)
  simp only [ContinuousLinearMap.mul_apply'] at hpull
  change condExp (pastSpace s) M ((fun x => cis (-u * driver p s x)) *
      fun x => cis (u * driver p t x)) =ᵐ[M]
    (fun x => cis (-u * driver p s x)) *
      condExp (pastSpace s) M (fun x => cis (u * driver p t x)) at hpull
  rw [← hprod] at hpull
  refine hpull.trans ?_
  filter_upwards [h1] with x hx
  have hne : const t ≠ 0 := Complex.exp_ne_zero _
  have hratio : const s = const t * charGaussian 0 (u^2 * ((t:ℝ) - s)) := by
    rw [hconst]
    unfold charGaussian
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : condExp (pastSpace s) M (fun x => cis (u * driver p t x)) x =
      charGaussian 0 (u^2 * ((t:ℝ) - s)) * cis (u * driver p s x) := by
    refine mul_left_cancel₀ hne ?_
    rw [← hx, hratio]
    ring
  rw [Pi.mul_apply, h2]
  have h3 : cis (-u * driver p s x) * cis (u * driver p s x) = 1 := by
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [mul_left_comm, h3, mul_one]

end IGBlueprint.Lib.N34_2
