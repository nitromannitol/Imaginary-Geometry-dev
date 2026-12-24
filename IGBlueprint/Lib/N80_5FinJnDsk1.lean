import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N80_5FinJnRay1
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.Lib.N80_5FinJnRay2
import IGBlueprint.Lib.N80_5FinJnStb
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2StripPoisson
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N21_2PointTestCov
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N15_1Simple
import QuantumZipper.Proofs.GFF.K3.GreenLower3
import SupercriticalConformalCovariance.ZBConformal.Pullback
import SupercriticalConformalCovariance.ZBConformal.Covariance
import SupercriticalConformalCovariance.Reversal.Inverse

/-! # Node 80.5: `DiskLimit` (1 of 4)

Taken over from the other group, `80.5/P21_diskLimit.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

section Gff

open LQGMetric QuantumZipper

theorem tendsto_dualNormSq {V : ℕ → Set ℂ} {W : Set ℂ} (hmono : Monotone V) (hsub : ∀ n, V n ⊆ W)
    (hex : ∀ C, IsCompact C → C ⊆ W → ∀ᶠ n in atTop, C ⊆ V n) (μ : Measure ℂ) :
    Tendsto (fun n => dualNormSq (V n) (zeroSpace (V n)) μ) atTop (𝓝 (dualNormSq W (zeroSpace W) μ)) := by
  have hm : Monotone fun n => dualNormSq (V n) (zeroSpace (V n)) μ := fun a b h =>
    IGBlueprint.Lib.N21_2Fin.dualNormSq_domain_mono (hmono h) μ
  have e : ⨆ n, dualNormSq (V n) (zeroSpace (V n)) μ = dualNormSq W (zeroSpace W) μ := by
    refine le_antisymm (iSup_le fun n => IGBlueprint.Lib.N21_2Fin.dualNormSq_domain_mono (hsub n) μ)
      (iSup₂_le fun f hf => ?_)
    obtain ⟨n, hn⟩ := (hex (tsupport f) hf.1.2.1 hf.1.2.2).exists
    have hE : dirichletEnergyOn (V n) f = dirichletEnergyOn W f :=
      (IGBlueprint.Lib.N21_3.dirichletEnergyOn_eq_energyC hn).trans
        (IGBlueprint.Lib.N21_3.dirichletEnergyOn_eq_energyC hf.1.2.2).symm
    have hf' : f ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f} :=
      ⟨⟨hf.1.1, hf.1.2.1, hn⟩, hE ▸ hf.2⟩
    refine le_trans ?_ (le_iSup _ n)
    rw [← hE]
    exact le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f}) =>
      ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (V n) g)) f hf'
  exact e ▸ tendsto_atTop_iSup hm

theorem dualNormSq_add_lt_top (D : Set ℂ) (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : dualNormSq D (zeroSpace D) μ < ⊤) (hν : dualNormSq D (zeroSpace D) ν < ⊤) :
    dualNormSq D (zeroSpace D) (μ + ν) < ⊤ := by
  refine lt_of_le_of_lt (b := 2 * dualNormSq D (zeroSpace D) μ + 2 * dualNormSq D (zeroSpace D) ν)
    (iSup₂_le fun f hf => ?_) ?_
  swap
  · exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hμ, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hν⟩
  have hi : ∀ κ : Measure ℂ, IsFiniteMeasure κ → Integrable f κ := fun κ _ =>
    hf.1.1.continuous.integrable_of_hasCompactSupport hf.1.2.1
  have hle : ∀ κ : Measure ℂ, ENNReal.ofReal ((∫ x, f x ∂κ) ^ 2 / dirichletEnergyOn D f)
      ≤ dualNormSq D (zeroSpace D) κ := fun κ =>
    le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace D | 0 < dirichletEnergyOn D f}) =>
      ENNReal.ofReal ((∫ x, g x ∂κ) ^ 2 / dirichletEnergyOn D g)) f hf
  have hE : 0 < dirichletEnergyOn D f := hf.2
  rw [integral_add_measure (hi μ inferInstance) (hi ν inferInstance)]
  set a := ∫ x, f x ∂μ
  set b := ∫ x, f x ∂ν
  have key : (a + b) ^ 2 / dirichletEnergyOn D f ≤
      2 * (a ^ 2 / dirichletEnergyOn D f) + 2 * (b ^ 2 / dirichletEnergyOn D f) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) hE.le
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right (hle μ) _) (mul_le_mul_right (hle ν) _)

theorem tendsto_dualCov {V : ℕ → Set ℂ} {W : Set ℂ} (hmono : Monotone V) (hsub : ∀ n, V n ⊆ W)
    (hex : ∀ C, IsCompact C → C ⊆ W → ∀ᶠ n in atTop, C ⊆ V n) (μ ν : Measure ℂ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : dualNormSq W (zeroSpace W) μ < ⊤) (hν : dualNormSq W (zeroSpace W) ν < ⊤) :
    Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop (𝓝 (dualCov W (zeroSpace W) μ ν)) := by
  have h : ∀ κ : Measure ℂ, dualNormSq W (zeroSpace W) κ < ⊤ →
      Tendsto (fun n => (dualNormSq (V n) (zeroSpace (V n)) κ).toReal) atTop
        (𝓝 (dualNormSq W (zeroSpace W) κ).toReal) := fun κ hκ =>
    (ENNReal.tendsto_toReal hκ.ne).comp (tendsto_dualNormSq hmono hsub hex κ)
  exact (((h _ (dualNormSq_add_lt_top W μ ν hμ hν)).sub (h μ hμ)).sub (h ν hν)).div_const 2

theorem tendsto_zeroGFFTestCov {V : ℕ → Set ℂ} {W : TopologicalSpace.Opens ℂ} (hmono : Monotone V)
    (hsub : ∀ n, V n ⊆ (W : Set ℂ)) (hex : ∀ C, IsCompact C → C ⊆ (W : Set ℂ) → ∀ᶠ n in atTop, C ⊆ V n)
    (hW : ZBAdmissible W) (f g : TestOn W) :
    Tendsto (fun n => zeroGFFTestCov (V n) f g) atTop (𝓝 (zeroGFFTestCov W f g)) := by
  have h : ∀ μ ν : Measure ℂ, IsAdmissibleDual W (zeroSpace W) μ → IsAdmissibleDual W (zeroSpace W) ν →
      Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop (𝓝 (dualCov W (zeroSpace W) μ ν)) := by
    intro μ ν hμ hν
    have := hμ.1
    have := hν.1
    exact tendsto_dualCov hmono hsub hex μ ν hμ.2.2 hν.2.2
  exact (((h _ _ (hW f).1 (hW g).1).sub (h _ _ (hW f).1 (hW g).2)).sub (h _ _ (hW f).2 (hW g).1)).add
    (h _ _ (hW f).2 (hW g).2)

theorem integral_cis_gffLaw {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (φ : Test U) :
    ∫ k, cis (k φ) ∂gffLaw U m =
      cis (∫ z, m z * φ z) * Complex.exp (-(zeroGFFTestCov U φ φ : ℂ) / 2) := by
  have hZ := (IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hU hm).process
  have hP := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hU hm
  set X : Fld U → ℝ := fun k => (k - regular U m) φ with hX
  have hXm : Measurable X := hZ.measurable φ
  have hg : HasGaussianLaw X (gffLaw U m) := hZ.gaussian.hasGaussianLaw_eval φ
  have hmean : ∫ k, X k ∂gffLaw U m = 0 := hZ.centered φ
  have hvar : Var[X; gffLaw U m] = zeroGFFTestCov U φ φ := by
    rw [← covariance_self hXm.aemeasurable]
    exact hZ.covariance_eq φ φ
  have hsplit : ∀ k : Fld U, cis (k φ) = cis (∫ z, m z * φ z) * cis (X k) := by
    intro k
    have e : k φ = (∫ z, m z * φ z) + X k := by
      have : X k = k φ - regular U m φ := rfl
      rw [this, IGBlueprint.Lib.N25_2.regular_apply hm]
      ring
    unfold cis
    rw [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : ∫ k, cis (X k) ∂gffLaw U m = Complex.exp (-(zeroGFFTestCov U φ φ : ℂ) / 2) := by
    have h1 : ∫ k, cis (X k) ∂gffLaw U m = charFun ((gffLaw U m).map X) 1 := by
      rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
      simp [cis, mul_comm]
    have h0 : 0 ≤ zeroGFFTestCov U φ φ := hvar ▸ variance_nonneg _ _
    rw [h1, hg.map_eq_gaussianReal, hmean, hvar, charFun_gaussianReal]
    congr 1
    rw [Real.coe_toNNReal _ h0]
    push_cast
    ring
  simp only [hsplit]
  rw [integral_const_mul, hc]

end Gff

section Strip

open Complex

private theorem sinh_lower {y : ℝ} (hy : 1 ≤ y) : Real.exp y / 4 ≤ Real.sinh y := by
  have h1 : Real.exp (-y) ≤ Real.exp y / 2 := by
    have h2 : 2 ≤ Real.exp y := by
      have := Real.add_one_le_exp y; linarith
    have h3 : Real.exp (-y) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  rw [Real.sinh_eq]; linarith

/-- The integral of `g (x + iθ) e^{-k (x + iθ)}` over a period does not depend on `x`. -/
private theorem coeff_const {L : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | z.re ∈ Ioo (-L) 0})
    (hper : ∀ z : ℂ, z.re ∈ Ioo (-L) 0 → g (z + 2 * π * I) = g z) (k : ℤ) {x y : ℝ}
    (hx : x ∈ Ioo (-L) 0) (hy : y ∈ Ioo (-L) 0) :
    ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (x + θ * I))) =
      ∫ θ in (0:ℝ)..2 * π, g (y + θ * I) * cexp (-(k * (y + θ * I))) := by
  set f : ℂ → ℂ := fun z => g z * cexp (-(k * z)) with hf
  have hsub : ∀ z : ℂ, z ∈ (uIcc x y ×ℂ uIcc 0 (2 * π)) → z.re ∈ Ioo (-L) 0 := by
    intro z hz
    exact ordConnected_Ioo.uIcc_subset hx hy hz.1
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x : ℂ) (y + (2 * π : ℝ) * I)
    (by
      intro z hz
      have hz' : z.re ∈ Ioo (-L) 0 := hsub z (by simpa using hz)
      have ho : IsOpen {z : ℂ | z.re ∈ Ioo (-L) 0} := isOpen_Ioo.preimage continuous_re
      exact (((hg z hz').differentiableAt (ho.mem_nhds hz')).mul
        (by fun_prop)).differentiableWithinAt)
  have e1 : ((x : ℂ)).re = x := ofReal_re x
  have e2 : ((x : ℂ)).im = 0 := ofReal_im x
  have e3 : ((y : ℂ) + (2 * π : ℝ) * I).re = y := by simp
  have e4 : ((y : ℂ) + (2 * π : ℝ) * I).im = 2 * π := by simp
  rw [e1, e2, e3, e4] at H
  have htop : (∫ t in x..y, f (t + (2 * π : ℝ) * I)) = ∫ t in x..y, f (t + (0:ℝ) * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : ((t : ℂ)).re ∈ Ioo (-L) 0 := by
      rw [ofReal_re]; exact ordConnected_Ioo.uIcc_subset hx hy ht
    have h1 : g (t + (2 * π : ℝ) * I) = g t := by
      have := hper t ht'
      push_cast
      exact this
    have h2 : cexp (-(k * (t + (2 * π : ℝ) * I))) = cexp (-(k * t)) := by
      rw [show -((k:ℂ) * (t + (2 * π : ℝ) * I)) = -(k * t) + ((-k : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hf, h1, h2, ofReal_zero, zero_mul, add_zero]
  rw [htop, sub_self, zero_add, sub_eq_zero] at H
  have := smul_right_injective ℂ I_ne_zero H
  exact this.symm

/-- **A long strip.** If `g` is holomorphic and `2πi`-periodic on `-L < re < 0`, has `re g ≤ -re`,
its real part tends to zero uniformly at `re = 0` and `g` tends to zero at `0`, then for `L` large
`g` extends across `re = 0` and is small on `-M < re < M`. -/
theorem strip_decay {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ L0 : ℝ, ∀ L, L0 ≤ L → ∀ g : ℂ → ℂ,
      DifferentiableOn ℂ g {z | z.re ∈ Ioo (-L) 0} →
      (∀ z : ℂ, z.re ∈ Ioo (-L) 0 → g (z + 2 * π * I) = g z) →
      (∀ z : ℂ, z.re ∈ Ioo (-L) 0 → (g z).re ≤ -z.re) →
      (∀ η > 0, ∃ δ > 0, ∀ z : ℂ, z.re ∈ Ioo (-δ) 0 → |(g z).re| ≤ η) →
      Tendsto g (𝓝[{z | z.re ∈ Ioo (-L) 0}] 0) (𝓝 0) →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {z | z.re ∈ Ioo (-M) M} ∧
        EqOn h g {z | z.re ∈ Ioo (-M) 0} ∧ ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖h z‖ ≤ ε := by
  have hlim : Tendsto (fun T : ℝ => 32 * T * Real.exp (-(T - M)) / (1 - Real.exp (-(T - M))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(T - M))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact tendsto_atTop_add_const_right atTop (-M) tendsto_id
    have h2 : Tendsto (fun T : ℝ => 32 * T * Real.exp (-(T - M))) atTop (𝓝 0) := by
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (32 * Real.exp M)
      rw [mul_zero] at h3
      refine h3.congr fun T => ?_
      rw [pow_one, show -(T - M) = M + -T by ring, Real.exp_add]; ring
    have h4 := h2.div (h1.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
    simp only [Pi.div_def, sub_zero, div_one] at h4
    exact h4
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((hlim.eventually_lt_const hε).and
    ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop (M + 1))))
  refine ⟨2 * T0, fun L hL g hg hper hre hunif h0 => ?_⟩
  set T := L / 2 with hTdef
  obtain ⟨hsmall, hT1, hTM⟩ := hT0 T (by rw [hTdef]; linarith)
  have hTL : T < L := by rw [hTdef]; linarith
  have h2π : (0:ℝ) < 2 * π := by positivity
  set S : Set ℂ := {z | z.re ∈ Ioo (-L) 0} with hS
  have hline : ∀ x ∈ Ioo (-L) 0, Continuous fun θ : ℝ => g (x + θ * I) := by
    intro x hx
    refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
    simp [hS, hx.1, hx.2]
  have hx0 : -T ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
  set A : ℤ → ℂ := fun k => ∫ θ in (0:ℝ)..2 * π, g ((-T : ℝ) + θ * I) *
    cexp (-(k * ((-T : ℝ) + θ * I))) with hA
  -- the coefficients at any abscissa
  have hcoef : ∀ (k : ℤ), ∀ x ∈ Ioo (-L) 0,
      ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (θ * I))) = A k * cexp (k * x) := by
    intro k x hx
    have h1 := coeff_const hg hper k hx hx0
    change _ = A k at h1
    rw [← h1, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  -- the Fourier coefficients of the real part
  have hrecoef : ∀ (k : ℤ), ∀ x ∈ Ioo (-L) 0,
      ∫ θ in (0:ℝ)..2 * π, ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I))) =
        (A k * cexp (k * x) + (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2 := by
    intro k x hx
    have hc := hline x hx
    have h1 : ∫ θ in (0:ℝ)..2 * π, (starRingEnd ℂ) (g (x + θ * I)) * cexp (-(k * (θ * I))) =
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x)) := by
      have h2 := congrArg (starRingEnd ℂ) (hcoef (-k) x hx)
      rw [map_mul, ← Complex.exp_conj, intervalIntegral.integral_of_le h2π.le,
        ← integral_conj, ← intervalIntegral.integral_of_le h2π.le] at h2
      have e : (starRingEnd ℂ) (((-k : ℤ) : ℂ) * (x : ℂ)) = -(k * x) := by
        rw [map_mul, map_intCast, conj_ofReal]; push_cast; ring
      rw [e] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [map_mul, ← Complex.exp_conj]
      congr 2
      rw [map_neg, map_mul, map_mul, map_intCast, conj_ofReal, conj_I]; push_cast; ring
    have i1 : IntervalIntegrable (fun θ : ℝ => g (x + θ * I) * cexp (-(k * (θ * I)))) volume 0 (2 * π) :=
      (hc.mul (by fun_prop)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (starRingEnd ℂ) (g (x + θ * I)) * cexp (-(k * (θ * I))))
        volume 0 (2 * π) := ((continuous_conj.comp hc).mul (by fun_prop)).intervalIntegrable _ _
    rw [← hcoef k x hx, ← h1, ← intervalIntegral.integral_add i1 i2,
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [re_eq_add_conj]; ring
  -- the real part tends to zero uniformly, so its coefficients do
  have hrezero : ∀ k : ℤ, Tendsto (fun x : ℝ => ∫ θ in (0:ℝ)..2 * π,
      ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))) (𝓝[<] 0) (𝓝 0) := by
    intro k
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hb⟩ := hunif (η / (4 * π)) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with x hx
    have h1 : ‖∫ θ in (0:ℝ)..2 * π, ((g (x + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))‖ ≤
        η / (4 * π) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        show -((k:ℂ) * (θ * I)) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hb _ (by simpa using hx)
    rw [dist_zero_right]
    refine h1.trans_lt ?_
    rw [sub_zero, abs_of_pos h2π]
    have : η / (4 * π) * (2 * π) = η / 2 := by
      field_simp; ring
    rw [this]; linarith
  have hsum0 : ∀ k : ℤ, A k + (starRingEnd ℂ) (A (-k)) = 0 := by
    intro k
    have h1 : Tendsto (fun x : ℝ => (A k * cexp (k * x) +
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2) (𝓝[<] 0)
        (𝓝 ((A k + (starRingEnd ℂ) (A (-k))) / 2)) := by
      have hc : Continuous fun x : ℝ => (A k * cexp (k * x) +
          (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2 := by fun_prop
      have := hc.tendsto 0
      simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => (A k * cexp (k * x) +
        (starRingEnd ℂ) (A (-k)) * cexp (-(k * x))) / 2) (𝓝[<] 0) (𝓝 0) := by
      refine (hrezero k).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -L < 0 by linarith [hx0.1, hx0.2])] with x hx
      exact hrecoef k x hx
    have := tendsto_nhds_unique h1 h2
    exact (div_eq_zero_iff.1 this).resolve_right two_ne_zero
  -- the mean of the real part is zero
  have hmean : ∀ x ∈ Ioo (-L) 0, ∫ θ in (0:ℝ)..2 * π, (g (x + θ * I)).re = 0 := by
    intro x hx
    have h1 := hrecoef 0 x hx
    have h2 := hsum0 0
    simp only [neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one] at h1 h2
    rw [h2, zero_div, intervalIntegral.integral_ofReal] at h1
    exact_mod_cast h1
  have hL1 : ∀ x ∈ Ioo (-L) 0, ∫ θ in (0:ℝ)..2 * π, |(g (x + θ * I)).re| ≤ 4 * π * (-x) := by
    intro x hx
    have hc := continuous_re.comp (hline x hx)
    have h1 : ∫ θ in (0:ℝ)..2 * π, |(g (x + θ * I)).re| ≤
        ∫ θ in (0:ℝ)..2 * π, (2 * (-x) - (g (x + θ * I)).re) := by
      refine intervalIntegral.integral_mono_on h2π.le (hc.abs.intervalIntegrable _ _)
        ((continuous_const.sub hc).intervalIntegrable _ _) fun θ _ => ?_
      have h2 := hre (x + θ * I) (by simpa using hx)
      have h3 : ((x:ℂ) + θ * I).re = x := by simp
      rw [h3] at h2
      rw [abs_le]
      constructor <;> linarith [hx.2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun θ : ℝ => (g (x + θ * I)).re) volume 0 (2 * π) from
        hc.intervalIntegrable _ _), hmean x hx, intervalIntegral.integral_const] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [sub_zero, smul_eq_mul]; ring
  have hsinh : ∀ (k : ℤ), ‖A k‖ * |Real.sinh (k * T)| ≤ 4 * π * T := by
    intro k
    have h1 := hrecoef k (-T) hx0
    have h2 : (starRingEnd ℂ) (A (-k)) = -A k := by
      linear_combination hsum0 k
    rw [h2] at h1
    have h3 : (A k * cexp (k * (-T : ℝ)) + -A k * cexp (-(k * (-T : ℝ)))) / 2 =
        -(A k * ((Real.sinh (k * T) : ℝ) : ℂ)) := by
      rw [ofReal_sinh, Complex.sinh]
      push_cast
      rw [show (k:ℂ) * -(T:ℂ) = -((k:ℂ) * T) by ring, neg_neg]
      ring
    rw [h3] at h1
    have h4 : ‖∫ θ in (0:ℝ)..2 * π, ((g ((-T : ℝ) + θ * I)).re : ℂ) * cexp (-(k * (θ * I)))‖ ≤
        ∫ θ in (0:ℝ)..2 * π, |(g ((-T : ℝ) + θ * I)).re| := by
      refine (intervalIntegral.norm_integral_le_integral_norm h2π.le).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs,
        show -((k:ℂ) * (θ * I)) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    rw [h1, norm_neg, norm_mul, norm_real, Real.norm_eq_abs] at h4
    refine h4.trans ((hL1 (-T) hx0).trans (le_of_eq (by ring)))
  have hAk : ∀ k : ℤ, k ≠ 0 → ‖A k‖ ≤ 16 * π * T * Real.exp (-((k.natAbs : ℝ) * T)) := by
    intro k hk
    have hn : (1:ℝ) ≤ (k.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 hk
    have hn1 : 1 ≤ (k.natAbs : ℝ) * T := by nlinarith
    have habs : |Real.sinh (k * T)| = Real.sinh ((k.natAbs : ℝ) * T) := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos (show (0:ℝ) < T by linarith), Nat.cast_natAbs, Int.cast_abs]
    have h1 := hsinh k
    rw [habs] at h1
    have h2 := mul_le_mul_of_nonneg_left (sinh_lower hn1) (norm_nonneg (A k))
    have h3 := h2.trans h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    nlinarith
  -- the series
  set r : ℝ := Real.exp (-(T - M)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]; linarith
  set F : ℤ → ℂ → ℂ := fun k z => A k * cexp (k * z) / (2 * π) with hF
  set v : ℤ → ℝ := fun k => if k = 0 then 0 else 8 * T * r ^ k.natAbs with hv
  have hvsum : HasSum v (16 * T * r / (1 - r)) := by
    have hgeo : HasSum (fun n : ℕ => 8 * T * r ^ (n + 1)) (8 * T * r / (1 - r)) := by
      have := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (8 * T * r)
      rw [← div_eq_mul_inv] at this
      refine this.congr_fun fun n => ?_
      rw [pow_succ]; ring
    have h1 : HasSum (fun n : ℕ => v n) (8 * T * r / (1 - r)) := by
      have h2 : HasSum (fun n : ℕ => v ((n + 1 : ℕ) : ℤ)) (8 * T * r / (1 - r)) := by
        refine hgeo.congr_fun fun n => ?_
        have e : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hv, if_neg e, Int.natAbs_natCast]
      have h3 := (hasSum_nat_add_iff (f := fun n : ℕ => v n) 1).1 h2
      simpa [hv] using h3
    have h4 : HasSum (fun n : ℕ => v (-(n + 1 : ℤ))) (8 * T * r / (1 - r)) := by
      refine hgeo.congr_fun fun n => ?_
      have e : (-(n + 1 : ℤ)) ≠ 0 := by omega
      have e' : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      simp only [hv, if_neg e, e']
    have := h1.of_nat_of_neg_add_one h4
    convert this using 1
    ring
  have hFv : ∀ (k : ℤ), k ≠ 0 → ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖F k z‖ ≤ v k := by
    intro k hk z hz
    have h1 : ‖cexp (k * z)‖ ≤ Real.exp ((k.natAbs : ℝ) * M) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h2 : ((k:ℂ) * z).re = k * z.re := by simp
      rw [h2]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hz.1.le, hz.2.le⟩) (abs_nonneg _)
    have h3 : ‖F k z‖ = ‖A k‖ * ‖cexp (k * z)‖ / (2 * π) := by
      simp only [hF, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        RCLike.norm_ofNat]
    have h4 : v k = 8 * T * r ^ k.natAbs := by simp only [hv, if_neg hk]
    have h5 : r ^ k.natAbs = Real.exp (-((k.natAbs : ℝ) * T)) * Real.exp ((k.natAbs : ℝ) * M) := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h3, h4, h5, div_le_iff₀ h2π]
    refine (mul_le_mul (hAk k hk) h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  set u : ℤ → ℝ := fun k => v k + if k = 0 then ‖A 0‖ / (2 * π) else 0 with hu
  have husum : Summable u := by
    refine hvsum.summable.add (summable_of_ne_finset_zero (s := {0}) fun k hk => ?_)
    rw [Finset.mem_singleton] at hk
    rw [if_neg hk]
  have hFu : ∀ (k : ℤ) (z : ℂ), z.re ∈ Ioo (-M) M → ‖F k z‖ ≤ u k := by
    intro k z hz
    by_cases hk : k = 0
    · subst hk
      simp only [hu, hv, if_true, zero_add, hF, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
        norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, RCLike.norm_ofNat,
        le_refl]
    · simp only [hu, if_neg hk, add_zero]
      exact hFv k hk z hz
  have hopen : IsOpen {z : ℂ | z.re ∈ Ioo (-M) M} := isOpen_Ioo.preimage continuous_re
  have hFs : ∀ z : ℂ, z.re ∈ Ioo (-M) M → Summable fun k => F k z := fun z hz =>
    Summable.of_norm_bounded husum fun k => hFu k z hz
  set h : ℂ → ℂ := fun z => ∑' k, F k z with hhdef
  have hhd : DifferentiableOn ℂ h {z | z.re ∈ Ioo (-M) M} :=
    Complex.differentiableOn_tsum_of_summable_norm husum
      (fun k => (by simp only [hF]; fun_prop : Differentiable ℂ (F k)).differentiableOn) hopen
      (fun k w hw => hFu k w hw)
  -- the series is `g` on the left
  have hML : ∀ x : ℝ, x ∈ Ioo (-M) 0 → x ∈ Ioo (-L) 0 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have heq : EqOn h g {z | z.re ∈ Ioo (-M) 0} := by
    intro z hz
    set x := z.re with hxz
    have hx : x ∈ Ioo (-L) 0 := hML x hz
    have : Fact (0 < 2 * π) := ⟨h2π⟩
    have hper' : Function.Periodic (fun θ : ℝ => g (x + θ * I)) (2 * π) := by
      intro θ
      have h1 := hper (x + θ * I) (by simpa using hx)
      simp only
      rw [show (x:ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = x + θ * I + 2 * π * I by push_cast; ring]
      exact h1
    set f : C(AddCircle (2 * π), ℂ) := ⟨hper'.lift, continuous_quot_lift _ (hline x hx)⟩ with hf
    have hfcoe : ∀ θ : ℝ, f θ = g (x + θ * I) := fun θ => hper'.lift_coe θ
    have hfc : ∀ k : ℤ, fourierCoeff f k = A k * cexp (k * x) / (2 * π) := by
      intro k
      have h1 : ∫ θ in (0:ℝ)..2 * π, (fourier (-k) (θ : AddCircle (2 * π))) • f θ =
          ∫ θ in (0:ℝ)..2 * π, g (x + θ * I) * cexp (-(k * (θ * I))) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [hfcoe, fourier_coe_apply, smul_eq_mul, mul_comm]
        congr 2
        have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast
        field_simp
      rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add, ← hcoef k x hx, h1, real_smul]
      push_cast; ring
    have hfs : Summable (fourierCoeff f) := by
      have h1 := hFs (x : ℂ) (by rw [ofReal_re]; exact ⟨hz.1, hz.2.trans hM⟩)
      refine h1.congr fun k => ?_
      rw [hfc k]
    have h2 := has_pointwise_sum_fourier_series_of_summable hfs (z.im : AddCircle (2 * π))
    have h3 : f (z.im : AddCircle (2 * π)) = g z := by
      rw [hfcoe, hxz, re_add_im]
    rw [h3] at h2
    refine (HasSum.tsum_eq ?_)
    refine h2.congr_fun fun k => ?_
    rw [hfc k, fourier_coe_apply, smul_eq_mul]
    simp only [hF]
    rw [div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
    congr 3
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    conv_lhs => rw [← re_add_im z, ← hxz]
    push_cast
    field_simp
  -- the bound
  have hS' : ∀ z : ℂ, z.re ∈ Ioo (-M) M → ‖h z - A 0 / (2 * π)‖ ≤ 16 * T * r / (1 - r) := by
    intro z hz
    have h1 := (hFs z hz).tsum_eq_add_tsum_ite 0
    have h2 : F 0 z = A 0 / (2 * π) := by
      simp only [hF, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    change h z = _ at h1
    rw [h1, h2, add_sub_cancel_left]
    refine tsum_of_norm_bounded hvsum fun k => ?_
    by_cases hk : k = 0
    · simp only [if_pos hk, norm_zero, hv, le_refl]
    · rw [if_neg hk]; exact hFv k hk z hz
  have hA0 : ‖A 0 / (2 * π)‖ ≤ 16 * T * r / (1 - r) := by
    have h1 : Tendsto (fun x : ℝ => ‖g x - A 0 / (2 * π)‖) (𝓝[<] 0) (𝓝 ‖0 - A 0 / (2 * π)‖) := by
      have h2 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 0) (𝓝[S] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (show -L < 0 by linarith [hx0.1, hx0.2])] with x hx
          simpa [hS] using hx
      exact ((h0.comp h2).sub_const _).norm
    rw [zero_sub, norm_neg] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (show -M < 0 by linarith)] with x hx
    have h3 : h x = g x := heq (by simpa using hx)
    rw [← h3]
    exact hS' x (by rw [ofReal_re]; exact ⟨hx.1, hx.2.trans hM⟩)
  refine ⟨h, hhd, heq, fun z hz => ?_⟩
  have h1 := norm_le_norm_add_norm_sub (A 0 / (2 * π)) (h z)
  rw [norm_sub_rev] at h1
  refine h1.trans ((add_le_add hA0 (hS' z hz)).trans ?_)
  refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) hsmall)
  ring

end Strip

section Disk

open Complex

private theorem ii_ofReal {f : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x : ℂ)) volume a b := ⟨h.1.ofReal, h.2.ofReal⟩

private theorem kernel_re {a z : ℂ} (ha : ‖a‖ = 1) :
    ((a + z) / (a - z)).re = (1 - ‖z‖ ^ 2) / ‖a - z‖ ^ 2 := by
  have h1 : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  rw [Complex.div_re, ← add_div, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  congr 1
  rw [normSq_apply] at h1
  rw [normSq_apply]
  simp only [add_re, sub_re, add_im, sub_im]
  linear_combination h1

/-- **The Dirichlet problem on the disk** for bounded measurable `2π`-periodic data: a bounded
harmonic function with the data as boundary values at every point of continuity. -/
theorem exists_disk_poisson (G : ℝ → ℝ) (hG : Measurable G) (hper : Function.Periodic G (2 * π))
    {C : ℝ} (hb : ∀ s, |G s| ≤ C) :
    ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) ∧
      ∀ y, ContinuousAt G y →
        Tendsto h (𝓝[Metric.ball 0 1] cexp (y * I)) (𝓝 (G y)) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  set e : ℝ → ℂ := fun θ => cexp (θ * I) with he
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => norm_exp_ofReal_mul_I θ
  have hec : Continuous e := by simp only [he]; fun_prop
  have hne : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ θ, e θ - z ≠ 0 := by
    intro z hz θ h0
    rw [sub_eq_zero] at h0
    rw [mem_ball_zero_iff, ← h0, hen] at hz
    exact lt_irrefl _ hz
  set K : ℂ → ℝ → ℂ := fun z θ => (e θ + z) / (e θ - z) with hK
  have hKc : ∀ z ∈ Metric.ball (0:ℂ) 1, Continuous (K z) := fun z hz =>
    (hec.add continuous_const).div (hec.sub continuous_const) (hne z hz)
  set P : ℂ → ℝ → ℝ := fun z θ => (K z θ).re with hP
  have hPc : ∀ z ∈ Metric.ball (0:ℂ) 1, Continuous (P z) := fun z hz =>
    continuous_re.comp (hKc z hz)
  have hPeq : ∀ z : ℂ, ∀ θ, P z θ = (1 - ‖z‖ ^ 2) / ‖e θ - z‖ ^ 2 := fun z θ => kernel_re (hen θ)
  have hPnn : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ θ, 0 ≤ P z θ := by
    intro z hz θ
    rw [hPeq]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]
  have hint : ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → ∀ a b : ℝ,
      IntervalIntegrable f volume a b := by
    intro f hf hfb a b
    exact (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hfb s)
  have hintK : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → ∀ a b : ℝ,
      IntervalIntegrable (fun θ => K z θ * f θ) volume a b := by
    intro z hz f hf hfb a b
    exact IntervalIntegrable.continuousOn_mul (ii_ofReal (hint f hf hfb a b))
      (hKc z hz).continuousOn
  -- the holomorphic integral
  set F : (ℝ → ℝ) → ℂ → ℂ := fun f z => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, K z θ * f θ with hF
  set g : (ℝ → ℝ) → ℂ → ℂ := fun f ζ => (f ζ.arg : ℂ) with hg
  have hgarg : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → ∀ θ, f (e θ).arg = f θ := by
    intro f hf θ
    have h1 : cexp (((e θ).arg : ℂ) * I) = cexp (θ * I) := by
      have := Complex.norm_mul_exp_arg_mul_I (e θ)
      rwa [hen, ofReal_one, one_mul] at this
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : (e θ).arg = θ + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    rw [h2]
    exact (hf.int_mul n) θ
  have hcirc : ∀ θ : ℝ, circleMap 0 1 θ = e θ := by
    intro θ; simp [circleMap, he]
  -- F is the Cauchy integral up to a constant
  have hFC : ∀ f : ℝ → ℝ, Measurable f → (∀ s, |f s| ≤ C) → Function.Periodic f (2 * π) →
      ∀ z ∈ Metric.ball (0:ℂ) 1, F f z =
        2 * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - z)⁻¹ • g f ζ) -
          ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, (f θ : ℂ) := by
    intro f hf hfb hfp z hz
    set J := ∫ θ in (0:ℝ)..2 * π, e θ * (e θ - z)⁻¹ * f θ with hJ
    have hJi : IntervalIntegrable (fun θ => e θ * (e θ - z)⁻¹ * f θ) volume 0 (2 * π) :=
      IntervalIntegrable.continuousOn_mul (ii_ofReal (hint f hf hfb 0 (2 * π)))
        (hec.mul ((hec.sub continuous_const).inv₀ (hne z hz))).continuousOn
    have h1 : (∮ ζ in C(0, 1), (ζ - z)⁻¹ • g f ζ) = I * J := by
      rw [circleIntegral, hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, hcirc, hg, smul_eq_mul, hgarg f hfp]
      ring
    have h2 : ∫ θ in (0:ℝ)..2 * π, K z θ * f θ = 2 * J - ∫ θ in (0:ℝ)..2 * π, (f θ : ℂ) := by
      rw [hJ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hJi.const_mul 2) (ii_ofReal (hint f hf hfb 0 (2 * π)))]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have := hne z hz θ
      simp only [hK]
      field_simp
      ring
    simp only [hF]
    rw [h1, h2, smul_eq_mul]
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have : (I:ℂ) ≠ 0 := I_ne_zero
    push_cast
    field_simp
  -- the constant one
  have hone : ∀ z ∈ Metric.ball (0:ℂ) 1, ∫ θ in (0:ℝ)..2 * π, P z θ = 2 * π := by
    intro z hz
    set f : ℝ → ℝ := fun _ => min 1 C with hf
    have h1 : ∀ w ∈ Metric.ball (0:ℂ) 1, (2 * π : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, K w θ = 1 := by
      intro w hw
      set J := ∫ θ in (0:ℝ)..2 * π, e θ * (e θ - w)⁻¹ with hJ
      have hJc : Continuous fun θ => e θ * (e θ - w)⁻¹ :=
        hec.mul ((hec.sub continuous_const).inv₀ (hne w hw))
      have h2 : (∮ ζ in C(0, 1), (ζ - w)⁻¹) = I * J := by
        rw [circleIntegral, hJ, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [deriv_circleMap, hcirc, smul_eq_mul]
        ring
      rw [circleIntegral.integral_sub_inv_of_mem_ball hw] at h2
      have h3 : J = 2 * π := by
        have := mul_left_cancel₀ I_ne_zero (show I * J = I * (2 * π) by rw [← h2]; ring)
        exact this
      have h4 : ∫ θ in (0:ℝ)..2 * π, K w θ = 2 * J - ∫ _θ in (0:ℝ)..2 * π, (1:ℂ) := by
        rw [hJ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          ((hJc.intervalIntegrable _ _).const_mul 2) intervalIntegrable_const]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have := hne w hw θ
        simp only [hK]
        field_simp
        ring
      rw [h4, h3, intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
      have : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring
    have h5 := congrArg Complex.re (h1 z hz)
    have h6 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h7 : (∫ θ in (0:ℝ)..2 * π, K z θ).re = ∫ θ in (0:ℝ)..2 * π, P z θ :=
      (reCLM.intervalIntegral_comp_comm ((hKc z hz).intervalIntegrable _ _)).symm
    rw [h6, re_ofReal_mul, h7, one_re] at h5
    field_simp at h5
    linarith
  set h : ℂ → ℝ := fun z => (F G z).re with hh
  have hrep : ∀ z ∈ Metric.ball (0:ℂ) 1, h z = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, P z θ * G θ := by
    intro z hz
    have h6 : ((2 * π : ℝ) : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h7 : (∫ θ in (0:ℝ)..2 * π, K z θ * G θ).re = ∫ θ in (0:ℝ)..2 * π, P z θ * G θ := by
      have h8 := reCLM.intervalIntegral_comp_comm (hintK z hz G hG hb 0 (2 * π))
      simp only [reCLM_apply] at h8
      rw [← h8]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hP, re_mul_ofReal]
    simp only [hh, hF]
    rw [h6, re_ofReal_mul, h7]
  have hPG : ∀ z ∈ Metric.ball (0:ℂ) 1, ∀ a b : ℝ,
      IntervalIntegrable (fun θ => P z θ * G θ) volume a b := fun z hz a b =>
    IntervalIntegrable.continuousOn_mul (hint G hG hb a b) (hPc z hz).continuousOn
  refine ⟨h, ?_, ?_, ?_⟩
  · -- harmonic
    have hci : CircleIntegrable (g G) 0 1 := by
      have h1 : IntervalIntegrable (fun θ => (G θ : ℂ)) volume 0 (2 * π) :=
        ii_ofReal (hint G hG hb 0 (2 * π))
      unfold CircleIntegrable
      refine h1.congr fun θ _ => ?_
      simp only [hg, hcirc, hgarg G hper]
    have hps := hasFPowerSeriesOn_cauchy_integral (R := 1) (by simpa using hci) one_pos
    have han : AnalyticOnNhd ℂ (fun w => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • g G ζ)
        (Metric.ball 0 1) := by
      refine hps.analyticOnNhd.mono fun w hw => ?_
      rw [Metric.eball_coe]
      simpa using hw
    intro z hz
    have h1 : AnalyticAt ℂ (fun w => 2 * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, 1), (ζ - w)⁻¹ • g G ζ) -
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0:ℝ)..2 * π, (G θ : ℂ)) z :=
      (analyticAt_const.mul (han z hz)).sub analyticAt_const
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    simp only [hh, hFC G hG hb hper w hw]
  · intro z hz
    rw [hrep z hz, abs_mul, abs_inv, abs_of_pos h2π]
    have h1 : |∫ θ in (0:ℝ)..2 * π, P z θ * G θ| ≤ ∫ θ in (0:ℝ)..2 * π, C * P z θ := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h2π.le
        (Eventually.of_forall fun θ _ => ?_) ((hPc z hz).const_mul C |>.intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPnn z hz θ), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb θ) (hPnn z hz θ)
    rw [intervalIntegral.integral_const_mul, hone z hz] at h1
    calc (2 * π)⁻¹ * |∫ θ in (0:ℝ)..2 * π, P z θ * G θ| ≤ (2 * π)⁻¹ * (C * (2 * π)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2π.le)
      _ = C := by field_simp
  · intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η0, hη0, hGη⟩ := Metric.continuousAt_iff.1 hy (ε / 2) (by linarith)
    set η := min η0 π with hη
    have hηpos : 0 < η := lt_min hη0 Real.pi_pos
    set δ := 2 * η / π with hδ
    have hδpos : 0 < δ := div_pos (by linarith) Real.pi_pos
    have hlim : Tendsto (fun z : ℂ => (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2))
        (𝓝[Metric.ball 0 1] e y) (𝓝 0) := by
      have hc : Continuous fun z : ℂ => (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2) := by fun_prop
      have h0 := hc.tendsto (e y)
      rw [hen, one_pow, sub_self, zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually_lt_const (show 0 < ε / 2 by linarith), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (e y) (half_pos hδpos))] with z h1 hz hzd
    have hshift : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) →
        ∫ θ in (0:ℝ)..2 * π, f θ = ∫ θ in (y - π)..(y + π), f θ := by
      intro f hf
      have := hf.intervalIntegral_add_eq 0 (y - π)
      rw [zero_add] at this
      rw [this]; congr 1; ring
    have hePer : Function.Periodic e (2 * π) := by
      intro θ
      simp only [he]
      rw [show (((θ + 2 * π : ℝ)) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hPper : Function.Periodic (P z) (2 * π) := by
      intro θ
      simp only [hP, hK]
      rw [hePer θ]
    have hPGper : Function.Periodic (fun θ => P z θ * G θ) (2 * π) := by
      intro θ
      simp only
      rw [hPper θ, hper θ]
    set B : ℝ := (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 with hB
    have hBnn : 0 ≤ B := by
      refine div_nonneg ?_ (sq_nonneg _)
      rw [mem_ball_zero_iff] at hz
      nlinarith [norm_nonneg z]
    have hbound : ∀ θ ∈ Ioc (y - π) (y + π),
        ‖P z θ * G θ - P z θ * G y‖ ≤ ε / 2 * P z θ + B * (2 * C) := by
      intro θ hθ
      have hPz := hPnn z hz θ
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hPz]
      have h2C : |G θ - G y| ≤ 2 * C := by
        have := abs_sub (G θ) (G y); have := hb θ; have := hb y; linarith
      rcases lt_or_ge (|θ - y|) η with h | h
      · have hs : |G θ - G y| ≤ ε / 2 := by
          have := hGη (x := θ) (by rw [Real.dist_eq]; exact h.trans_le (min_le_left _ _))
          rw [Real.dist_eq] at this
          exact this.le
        calc P z θ * |G θ - G y| ≤ P z θ * (ε / 2) := mul_le_mul_of_nonneg_left hs hPz
          _ = ε / 2 * P z θ := by ring
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hBnn (by linarith))
      · have habs : |θ - y| ≤ π := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h3 : δ ≤ ‖e θ - e y‖ := by
          have h4 : e θ - e y = e y * (cexp (I * ((θ - y : ℝ) : ℂ)) - 1) := by
            simp only [he]
            rw [mul_sub, ← Complex.exp_add, mul_one]
            congr 2; push_cast; ring
          rw [h4, norm_mul, hen, one_mul, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
            abs_two]
          have h5 : |Real.sin ((θ - y) / 2)| = Real.sin (|θ - y| / 2) := by
            have h6 : |θ - y| / 2 = |(θ - y) / 2| := by rw [abs_div, abs_two]
            rw [h6]
            refine (Real.abs_sin_eq_sin_abs_of_abs_le_pi ?_)
            rw [← h6]; linarith [Real.pi_pos]
          rw [h5]
          have h7 := Real.mul_le_sin (x := |θ - y| / 2) (by positivity) (by linarith)
          have h8 : 2 / π * (|θ - y| / 2) = |θ - y| / π := by field_simp
          rw [h8] at h7
          rw [hδ]
          calc 2 * η / π = 2 * (η / π) := by ring
            _ ≤ 2 * Real.sin (|θ - y| / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ two_pos.le
              exact (div_le_div_of_nonneg_right h Real.pi_pos.le).trans h7
        have h9 : δ / 2 ≤ ‖e θ - z‖ := by
          rw [Metric.mem_ball, dist_eq_norm] at hzd
          have := norm_sub_le_norm_sub_add_norm_sub (e θ) z (e y)
          linarith
        have h10 : P z θ ≤ B := by
          rw [hPeq, hB]
          refine div_le_div_of_nonneg_left ?_ (pow_pos (half_pos hδpos) 2)
            (pow_le_pow_left₀ (half_pos hδpos).le h9 2)
          rw [mem_ball_zero_iff] at hz
          nlinarith [norm_nonneg z]
        calc P z θ * |G θ - G y| ≤ B * (2 * C) := mul_le_mul h10 h2C (abs_nonneg _) hBnn
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) hPz)
    have hI1 : IntervalIntegrable (fun θ => P z θ * G y) volume (y - π) (y + π) :=
      ((hPc z hz).mul continuous_const).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun θ => ε / 2 * P z θ + B * (2 * C)) volume (y - π) (y + π) :=
      (((hPc z hz).const_mul _).add continuous_const).intervalIntegrable _ _
    have hle : y - π ≤ y + π := by linarith [Real.pi_pos]
    have hmain := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun θ => P z θ * G θ - P z θ * G y) hle (Eventually.of_forall hbound) hI2
    have hPint : ∫ θ in (y - π)..(y + π), P z θ = 2 * π := by
      rw [← hshift _ hPper, hone z hz]
    have hL : ∫ θ in (y - π)..(y + π), (P z θ * G θ - P z θ * G y) =
        2 * π * (h z - G y) := by
      rw [intervalIntegral.integral_sub (hPG z hz _ _) hI1, intervalIntegral.integral_mul_const,
        hPint, ← hshift _ hPGper, hrep z hz]
      field_simp
    have hR : ∫ θ in (y - π)..(y + π), (ε / 2 * P z θ + B * (2 * C)) =
        2 * π * (ε / 2 + B * (2 * C)) := by
      rw [intervalIntegral.integral_add (((hPc z hz).const_mul _).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, hPint,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hL, hR, Real.norm_eq_abs, abs_mul, abs_of_pos h2π] at hmain
    have h11 := le_of_mul_le_mul_left hmain h2π
    have h12 : B * (2 * C) = (1 - ‖z‖ ^ 2) * (8 * C / δ ^ 2) := by
      rw [hB]; field_simp; ring
    rw [h12] at h11
    rw [Real.dist_eq]
    linarith

/-- A bounded harmonic function on the disk with boundary values `G` almost everywhere has the mean
of `G` at the centre. -/
theorem disk_center {h : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1)) {C : ℝ}
    (hb : ∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) {G : ℝ → ℝ}
    (hlim : ∀ᵐ θ : ℝ, θ ∈ Ioc 0 (2 * π) →
      Tendsto h (𝓝[Metric.ball 0 1] cexp (θ * I)) (𝓝 (G θ))) :
    h 0 = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, G θ := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set r : ℕ → ℝ := fun n => 1 - 1 / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := by
    intro n
    have h1 : (1:ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := by
    intro n
    have : (0:ℝ) < 1 / (n + 2) := by positivity
    simp only [hr]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1:ℝ) / (n + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      push_cast; ring
    simpa [hr] using h1.const_sub 1
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ Metric.ball (0:ℂ) 1 := by
    intro n θ
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr0 n)]
    exact hr1 n
  have hmv : ∀ n, ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (r n) θ) = 2 * π * h 0 := by
    intro n
    have h1 : Real.circleAverage h 0 (r n) = h 0 := by
      refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hh.mono ?_)
      rw [abs_of_pos (hr0 n)]
      exact Metric.closedBall_subset_ball (hr1 n)
    rw [Real.circleAverage_def, smul_eq_mul] at h1
    rw [← h1]; field_simp
  have hcont : ∀ n, Continuous fun θ => h (circleMap 0 (r n) θ) := by
    intro n
    have h1 : ContinuousOn h (Metric.ball 0 1) := fun z hz => (hh z hz).1.continuousAt.continuousWithinAt
    exact h1.comp_continuous (continuous_circleMap _ _) (hmem n)
  have hdct : Tendsto (fun n => ∫ θ in (0:ℝ)..2 * π, h (circleMap 0 (r n) θ)) atTop
      (𝓝 (∫ θ in (0:ℝ)..2 * π, G θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => (hcont n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => by
        rw [Real.norm_eq_abs]; exact hb _ (hmem n θ)) intervalIntegrable_const ?_
    filter_upwards [hlim] with θ hθ hmemθ
    rw [uIoc_of_le h2π.le] at hmemθ
    refine (hθ hmemθ).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmem n θ⟩)
    have h1 : Continuous fun s : ℝ => circleMap 0 s θ := by
      unfold circleMap; fun_prop
    have h2 := (h1.tendsto 1).comp hrt
    have h3 : circleMap 0 1 θ = cexp (θ * I) := by simp [circleMap]
    rwa [h3] at h2
  simp only [hmv] at hdct
  have := tendsto_nhds_unique tendsto_const_nhds hdct
  rw [← this]; field_simp

end Disk

section Limit

open Complex IGBlueprint.Lib.N79_2

/-- The reading of the height in one turn. -/
noncomputable def turnPart (y : ℝ) : ℝ := y - 2 * π * (⌊y / (2 * π)⌋ : ℤ)

theorem turnPart_mem (y : ℝ) : turnPart y ∈ Ico 0 (2 * π) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h1 := Int.floor_le (y / (2 * π))
  have h2 := Int.lt_floor_add_one (y / (2 * π))
  rw [le_div_iff₀ h2π] at h1
  rw [div_lt_iff₀ h2π] at h2
  unfold turnPart
  exact ⟨by nlinarith, by nlinarith⟩

theorem turnPart_periodic : Function.Periodic turnPart (2 * π) := by
  intro y
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  unfold turnPart
  rw [show (y + 2 * π) / (2 * π) = y / (2 * π) + 1 by field_simp, Int.floor_add_one]
  push_cast; ring

theorem measurable_turnPart : Measurable turnPart := by
  have hn : Measurable fun y : ℝ => ((⌊y / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_id.div_const _).floor
  exact measurable_id.sub (hn.const_mul _)

/-- The heights whose reading in one turn lies in a countable set are countably many. -/
theorem countable_turnPart {S : Set ℝ} (hS : S.Countable) : (turnPart ⁻¹' S).Countable := by
  refine ((countable_iUnion fun k : ℤ => hS.image fun t => t + 2 * π * k)).mono fun y hy => ?_
  exact mem_iUnion.2 ⟨⌊y / (2 * π)⌋, turnPart y, hy, by unfold turnPart; ring⟩

end Limit

end IGBlueprint.Root80_5
