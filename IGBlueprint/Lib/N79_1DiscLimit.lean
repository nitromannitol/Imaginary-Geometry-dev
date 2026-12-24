import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Geometry

/-! # Node 79.1: zero-boundary fields on an exhaustion of a window

The Green covariance of open sets increasing to a window converges to that of the window, and with it the
characteristic values of the fields. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric QuantumZipper
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Disc

theorem tendsto_dualNormSq {V : ℕ → Set ℂ} {W : Set ℂ} (hmono : Monotone V) (hsub : ∀ n, V n ⊆ W)
    (hex : ∀ C, IsCompact C → C ⊆ W → ∀ᶠ n in atTop, C ⊆ V n) (μ : Measure ℂ) :
    Tendsto (fun n => dualNormSq (V n) (zeroSpace (V n)) μ) atTop (𝓝 (dualNormSq W (zeroSpace W) μ)) := by
  have hm : Monotone fun n => dualNormSq (V n) (zeroSpace (V n)) μ := fun a b h =>
    N21_2Fin.dualNormSq_domain_mono (hmono h) μ
  have e : ⨆ n, dualNormSq (V n) (zeroSpace (V n)) μ = dualNormSq W (zeroSpace W) μ := by
    refine le_antisymm (iSup_le fun n => N21_2Fin.dualNormSq_domain_mono (hsub n) μ)
      (iSup₂_le fun f hf => ?_)
    obtain ⟨n, hn⟩ := (hex (tsupport f) hf.1.2.1 hf.1.2.2).exists
    have hE : dirichletEnergyOn (V n) f = dirichletEnergyOn W f :=
      (N21_3.dirichletEnergyOn_eq_energyC hn).trans
        (N21_3.dirichletEnergyOn_eq_energyC hf.1.2.2).symm
    have hf' : f ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f} :=
      ⟨⟨hf.1.1, hf.1.2.1, hn⟩, hE ▸ hf.2⟩
    refine le_trans ?_ (le_iSup _ n)
    rw [← hE]
    exact le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace (V n) | 0 < dirichletEnergyOn (V n) f}) =>
      ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (V n) g)) f hf'
  exact e ▸ tendsto_atTop_iSup hm

/-- The dual norm of a sum is finite when both norms are. -/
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

/-- The characteristic function of a field on an admissible window. -/
theorem integral_cis_gffLaw {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) (φ : Test U) :
    ∫ k, cis (k φ) ∂gffLaw U m =
      cis (∫ z, m z * φ z) * Complex.exp (-(zeroGFFTestCov U φ φ : ℂ) / 2) := by
  have hZ := (N25_2.isZeroBoundaryGFF_gffLaw hU hm).process
  have hP := N25_2.isProbabilityMeasure_gffLaw hU hm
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
      rw [this, N25_2.regular_apply hm]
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

/-- `asTest` of a test function supported in the window is that function. -/
theorem asTest_coe {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ points U) : ⇑(asTest U f) = f := by
  have h : ∃ φ : Test U, ∀ z, φ z = f z := ⟨⟨f, hf, hc, hU⟩, fun _ => rfl⟩
  exact funext (Classical.epsilon_spec h)

/-- Along an exhaustion of the window `W`, the centred field values times the mean factor converge to the
characteristic value of the field on `W`. -/
theorem tendsto_integral_cis_exhaustion {W : Window} (V : ℕ → Window) (hmono : Monotone V)
    (hsub : ∀ n, V n ≤ W) (hex : ∀ C, IsCompact C → C ⊆ points W → ∀ᶠ n in atTop, C ⊆ points (V n))
    (hW : ZBAdmissible W) (hV : ∀ n, ZBAdmissible (V n)) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points W)) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hfW : tsupport f ⊆ points W) :
    Tendsto (fun n => (∫ k, cis (k (asTest (V n) f)) ∂gffLaw (V n) fun _ => 0) * cis (∫ z, m z * f z))
      atTop (𝓝 (∫ k, cis (k (asTest W f)) ∂gffLaw W m)) := by
  have eW := asTest_coe hf hc hfW
  have hlim := tendsto_zeroGFFTestCov (V := fun n => points (V n)) (W := W) (fun a b h => hmono h)
    (fun n => hsub n) hex hW (asTest W f) (asTest W f)
  rw [eW] at hlim
  have hexp : Tendsto (fun n => Complex.exp (-(zeroGFFTestCov (points (V n)) f f : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-(zeroGFFTestCov (points W) f f : ℂ) / 2))) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hlim
    exact (Complex.continuous_exp.tendsto _).comp (h.neg.div_const 2)
  have hR : ∫ k, cis (k (asTest W f)) ∂gffLaw W m =
      Complex.exp (-(zeroGFFTestCov (points W) f f : ℂ) / 2) * cis (∫ z, m z * f z) := by
    rw [integral_cis_gffLaw hW hm, eW, mul_comm]
    rfl
  rw [hR]
  refine (hexp.mul_const _).congr' ?_
  filter_upwards [hex (tsupport f) hc hfW] with n hn
  have eV := asTest_coe hf hc hn
  rw [integral_cis_gffLaw (hV n) locallyIntegrableOn_zero, eV]
  simp [cis, points]

end IGBlueprint.Lib.N79_1Disc
