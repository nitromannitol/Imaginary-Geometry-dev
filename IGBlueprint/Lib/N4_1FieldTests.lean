import IGBlueprint.Lib.N4_1FieldCov
import IGBlueprint.Lib.N4_1FieldLimit

/-! # Node 4.1, fact 7: the tests and the laws read in a chart

* `push_val`: the pushed test is the test times a Jacobian; `localPull_eq`: `pullAdd` on the pushed tests.
* **`cov_limits`**: the variances of the pushed cut tests converge.
* `active_cf`, `active_zero`: the field of an active domain read in a chart, plus a function.
* `exists_noise`: one Gaussian noise with given means and the covariance of an open set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace Function
open LQGMetric InteractingSLE.GFF QuantumZipper
open InteractingSLE (upperHalfPlaneOpens)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (integral_mul_confPushTest)
open SupercriticalConformalCovariance.GM24 (smoothDist smoothDist_apply)

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint (cis charGaussian)
open IGBlueprint.Lib.N4_1 (testWave)

variable {f : ℂ → ℂ} {m : Opens ℂ}

/-- The pushed test at the image points and elsewhere. -/
theorem push_val (hd : DifferentiableOn ℂ f m) (hi : InjOn f m) (hH : MapsTo f m QuantumZipper.H) :
    ∃ J : ℂ → ℝ, (∀ z, 0 ≤ J z) ∧ ∀ χ : TestOn m,
      (∀ z ∈ (m : Set ℂ), pushH m hd hi χ (f z) = J z * χ z) ∧
      ∀ y ∉ f '' (m : Set ℂ), pushH m hd hi χ y = 0 := by
  refine ⟨fun z => ‖deriv (invFunOn f m) (f z)‖ ^ 2, fun z => sq_nonneg _, fun χ => ⟨fun z hz => ?_,
    fun y hy => ?_⟩⟩
  · rw [coe_pushH hd hi hH]
    show (f '' (m : Set ℂ)).indicator
      (fun y => ‖deriv (invFunOn f m) y‖ ^ 2 * χ (invFunOn f m y)) (f z) = _
    rw [indicator_of_mem (mem_image_of_mem f hz), hi.leftInvOn_invFunOn hz]
  · rw [coe_pushH hd hi hH]
    change (f '' (m : Set ℂ)).indicator
      (fun y => ‖deriv (invFunOn f m) y‖ ^ 2 * χ (invFunOn f m y)) y = 0
    exact indicator_of_notMem hy _

theorem integral_push (hd : DifferentiableOn ℂ f m) (hi : InjOn f m) (hH : MapsTo f m QuantumZipper.H)
    (χ : TestOn m) (u : ℂ → ℝ) : ∫ y, u y * pushH m hd hi χ y = ∫ z, u (f z) * χ z := by
  rw [coe_pushH hd hi hH]
  exact integral_mul_confPushTest (conf_image m hd hi) χ u

/-- A test with the integrals of a pushed test is the pushed test. -/
theorem eq_push (hd : DifferentiableOn ℂ f m) (hi : InjOn f m) (hH : MapsTo f m QuantumZipper.H)
    (χ : TestOn m) {ψ : TestOn upperHalfPlaneOpens}
    (h : ∀ u : ℂ → ℝ, ∫ y, u y * ψ y = ∫ z, u (f z) * χ z) : ψ = pushH m hd hi χ := by
  set D := ψ - pushH m hd hi χ with hD
  have e : ∀ y, D y = ψ y - pushH m hd hi χ y := fun y => rfl
  have hint : ∀ g : TestOn upperHalfPlaneOpens, Integrable fun y => D y * g y := fun g =>
    (D.continuous.mul g.continuous).integrable_of_hasCompactSupport D.hasCompactSupport.mul_right
  have h0 : ∫ y, D y * D y = 0 := by
    have h1 : ∫ y, D y * D y = (∫ y, D y * ψ y) - ∫ y, D y * pushH m hd hi χ y := by
      rw [← integral_sub (hint _) (hint _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [e]; ring
    rw [h1, h, integral_push hd hi hH, sub_self]
  have h2 : (fun y => D y * D y) = 0 :=
    (D.continuous.mul D.continuous).ae_eq_iff_eq volume continuous_const |>.1
      ((integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _) (hint _)).1 h0)
  have h3 : D = 0 := by
    ext y
    exact mul_self_eq_zero.1 (congrFun h2 y)
  exact sub_eq_zero.1 h3

/-- The same function pushed from a smaller window. -/
theorem push_small {E : Opens ℂ} (hd : DifferentiableOn ℂ f m) (hi : InjOn f m)
    (hH : MapsTo f m QuantumZipper.H) (hE : E ≤ m) {ψ' : TestOn E} {ψ : TestOn m} (h : ⇑ψ' = ⇑ψ) :
    ⇑(pushH E (hd.mono hE) (hi.mono hE) ψ') = ⇑(pushH m hd hi ψ) := by
  rw [coe_pushH hd hi hH, coe_pushH (hd.mono hE) (hi.mono hE) (hH.mono_left hE)]
  exact coe_confPushTest_restrict (conf_image m hd hi) (conf_image E _ _) hE ψ ψ' h

/-- **The variances of the cut tests.** Only the part of the window over `V` has to be filled. -/
theorem cov_limits {E : Opens ℂ} (hd : DifferentiableOn ℂ f m) (hi : InjOn f m)
    (hH : MapsTo f m QuantumZipper.H) (hE : E ≤ m) {V : Set ℂ} (hV : IsOpen V)
    (hVH : V ⊆ QuantumZipper.H) (hVE : ∀ z ∈ (m : Set ℂ), f z ∈ V → z ∈ (E : Set ℂ))
    {ρ : ℕ → ℂ → ℝ} (h1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n)) (h2 : ∀ n, tsupport (ρ n) ⊆ E)
    (h3 : ∀ n z, 0 ≤ ρ n z ∧ ρ n z ≤ 1) (h4 : ∀ z ∈ (E : Set ℂ), ∀ᶠ n in atTop, ρ n z = 1)
    (χ : TestOn m) :
    Tendsto (fun n => zeroGFFTestCov V
      (pushH E (hd.mono hE) (hi.mono hE) (cut (m := m) (ρ n) (h1 n) (h2 n) χ))
      (pushH E (hd.mono hE) (hi.mono hE) (cut (m := m) (ρ n) (h1 n) (h2 n) χ))) atTop
        (𝓝 (zeroGFFTestCov V (pushH m hd hi χ) (pushH m hd hi χ))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, zeroGFFTestCov V
      (pushH E (hd.mono hE) (hi.mono hE)
        (cut (m := m) (ρ n) (h1 n) (h2 n) χ - cut (m := m) (ρ k) (h1 k) (h2 k) χ))
      (pushH E (hd.mono hE) (hi.mono hE)
        (cut (m := m) (ρ n) (h1 n) (h2 n) χ - cut (m := m) (ρ k) (h1 k) (h2 k) χ)) ≤ ε := by
  obtain ⟨J, hJ, hval⟩ := push_val hd hi hH
  set c : ℕ → TestOn m := fun n => cut (m := m) (E := m) (ρ n) (h1 n) ((h2 n).trans hE) χ with hc
  have hc' : ∀ n z, c n z = ρ n z * χ z := fun n z => rfl
  have e1 : ∀ n, ⇑(pushH E (hd.mono hE) (hi.mono hE) (cut (m := m) (ρ n) (h1 n) (h2 n) χ)) =
      ⇑(pushH m hd hi (c n)) := fun n => push_small hd hi hH hE rfl
  have e2 : ∀ n k, ⇑(pushH E (hd.mono hE) (hi.mono hE)
      (cut (m := m) (ρ n) (h1 n) (h2 n) χ - cut (m := m) (ρ k) (h1 k) (h2 k) χ)) =
      ⇑(pushH m hd hi (c n) - pushH m hd hi (c k)) := fun n k => by
    rw [← map_sub]
    exact push_small hd hi hH hE rfl
  simp only [e1, e2]
  refine tendsto_cov hV hVH (tendsto_cov_zero hV hVH (φ := pushH m hd hi χ) (fun n y => ?_)
    fun y hy => ?_)
  · rw [← map_sub]
    by_cases hy : y ∈ f '' (m : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [(hval _).1 z hz, (hval _).1 z hz]
      show |J z * (c n z - χ z)| ≤ _
      rw [hc', show J z * (ρ n z * χ z - χ z) = (ρ n z - 1) * (J z * χ z) by ring, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(h3 n z).1]
      · linarith [(h3 n z).2]
    · rw [(hval _).2 y hy, (hval _).2 y hy]
  · by_cases hym : y ∈ f '' (m : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hym
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h4 z (hVE z hz hy)] with n hn
      rw [← map_sub, (hval _).1 z hz]
      show 0 = J z * (c n z - χ z)
      rw [hc', hn]; ring
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [← map_sub, (hval _).2 y hym]

/-! ### Laws -/

section Laws

variable {E D : Opens ℂ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {h : Ω → DistOn D}

theorem readIn_apply (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) (T : DistOn D) (φ : TestOn E) :
    readIn hd hi T φ = T (testIncl (imageOpens E hd hi) D (confPushTest (conf_image E hd hi) φ)) := rfl

theorem gauss_readIn (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) (hm : MapsTo f E D)
    (hD : (D : Set ℂ) ⊆ QuantumZipper.H) (hh : IsZeroBoundaryGFF D h P) (φ : TestOn E) :
    HasGaussianLaw (fun ω => readIn hd hi (h ω) φ) P ∧ ∫ ω, readIn hd hi (h ω) φ ∂P = 0 ∧
      Var[fun ω => readIn hd hi (h ω) φ; P] =
        zeroGFFTestCov D (pushH E hd hi φ) (pushH E hd hi φ) := by
  simp only [readIn_apply]
  have hG := hh.process.gaussian.hasGaussianLaw_eval
    (testIncl (imageOpens E hd hi) D (confPushTest (conf_image E hd hi) φ))
  refine ⟨hG, hh.process.centered _, ?_⟩
  rw [← covariance_self hG.aemeasurable]
  refine (hh.process.covariance_eq _ _).trans ?_
  rw [coe_testIncl (image_subset_iff.2 hm), coe_pushH hd hi fun z hz => hD (hm hz)]

theorem active_cf (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) (hm : MapsTo f E D)
    (hD : (D : Set ℂ) ⊆ QuantumZipper.H) (hh : IsZeroBoundaryGFF D h P) {g : ℂ → ℝ}
    (hg : ContinuousOn g E) (φ : TestOn E) :
    ∫ T : DistOn E, cis (T φ) ∂(P.map fun ω => readIn hd hi (h ω) + smoothDist E g) =
      charGaussian (∫ z, g z * φ z) (zeroGFFTestCov D (pushH E hd hi φ) (pushH E hd hi φ)) := by
  obtain ⟨h1, h2, h3⟩ := gauss_readIn hd hi hm hD hh φ
  have hmeas : Measurable fun ω => readIn hd hi (h ω) + smoothDist E g :=
    (measurable_add_distOn E).comp (((measurable_readIn hd hi).comp hh.measurable).prodMk
      measurable_const)
  have hc : Measurable fun T : DistOn E => cis (T φ) := by
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_distOn_apply φ)).mul_const _)
  rw [integral_map hmeas.aemeasurable hc.aestronglyMeasurable, ← h3,
    ← integral_cis_gauss h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show cis (readIn hd hi (h ω) φ + smoothDist E g φ) = _
  rw [smoothDist_apply hg]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem active_zero [IsProbabilityMeasure P] (hd : DifferentiableOn ℂ f E) (hi : InjOn f E) (hm : MapsTo f E D)
    (hD : (D : Set ℂ) ⊆ QuantumZipper.H) (hh : IsZeroBoundaryGFF D h P) (φ : TestOn E) :
    ∫ T : DistOn E, cis (T φ) ∂(P.map fun ω => readIn hd hi (h ω)) =
      charGaussian 0 (zeroGFFTestCov D (pushH E hd hi φ) (pushH E hd hi φ)) ∧
    Integrable (fun T : DistOn E => T φ) (P.map fun ω => readIn hd hi (h ω)) ∧
      ∫ T : DistOn E, ‖T φ‖ ∂(P.map fun ω => readIn hd hi (h ω)) ≤
        √(zeroGFFTestCov D (pushH E hd hi φ) (pushH E hd hi φ)) := by
  obtain ⟨h1, h2, h3⟩ := gauss_readIn hd hi hm hD hh φ
  have hmeas : Measurable fun ω => readIn hd hi (h ω) := (measurable_readIn hd hi).comp hh.measurable
  have hc : Measurable fun T : DistOn E => cis (T φ) := by
    unfold cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_distOn_apply φ)).mul_const _)
  have h4 := integral_abs_gauss h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_map hmeas.aemeasurable hc.aestronglyMeasurable, ← h3, ← integral_cis_gauss h1 h2]
    simp only [add_zero]
  · exact (integrable_map_measure (measurable_distOn_apply φ).aestronglyMeasurable
      hmeas.aemeasurable).2 h4.1
  · rw [integral_map hmeas.aemeasurable (measurable_distOn_apply φ).norm.aestronglyMeasurable, ← h3]
    exact h4.2

end Laws

/-- **A Gaussian noise** on the generating tests with given means and the covariance of `R`. -/
theorem exists_noise {R : Opens ℂ} (hR : (R : Set ℂ) ⊆ QuantumZipper.H)
    (hmH : (m : Set ℂ) ⊆ QuantumZipper.H) (M : DistOn m) :
    ∃ P : Measure (CoordJ → ℝ), IsProbabilityMeasure P ∧ ∀ J u, ∫ y, testWave J u y ∂P =
      charGaussian (M (fin m J u)) (zeroGFFTestCov R (fin m J u) (fin m J u)) := by
  obtain ⟨Ω, _, P, A, hP, hA⟩ := N25_2.exists_zb (zbAdmissible_of_subset_H
    (U := upperHalfPlaneOpens) subset_rfl)
  obtain ⟨G, hGm, hG⟩ := exists_markovMap_of_subset_H (U := R) (D := upperHalfPlaneOpens) hR subset_rfl
  have hd := (hG hA).isZBGFFExtOn
  have hmeas : Measurable fun ω => fun j : CoordJ => M (comb m j) + G (A ω) (testIncl m upperHalfPlaneOpens (comb m j)) :=
    Measurable.of_eval fun j => by
      have h1 : Measurable fun ω => G (A ω) (testIncl m upperHalfPlaneOpens (comb m j)) :=
        (measurable_distOn_apply _).comp hd.measurable
      exact h1.const_add _
  refine ⟨P.map fun ω j => M (comb m j) + G (A ω) (testIncl m upperHalfPlaneOpens (comb m j)),
    inferInstance, fun J u => ?_⟩
  have hw : Measurable fun y : CoordJ → ℝ => testWave J u y := by
    simp only [testWave_eq]
    unfold cis
    fun_prop
  set φ := fin m J u with hφ
  have hGa : HasGaussianLaw (fun ω => G (A ω) (testIncl m upperHalfPlaneOpens φ)) P :=
    hd.gaussian.hasGaussianLaw_eval _
  have hv : Var[fun ω => G (A ω) (testIncl m upperHalfPlaneOpens φ); P] = zeroGFFTestCov R φ φ := by
    rw [← covariance_self hGa.aemeasurable]
    refine (hd.covariance_eq' _ _).trans ?_
    rw [coe_testIncl (show m ≤ upperHalfPlaneOpens from hmH)]
  rw [integral_map hmeas.aemeasurable hw.aestronglyMeasurable, ← hv,
    ← integral_cis_gauss hGa (hd.centered _)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [testWave_eq]
  congr 1
  rw [add_comm (G (A ω) _), hφ, apply_fin, fin, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  ring

end IGBlueprint.Lib.N4_1Field
