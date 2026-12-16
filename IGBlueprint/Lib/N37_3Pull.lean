import IGBlueprint.Lib.N37_3Cond
import InteractingSLE.GFF.PushforwardLoewner

/-!
# Node 37.3, Core part 2, item 3 at the stop: IG I's frozen clause read through the chart

* `pullTest`, `pushTest_pullTest`: every test supported in the chart domain is the transported
  test `pushTest φ` of a test `φ` on `H` (SupercriticalConformalCovariance's `confPushTest` along
  the forward map);
* `cov_dom_eq_energy`: for such a test IG I's conditional variance `loewnerGreenEnergy` is the
  covariance of the zero-boundary GFF on `H \ K_t`;
* `disjoint_hull_of_dom`: such a test avoids the hull;
* **`condExp_cexp_pushTest_fun`**: Leo's `Chart.condExp_cexp_pullField_random_of_subset` with the
  conditional mean given by a function `m ω` continuous on the chart domain (not a distribution on
  `H`): the mean is cut off on a compact part of the domain chosen for the test;
* **`hcond_of_coupling`**: the frozen clause of `IsOptionalHullCoupling` at a stopping time of the
  driving filtration, in the form needed above;
* **`condExp_cexp_active_fun`**: the conditional characteristic function of the active field is
  `exp(i ∫ u φ − ½ ‖φ‖²_H)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE (Chart upperHalfPlaneOpens)
open LQGMetric (TestOn DistOn)
open QuantumZipper (zeroGFFTestCov)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

/-! ### Tests supported in the chart domain -/

section Pull

variable {c : Chart}

theorem deriv_fwd_mul_deriv_inv (hc : c.IsConformal) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    deriv c.1 (c.2.1 w) * deriv c.2.1 w = 1 := by
  have hfz : c.2.1 w ∈ c.dom := hc.inv_mem_dom hw
  have hd1 : DifferentiableAt ℂ c.1 (c.2.1 w) :=
    hc.differentiableOn_fwd.differentiableAt (c.dom.isOpen.mem_nhds hfz)
  have hd2 : DifferentiableAt ℂ c.2.1 w :=
    hc.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
  have hcomp := hd1.hasDerivAt.comp w hd2.hasDerivAt
  have hid : HasDerivAt (c.1 ∘ c.2.1) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with v hv
    exact hc.2.2 v hv
  exact hcomp.unique hid

theorem isConformalBijection_fwd (hc : c.IsConformal) :
    IsConformalBijection c.1 (c.dom : Set ℂ) (upperHalfPlaneOpens : Set ℂ) :=
  ⟨hc.differentiableOn_fwd, fun _ hz => hc.fwd_mem hz,
    fun z₁ h₁ z₂ h₂ h => by rw [← hc.inv_fwd h₁, ← hc.inv_fwd h₂, h],
    fun w hw => ⟨c.2.1 w, hc.inv_mem_dom hw, hc.2.2 w hw⟩⟩

/-- A test on `H` supported in an open set `V`, as a test on `V`. -/
def restrictTest {V : TopologicalSpace.Opens ℂ} (ψ : HTest) (h : tsupport ψ ⊆ V) : TestOn V where
  toFun := ψ
  contDiff' := ψ.contDiff
  hasCompactSupport' := ψ.hasCompactSupport
  tsupport_subset' := h

/-- The test on `H` whose transported test is `ψ`. -/
def pullTest (hc : c.IsConformal) (ψ : HTest) (hψ : tsupport ψ ⊆ c.dom) : HTest :=
  confPushTest (isConformalBijection_fwd hc) (restrictTest ψ hψ)

theorem invFunOn_fwd_eq (hc : c.IsConformal) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    Function.invFunOn c.1 (c.dom : Set ℂ) w = c.2.1 w := by
  have h := (isConformalBijection_fwd hc).2.injOn.leftInvOn_invFunOn (hc.inv_mem_dom hw)
  rwa [hc.2.2 w hw] at h

theorem pullTest_apply (hc : c.IsConformal) (ψ : HTest) (hψ : tsupport ψ ⊆ c.dom) {w : ℂ}
    (hw : w ∈ QuantumZipper.H) :
    pullTest hc ψ hψ w = ‖deriv c.2.1 w‖ ^ 2 * ψ (c.2.1 w) := by
  change (upperHalfPlaneOpens : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn c.1
    (c.dom : Set ℂ)) y‖ ^ 2 * ψ (Function.invFunOn c.1 (c.dom : Set ℂ) y)) w = _
  rw [indicator_of_mem (show w ∈ (upperHalfPlaneOpens : Set ℂ) from hw), invFunOn_fwd_eq hc hw]
  have he : Function.invFunOn c.1 (c.dom : Set ℂ) =ᶠ[𝓝 w] c.2.1 :=
    Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw) fun y hy =>
      invFunOn_fwd_eq hc hy
  rw [he.deriv_eq]

theorem pushTest_pullTest (hc : c.IsConformal) (ψ : HTest) (hψ : tsupport ψ ⊆ c.dom) :
    ψ = Chart.pushTest hc (pullTest hc ψ hψ) := by
  refine Chart.eq_pushTest hc (by rw [← hc.coe_dom]; exact hψ) ?_
  rintro z ⟨w, hw, rfl⟩
  rw [hc.2.2 w hw, pullTest_apply hc ψ hψ hw]
  have h1 := deriv_fwd_mul_deriv_inv hc hw
  have h2 : ‖deriv c.2.1 w‖ ^ 2 * ‖deriv c.1 (c.2.1 w)‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, mul_comm, h1, norm_one, one_pow]
  calc ψ (c.2.1 w) = (‖deriv c.2.1 w‖ ^ 2 * ‖deriv c.1 (c.2.1 w)‖ ^ 2) * ψ (c.2.1 w) := by
        rw [h2, one_mul]
    _ = _ := by ring

theorem exists_pullTest (hc : c.IsConformal) (ψ : HTest) (hψ : tsupport ψ ⊆ c.dom) :
    ∃ φ : HTest, ψ = Chart.pushTest hc φ ∧
      ∀ w ∈ QuantumZipper.H, φ w = ‖deriv c.2.1 w‖ ^ 2 * ψ (c.2.1 w) :=
  ⟨pullTest hc ψ hψ, pushTest_pullTest hc ψ hψ, fun _ hw => pullTest_apply hc ψ hψ hw⟩

/-- The support of a transported test lies in the image of the support. -/
theorem tsupport_pushTest_subset_image (hc : c.IsConformal) (φ : HTest) :
    tsupport (Chart.pushTest hc φ) ⊆ c.2.1 '' tsupport φ := by
  have hK : IsCompact (c.2.1 '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hc.1.continuousOn.mono φ.tsupport_subset)
  refine closure_minimal (fun z hz => ?_) hK.isClosed
  by_cases hd : z ∈ c.dom
  · rw [Function.mem_support, Chart.pushTest_apply_of_mem hc φ hd] at hz
    have hφ : c.1 z ∈ tsupport φ := subset_tsupport _ (right_ne_zero_of_mul hz)
    exact ⟨c.1 z, hφ, hc.inv_fwd hd⟩
  · exact absurd (Chart.pushTest_apply_of_notMem hc φ hd) hz

end Pull

section Loewner

variable {W : ℝ → ℝ} {t : ℝ}

/-- **IG I's conditional variance is the covariance on the chart domain.** -/
theorem cov_dom_eq_energy (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (ψ : HTest)
    (hψ : tsupport ψ ⊆ (lchart W t).dom) :
    zeroGFFTestCov ((lchart W t).dom : Set ℂ) ψ ψ = InteractingSLE.loewnerGreenEnergy W t ψ := by
  have hc := isConformal_lchart hW hW0 ht
  obtain ⟨φ, e, hφ⟩ := exists_pullTest hc ψ hψ
  have h0 : ∀ y ∉ QuantumZipper.fwdMapInv W t '' QuantumZipper.H, ψ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (by
      have := hψ h
      rw [hc.coe_dom] at this
      exact this)
  have h1 : ∀ z ∈ QuantumZipper.H, ψ (QuantumZipper.fwdMapInv W t z) *
      ‖deriv (QuantumZipper.fwdMapInv W t) z‖ ^ 2 = φ z := fun z hz => by
    rw [hφ z hz, mul_comm]
    rfl
  rw [loewnerGreenEnergy_eq_cov hW hW0 ht φ h0 h1, e]
  exact Chart.zeroGFFTestCov_pushTest hc φ φ

/-- A test supported in the chart domain avoids the hull. -/
theorem disjoint_hull_of_dom (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {ψ : HTest}
    (hψ : tsupport ψ ⊆ (lchart W t).dom) : Disjoint (tsupport ψ) (QuantumZipper.fwdHull W t) := by
  rw [Set.disjoint_left]
  intro z hz hzK
  obtain ⟨hzi, u, hu⟩ := (Chart.mem_dom_loewner_iff hW hW0 ht).1 (hψ hz)
  exact InteractingSLE.Ito.notMem_fwdHull_of_isForwardSol hW hzi ht hu hzK

theorem continuousOn_couplingMean (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (κ : ℝ)
    {u : ℂ → ℝ} (hu : ContinuousOn u QuantumZipper.H) :
    ContinuousOn (InteractingSLE.couplingMean κ W t u) (lchart W t).dom := by
  have hc := isConformal_lchart hW hW0 ht
  have h1 : ContinuousOn (fun z => u (QuantumZipper.fwdMap W t z)) (lchart W t).dom :=
    hu.comp hc.differentiableOn_fwd.continuousOn fun z hz => hc.fwd_mem hz
  have h2 := Chart.continuousOn_lift_loewner hW hW0 ht
  refine h1.sub (continuousOn_const.mul ?_)
  refine h2.congr fun z _ => ?_
  show (QuantumZipper.logDerivFwd W t z).im = (QuantumZipper.logDerivFwd W t z).im + 0
  rw [add_zero]

end Loewner

/-! ### The conditional law through a random chart, with a function as mean -/

section Cond

variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Leo's random-chart law with a mean function continuous on the chart domain.** -/
theorem condExp_cexp_pushTest_fun (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → Chart} (hc : ∀ ω, (c ω).IsConformal)
    (hdom : ∀ z, MeasurableSet[𝒢] {ω | z ∈ (c ω).dom})
    (hfwd : ∀ z, Measurable[𝒢] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).1 z))
    {h : Ω → HField} (hh : Measurable h) {m : Ω → ℂ → ℝ}
    (hm : ∀ ω, ContinuousOn (m ω) (c ω).dom)
    (hcond : ∀ ψ : HTest, ∀ᵐ ω ∂P, tsupport ψ ⊆ (c ω).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * ((∫ z, m ω z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((c ω).dom : Set ℂ) ψ ψ : ℝ) : ℂ)))
    (φ : HTest) :
    P[fun ω => Complex.exp (Complex.I * (h ω (Chart.pushTest (hc ω) φ) : ℂ)) | 𝒢] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ z, m ω z * Chart.pushTest (hc ω) φ z : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  classical
  obtain ⟨V, hVo, hsV, hVH, hVc⟩ := exists_open_between_and_isCompact_closure
    φ.hasCompactSupport.isCompact QuantumZipper.isOpen_H φ.tsupport_subset
  have hVH' : V ⊆ QuantumZipper.H := subset_closure.trans hVH
  set U : Ω → Set ℂ := fun ω => (c ω).2.1 '' V with hUdef
  set K : Ω → Set ℂ := fun ω => (c ω).2.1 '' closure V with hKdef
  have hUo : ∀ ω, IsOpen (U ω) := fun ω =>
    SmallGammaGeodesics.CC.isOpen_image_conf hVo ((hc ω).1.mono hVH') ((hc ω).injOn.mono hVH')
  have hUH : ∀ ω, U ω ⊆ (upperHalfPlaneOpens : Set ℂ) := fun ω =>
    (image_mono hVH').trans (hc ω).2.1.image_subset
  have hUK : ∀ ω, U ω ⊆ K ω := fun ω => image_mono subset_closure
  have hKc : ∀ ω, IsCompact (K ω) := fun ω =>
    hVc.image_of_continuousOn ((hc ω).1.continuousOn.mono hVH)
  have hKdom : ∀ ω, K ω ⊆ (c ω).dom := fun ω => by
    rintro _ ⟨w, hw, rfl⟩
    exact (hc ω).inv_mem_dom (hVH hw)
  have hint : ∀ ω, Integrable ((K ω).indicator (m ω)) := fun ω =>
    (integrable_indicator_iff (hKc ω).isClosed.measurableSet).2
      (((hm ω).mono (hKdom ω)).integrableOn_compact (hKc ω))
  set Ψ : Ω → HTest → ℂ := fun ω ψ =>
    Complex.exp (Complex.I * ((∫ z, m ω z * ψ z : ℝ) : ℂ) -
      (((1 / 2 : ℝ) * zeroGFFTestCov ((c ω).dom : Set ℂ) ψ ψ : ℝ) : ℂ)) with hΨdef
  have hΨ : ∀ ω, ∃ μ : Measure HField, IsProbabilityMeasure μ ∧
      ∀ ψ : HTest, tsupport ψ ⊆ U ω → ∫ v, Complex.exp (Complex.I * (v ψ : ℂ)) ∂μ = Ψ ω ψ := by
    intro ω
    obtain ⟨μ, hμP, hμ⟩ := InteractingSLE.RandomTest.exists_gaussExtLaw (hc ω).dom_subset
      (regular hWin ((K ω).indicator (m ω)))
    refine ⟨μ, hμP, fun ψ hψ => ?_⟩
    rw [hμ ψ, N25_2.regular_apply ((hint ω).locallyIntegrable.locallyIntegrableOn _)]
    simp only [hΨdef]
    congr 4
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K ω
    · simp only [indicator_of_mem hz]
    · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (hUK ω (hψ h'))
      simp only [this, mul_zero]
  have hcond' : ∀ ψ : HTest, ∀ᵐ ω ∂P, tsupport ψ ⊆ U ω →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | 𝒢] ω = Ψ ω ψ := fun ψ => by
    filter_upwards [hcond ψ] with ω hω hψ
    exact hω (hψ.trans ((hUK ω).trans (hKdom ω)))
  have hT : ∀ z, Measurable[𝒢] fun ω => Chart.pushTest (hc ω) φ z := fun z =>
    @Chart.measurable_pushTest_apply Ω 𝒢 c hc hdom hfwd φ z
  have hTU : ∀ ω, tsupport (Chart.pushTest (hc ω) φ) ⊆ U ω := fun ω =>
    (tsupport_pushTest_subset_image (hc ω) φ).trans (image_mono hsV)
  have key := InteractingSLE.RandomTest.condExp_cexp_apply_ae_eq_of_subset h𝒢 hh hUo hUH hΨ
    hcond' hT hTU
  refine key.trans (Eventually.of_forall fun ω => ?_)
  simp only [hΨdef, Chart.zeroGFFTestCov_pushTest (hc ω) φ φ]

end Cond

/-! ### IG I's frozen clause at a stop of the driving filtration -/

section Coupling

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **IG I's frozen clause at a stop, on the tests supported in the chart domain.** -/
theorem hcond_of_coupling (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (hWc : ∀ ω, Continuous fun s : ℝ => W s.toNNReal ω) (hW0 : ∀ ω, W 0 ω = 0)
    {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR
        (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (InteractingSLE.forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (u ω))
    (ψ : HTest) :
    ∀ᵐ ω ∂P, tsupport ψ ⊆ (lchart (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | hτ.measurableSpace] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0) (u ω) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((lchart (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)).dom : Set ℂ) ψ ψ : ℝ) : ℂ)) := by
  obtain ⟨-, -, -, hX', hfr⟩ := hC
  have key := (hfr τ hτ hτζ).2 u hu ψ
  filter_upwards [key] with ω hω hψ
  have ht : (0 : ℝ) ≤ ((τ ω).untopD 0 : ℝ≥0) := NNReal.coe_nonneg _
  rw [hω (disjoint_hull_of_dom (hWc ω) (by simp [hW0]) ht hψ),
    cov_dom_eq_energy (hWc ω) (by simp [hW0]) ht ψ hψ]

end Coupling

/-! ### The active field at a stop -/

section Active

variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The conditional characteristic function of the active field**, from the frozen clause on the
chart domain with the coupling mean. -/
theorem condExp_cexp_active_fun (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → Stage} {s : Ω → NNReal}
    (hW : ∀ ω, Continuous (A ω).toDrive.realDriver) (hW0 : ∀ ω, (A ω).toDrive.realDriver 0 = 0)
    (hdom : ∀ z, MeasurableSet[𝒢] {ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom})
    (hfwd : ∀ z, Measurable[𝒢] ({ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom}.indicator
      fun ω => (lchart (A ω).toDrive.realDriver (s ω)).1 z))
    {h : Ω → HField} (hh : Measurable h) (κ : ℝ) {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, ContinuousOn (u ω) QuantumZipper.H)
    (hcond : ∀ ψ : HTest, ∀ᵐ ω ∂P, tsupport ψ ⊆ (lchart (A ω).toDrive.realDriver (s ω)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ (A ω).toDrive.realDriver
            (s ω) (u ω) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((lchart (A ω).toDrive.realDriver (s ω)).dom : Set ℂ)
            ψ ψ : ℝ) : ℂ)))
    (φ : HTest)
    (hL : Measurable[𝒢] fun ω =>
      ∫ w, chi κ * logTerm (A ω).toDrive.realDriver (s ω) w * φ w) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) (s ω) φ : ℂ)) | 𝒢] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ w, u ω w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  have hc := fun ω => isConformal_lchart (hW ω) (hW0 ω) (s ω).2
  set L : Ω → ℝ := fun ω => ∫ w, chi κ * logTerm (A ω).toDrive.realDriver (s ω) w * φ w
    with hLdef
  have key := condExp_cexp_pushTest_fun (P := P) h𝒢 hc hdom hfwd hh
    (fun ω => continuousOn_couplingMean (hW ω) (hW0 ω) (s ω).2 κ (hu ω)) hcond φ
  have e1 : (fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) (s ω) φ : ℂ))) =
      fun ω => Complex.exp (Complex.I * (L ω : ℂ)) *
        Complex.exp (Complex.I * (h ω (Chart.pushTest (hc ω) φ) : ℂ)) := by
    funext ω
    rw [← Complex.exp_add, active_apply (A ω) (hW ω) (hW0 ω)]
    congr 1
    push_cast
    ring
  rw [e1]
  refine (condExp_phase_mul h𝒢 hL _).trans ?_
  filter_upwards [key] with ω hω
  rw [hω, ← Complex.exp_add]
  have hm := mean_active (hW ω) (hW0 ω) (s ω).2 κ (hu ω) φ
  congr 1
  rw [← hm]
  simp only [hLdef]
  push_cast
  ring_nf
  exact congrArg (· + _) (add_comm _ _)

theorem realDriver_eq_rpath (a : Stage) :
    a.toDrive.realDriver = InteractingSLE.Ito.rpath (fun t => a.W t) := rfl

theorem continuous_W_of_realDriver {a : Stage} (h : Continuous a.toDrive.realDriver) :
    Continuous fun t : ℝ≥0 => a.W t := by
  have e : (fun t : ℝ≥0 => a.W t) = a.toDrive.realDriver ∘ (fun t : ℝ≥0 => (t : ℝ)) := by
    funext t
    simp [Drive.realDriver]
  rw [e]
  exact h.comp NNReal.continuous_coe

/-- **The active field given a σ-algebra for which the stop and the stopped driver are measurable.**
The chart and the log term are then measurable (Leo's `loewnerChartAtTime` lemmas). -/
theorem condExp_cexp_active_meas (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → Stage} {s : Ω → NNReal}
    (hW : ∀ ω, Continuous (A ω).toDrive.realDriver) (hW0 : ∀ ω, (A ω).W 0 = 0)
    (hs : Measurable[𝒢] s) (hWs : ∀ t, Measurable[𝒢] fun ω => (A ω).W (min t (s ω)))
    {h : Ω → HField} (hh : Measurable h) (κ : ℝ) {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, ContinuousOn (u ω) QuantumZipper.H)
    (hcond : ∀ ψ : HTest, ∀ᵐ ω ∂P, tsupport ψ ⊆ (lchart (A ω).toDrive.realDriver (s ω)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ (A ω).toDrive.realDriver
            (s ω) (u ω) z * ψ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * zeroGFFTestCov ((lchart (A ω).toDrive.realDriver (s ω)).dom : Set ℂ)
            ψ ψ : ℝ) : ℂ)))
    (φ : HTest) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) (s ω) φ : ℂ)) | 𝒢] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ w, u ω w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  have hW0' : ∀ ω, (A ω).toDrive.realDriver 0 = 0 := fun ω => by simp [Drive.realDriver, hW0]
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 => (A ω).W t := fun ω => continuous_W_of_realDriver (hW ω)
  have hWs' : ∀ t, Measurable[𝒢] (Chart.stoppedDrv (fun t ω => (A ω).W t) s t) := hWs
  have hdom : ∀ z, MeasurableSet[𝒢] {ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom} :=
    Chart.measurableSet_mem_dom_loewnerChartAtTime (W := fun t ω => (A ω).W t) h𝒢 hWc hW0 hs hWs'
  have hfwd : ∀ z, Measurable[𝒢] ({ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom}.indicator
      fun ω => (lchart (A ω).toDrive.realDriver (s ω)).1 z) :=
    Chart.measurable_indicator_fwd_loewnerChartAtTime (W := fun t ω => (A ω).W t) h𝒢 hWc hW0 hs hWs'
  have hlift : ∀ z, Measurable[𝒢] ({ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom}.indicator
      fun ω => (lchart (A ω).toDrive.realDriver (s ω)).2.2 z) :=
    Chart.measurable_indicator_lift_loewnerChartAtTime (W := fun t ω => (A ω).W t) h𝒢 hWc hW0 hs
      hWs'
  have hc := fun ω => isConformal_lchart (hW ω) (hW0' ω) (s ω).2
  have hT0 := @Chart.measurable_chartTransport_random' Ω 𝒢
    (fun ω => lchart (A ω).toDrive.realDriver (s ω)) hc hdom hfwd hlift
    (fun ω => Chart.continuousOn_lift_loewner (hW ω) (hW0' ω) (s ω).2)
    (fun _ => (0 : HField)) (measurable_const : Measurable[𝒢] fun _ : Ω => (0 : HField)) 1 0 (chi κ)
  have hL : Measurable[𝒢] fun ω =>
      ∫ w, chi κ * logTerm (A ω).toDrive.realDriver (s ω) w * φ w := by
    have e : (fun ω => ∫ w, chi κ * logTerm (A ω).toDrive.realDriver (s ω) w * φ w) =
        fun ω => Chart.chartTransport (hc ω) 1 0 (chi κ) 0 φ := by
      funext ω
      have h1 := active_apply (A ω) (hW ω) (hW0' ω) κ 0 (s ω) φ
      rw [active_eq (A ω) (hW ω) (hW0' ω)] at h1
      rw [h1]
      simp
    rw [e]
    exact (LQGMetric.measurable_distOn_apply φ).comp hT0
  exact condExp_cexp_active_fun h𝒢 hW hW0' hdom hfwd hh κ hu hcond φ hL

end Active

/-! ### At a stop of the driving filtration of IG I's coupling -/

section Stop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {A : Ω → Stage} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **Item 3 at the stop: the active field of IG I's coupling given `𝓕_τ`.** For a stopping time
`τ < ζ` of the driving filtration, with the stop and the stopped driver `𝓕_τ`-measurable, the
active field `active_κ(h)` at `τ` has, given `𝓕_τ`, the characteristic functional of the GFF on
`H` with the bounded harmonic mean `u` of the centred marks at `τ`. -/
theorem condExp_cexp_active_stop
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 (fun t ω => (A ω).W t) VL VR B
      ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving (fun t ω => (A ω).W t) VL VR ζ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (hW : ∀ ω, Continuous (A ω).toDrive.realDriver) (hW0 : ∀ ω, (A ω).W 0 = 0)
    (hs : Measurable[hτ.measurableSpace] fun ω => (τ ω).untopD 0)
    (hWs : ∀ t, Measurable[hτ.measurableSpace] fun ω => (A ω).W (min t ((τ ω).untopD 0)))
    {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR
        (fun i => VL i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0))
        (fun i => VR i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0)))
      (InteractingSLE.forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0))
        (fun i => VR i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0)))
      (u ω))
    (φ : HTest) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) ((τ ω).untopD 0) φ : ℂ)) |
        hτ.measurableSpace] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ w, u ω w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  have hhm : Measurable h := hC.2.1
  have hWc : ∀ ω, Continuous fun s : ℝ => (fun t ω => (A ω).W t) s.toNNReal ω := hW
  have hcond := fun ψ => hcond_of_coupling hC hX hτ hτζ hWc hW0 hu ψ
  exact condExp_cexp_active_meas hτ.measurableSpace_le hW hW0 hs hWs hhm κ
    (fun ω => fun z hz => ((hu ω).1 z hz).1.continuousAt.continuousWithinAt) hcond φ

end Stop

end IGBlueprint.Lib.N37_3
