import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N24_5DCore
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N21_3ExtLog

/-! # Conformal pullbacks of field constants and exterior charts -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.PlaneTurn

open IGBlueprint

/-! ### A conformal chart moves constant shifts of the field through `pullAdd` -/

section Chart

variable {U V : Window} {f : ℂ → ℂ}

/-- The change of variables for a conformal pullback, including pointwise evaluation of the
pushed test. -/
theorem pullAdd_formula_with_testValues (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U,
      (∀ φ y, P φ y = (f '' points V).indicator (fun z =>
        ‖deriv (Function.invFunOn f (points V)) z‖ ^ 2 * φ (Function.invFunOn f (points V) z)) y) ∧
      (∀ φ, mass (P φ) = mass φ) ∧
      ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (h : Fld U) (φ : Test V),
        pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  have hd0 : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hU hz
  set P : Test V → Test U := fun φ =>
    asTest U (SupercriticalConformalCovariance.confPushTest hbij φ)
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  refine ⟨P, hval, fun φ => ?_, fun g hg h φ => ?_⟩
  · have h1 := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hbij φ
      (fun _ => 1)
    simp only [one_mul] at h1
    rw [mass, mass, ← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hval φ y)
  have hspec : PullAdd f g h (pullAdd V f g h) := by
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec φ
  have hψe : ψ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
  rw [hkφ, hψe]

/-- For an injective holomorphic `f : V → U`, `pullAdd V f g h φ = h (P φ) + ∫ g φ` with a test
`P φ` (the conformal push onto `f V`) independent of `h` and `g`, of the same mass as `φ`. -/
theorem pullAdd_formula (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U, (∀ φ, mass (P φ) = mass φ) ∧
      ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (h : Fld U) (φ : Test V),
        pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  obtain ⟨P, -, hmass, hformula⟩ := pullAdd_formula_with_testValues hd hi hU
  exact ⟨P, hmass, hformula⟩

/-- **Shifting the field by `c` and the added function by `-c'` shifts the pullback by
`c - c'`.** Only the values of the added functions on `V` matter. -/
theorem pullAdd_shift (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {g g' : ℂ → ℝ} (hg : ContinuousOn g (points V))
    (c c' : ℝ) (hg' : EqOn g' (fun z => g z - c') (points V)) (h : Fld U) :
    pullAdd V f g' (shift h c) = shift (pullAdd V f g h) (c - c') := by
  obtain ⟨P, hm, hP⟩ := pullAdd_formula hd hi hU
  have hgc : ContinuousOn g' (points V) := (hg.sub continuousOn_const).congr hg'
  refine DFunLike.ext _ _ fun φ => ?_
  rw [hP g' hgc, N21_2.shift_apply_window, N21_2.shift_apply_window, hP g hg, hm]
  have he : ∫ z, g' z * φ z = ∫ z, (g z * φ z - c' * φ z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · show g' z * φ z = g z * φ z - c' * φ z
      rw [hg' hz]; ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      show g' z * φ z = g z * φ z - c' * φ z
      rw [h0]; ring
  rw [he, integral_sub (N25_2.integrable_mul_test hg φ)
    (N25_2.integrable_mul_test (continuousOn_const (c := c')) φ), integral_const_mul, mass]
  ring

end Chart

/-! ### The exterior chart of the time-zero hull -/

section Exterior

theorem points_punctured : points punctured = (N21_3.puncDisc : Set ℂ) := by
  show interior (D \ {0}) = Metric.ball 0 1 \ {0}
  exact (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem continuousOn_chartTerm {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    ContinuousOn (e.chartTerm p s) (e.exterior s) := by
  have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn
  have hL := (N21_3.extLog_L_spec hf).1.continuousOn
  unfold PlaneRay.chartTerm
  exact ((((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hQ)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL))).add
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQ))).add
    continuousOn_const).sub continuousOn_const

/-- **The plane-to-punctured-disc pullback of `aligned` moves a constant shift of the field.** -/
theorem exterior_shift {e : PlaneRay} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (p : Seed)
    (H : PlaneField) (c : ℝ) :
    pullAdd punctured (localCoord (e.inv 0)) (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z))
        (shift H c) =
      shift (pullAdd punctured (localCoord (e.inv 0))
        (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) H) c := by
  have hF := N21_3.isConformalBijection_chart hf
  have hd : DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured) := by
    rw [points_punctured]; exact hF.1
  have hi : InjOn (localCoord (e.inv 0)) (points punctured) := by
    rw [points_punctured]; exact hF.2.injOn
  have hU : MapsTo (localCoord (e.inv 0)) (points punctured) (points (⊤ : Window)) :=
    fun _ _ => by show _ ∈ ((⊤ : Window) : Set ℂ); rw [N24_5.coe_top_window]; exact mem_univ _
  have hmaps : MapsTo (localCoord (e.inv 0)) (points punctured) (e.exterior 0) := by
    rw [points_punctured, ← N21_3.exterior_eq hf]
    exact fun w hw => ⟨w, hw, rfl⟩
  have hg : ContinuousOn (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) (points punctured) :=
    ((continuousOn_chartTerm hf p).comp hd.continuousOn hmaps).neg
  have h := pullAdd_shift hd hi hU hg c 0 (fun z _ => (sub_zero _).symm) H
  rw [sub_zero] at h
  exact h

end Exterior

end IGBlueprint.Lib.PlaneTurn
