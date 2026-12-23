import IGBlueprint.ContourCells
import IGBlueprint.Lib.N28_4Stationary
import IGBlueprint.Lib.N29_1BankPush
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N2_3Patch

/-!
# Node 34.4: the field of a lens at one test is the plane field at a pushed test

A conformal pullback of a plane field, with a continuous drift, evaluated at a test function is
the field at the test pushed forward by the map, plus the integral of the drift.  For the lens
field the map is the projected chart moved by the base point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Classical
open TopologicalSpace (Opens)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC

/-- The pushed test at an image point, with the Jacobian. -/
theorem confPush_forward {V W : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f V W)
    (φ : Test V) {z : ℂ} (hz : z ∈ points V) :
    confPushTest hf φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
  have hfz : f z ∈ points W := hf.2.mapsTo hz
  have he : confPushTest hf φ (f z) =
      ‖deriv (invFunOn f V) (f z)‖ ^ 2 * φ (invFunOn f V (f z)) := confPullFun_of_mem hfz
  have hl : invFunOn f V (f z) = z := hf.2.injOn.leftInvOn_invFunOn hz
  have h1 := (hf.1.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
  have h2 := ((inverse_conformal hf).1.differentiableAt (W.isOpen.mem_nhds hfz)).hasDerivAt
  have h4 : (id : ℂ → ℂ) =ᶠ[𝓝 z] invFunOn f V ∘ f :=
    eventuallyEq_of_mem (V.isOpen.mem_nhds hz) fun y hy => (hf.2.injOn.leftInvOn_invFunOn hy).symm
  have h : deriv (invFunOn f V) (f z) * deriv f z = 1 :=
    ((h2.comp z h1).congr_of_eventuallyEq h4).unique (hasDerivAt_id z)
  have hn : ‖deriv (invFunOn f V) (f z)‖ * ‖deriv f z‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [he, hl]
  calc ‖deriv (invFunOn f V) (f z)‖ ^ 2 * φ z * ‖deriv f z‖ ^ 2
      = (‖deriv (invFunOn f V) (f z)‖ * ‖deriv f z‖) ^ 2 * φ z := by ring
    _ = φ z := by rw [hn]; ring

theorem deriv_ne_zero_of_conformal {V W : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f V W)
    {z : ℂ} (hz : z ∈ points V) : deriv f z ≠ 0 := by
  have hfz : f z ∈ points W := hf.2.mapsTo hz
  have h1 := (hf.1.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
  have h2 := ((inverse_conformal hf).1.differentiableAt (W.isOpen.mem_nhds hfz)).hasDerivAt
  have h4 : (id : ℂ → ℂ) =ᶠ[𝓝 z] invFunOn f V ∘ f :=
    eventuallyEq_of_mem (V.isOpen.mem_nhds hz) fun y hy => (hf.2.injOn.leftInvOn_invFunOn hy).symm
  have h : deriv (invFunOn f V) (f z) * deriv f z = 1 :=
    ((h2.comp z h1).congr_of_eventuallyEq h4).unique (hasDerivAt_id z)
  intro h0
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- The pushed test is the only test on a larger window with these values. -/
theorem push_unique {V W U : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f V W) (φ : Test V)
    (ψ : Test U) (hs : tsupport ψ ⊆ f '' points V)
    (hψ : ∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z) (w : ℂ) :
    ψ w = confPushTest hf φ w := by
  by_cases hw : w ∈ points W
  · obtain ⟨z, hz, rfl⟩ := hf.2.surjOn hw
    have hne : ‖deriv f z‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.2 (deriv_ne_zero_of_conformal hf hz))
    exact mul_right_cancel₀ hne ((hψ z hz).trans (confPush_forward hf φ hz).symm)
  · have h1 : w ∉ tsupport ψ := fun hm => hw (by
      have hi : f '' points V = points W := hf.2.image_eq
      exact hi ▸ hs hm)
    have h2 : w ∉ tsupport (confPushTest hf φ) := fun hm =>
      hw ((confPushTest hf φ).tsupport_subset hm)
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]

/-- A pullback of a plane field at a test: the pushed test and the integral of the drift. -/
theorem pullAdd_conformal_apply {V W : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f V W)
    {g : ℂ → ℝ} (hg : ContinuousOn g (points V)) (h : PlaneField) (φ : Test V) :
    pullAdd V f g h φ = h (asTest ⊤ (confPushTest hf φ)) + ∫ z, g z * φ z := by
  have htop : ∀ χ : Test W, tsupport χ ⊆ points ⊤ := fun _ => subset_univ _
  have has : ∀ χ : Test W, testIncl W ⊤ χ = asTest ⊤ χ := fun χ => by
    ext z
    rw [coe_testIncl le_top, IGBlueprint.Lib.N2_3.coe_asTest χ (htop χ)]
  have himg : f '' points V = points W := hf.2.image_eq
  have hex : PullAdd f g h
      (distPullback hf (restrictDist W h) + Distribution.ofFun V g volume ⊤) := by
    intro ψ
    refine ⟨asTest ⊤ (confPushTest hf ψ), ?_, fun z hz => ?_, ?_⟩
    · rw [IGBlueprint.Lib.N2_3.coe_asTest _ (htop _), himg]
      exact (confPushTest hf ψ).tsupport_subset
    · rw [IGBlueprint.Lib.N2_3.coe_asTest _ (htop _)]
      exact confPush_forward hf ψ hz
    · show distPullback hf (restrictDist W h) ψ + Distribution.ofFun V g volume ⊤ ψ = _
      rw [distPullback_apply, restrictDist_apply, has,
        Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
      congr 1
      congr 1
      funext z
      rw [smul_eq_mul, mul_comm]
  have hsp : PullAdd f g h (pullAdd V f g h) :=
    Classical.epsilon_spec (p := PullAdd f g h) ⟨_, hex⟩
  obtain ⟨ψ, hψs, hψ, he⟩ := hsp φ
  have e : ψ = asTest ⊤ (confPushTest hf φ) := by
    ext w
    rw [IGBlueprint.Lib.N2_3.coe_asTest _ (htop _)]
    exact push_unique hf φ ψ hψs hψ w
  rw [he, e]

/-- The projected chart of a lens, moved to the base point, maps the half plane conformally onto
the window of the lens. -/
theorem lens_conformal {l : Lens} (hv : l.valid) (z : ℂ)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom)) :
    IsConformalBijection (fun ζ => l.project ζ + z) (points hWin) (points (l.window z)) := by
  have hb : BijOn (pt ∘ unpack ∘ l.chart) half (onSphere l.dom) := hv.1.2.2.1
  have hmem : ∀ w ∈ H, l.liftMap w ∈ points l.dom := fun w hw => by
    obtain ⟨y, hy, e⟩ := hb.mapsTo (mem_image_of_mem pt hw)
    have e' : y = l.liftMap w := OnePoint.coe_injective e
    exact e' ▸ hy
  have hsurj : ∀ y ∈ points l.dom, ∃ w ∈ H, l.liftMap w = y := fun y hy => by
    obtain ⟨ζ, ⟨w, hw, rfl⟩, e⟩ := hb.surjOn (mem_image_of_mem pt hy)
    exact ⟨w, hw, OnePoint.coe_injective e⟩
  have hinjl : InjOn l.liftMap H := fun a ha b hb' h => by
    have h' : (pt ∘ unpack ∘ l.chart) (pt a) = (pt ∘ unpack ∘ l.chart) (pt b) := congrArg pt h
    exact OnePoint.coe_injective
      (hb.injOn (mem_image_of_mem pt ha) (mem_image_of_mem pt hb') h')
  have hd : DifferentiableOn ℂ l.liftMap H := fun w hw =>
    (hv.1.2.2.2.2 w (mem_image_of_mem pt hw)
      (by exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hpts : points (l.window z) = (fun x => x + z) '' (Complex.exp '' points l.dom) := by
    change interior ((fun x => x + z) '' (Complex.exp '' points l.dom)) = _
    exact ((Homeomorph.addRight z).isOpenMap _
      (Complex.isOpenMap_exp _ l.dom.isOpen)).interior_eq
  rw [hpts]
  refine ⟨(hd.cexp).add_const z, ?_, ?_, ?_⟩
  · intro w hw
    exact ⟨_, ⟨_, hmem w hw, rfl⟩, rfl⟩
  · intro a ha b hb' h
    exact hinjl ha hb' (hinj (hmem a ha) (hmem b hb') h)
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨w, hw, h⟩ := hsurj y hy
    refine ⟨w, hw, ?_⟩
    change Complex.exp (l.liftMap w) + z = Complex.exp y + z
    rw [h]

/-- The drift of the unsigned lens field. -/
def lensDrift (l : Lens) (k : ℝ) (x : ℂ) : ℝ :=
  (0 : ℝ) * (Seed.flow k 0 0).σ -
    ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap x).im -
    (Seed.flow k 0 0).b * (l.liftMap x).re - (Seed.flow k 0 0).σ * l.argument x

theorem continuousOn_lensDrift {l : Lens} (hv : l.valid) (k : ℝ) :
    ContinuousOn (lensDrift l k) H := by
  have hd : DifferentiableOn ℂ l.liftMap H := fun w hw =>
    (hv.1.2.2.2.2 w (mem_image_of_mem pt hw)
      (by exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hc := hd.continuousOn
  have ha := N29_8.continuousOn_argument hv
  unfold lensDrift
  exact ((continuousOn_const.sub (continuousOn_const.mul
    (Complex.continuous_im.comp_continuousOn hc))).sub (continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn hc))).sub (continuousOn_const.mul ha)

/-- The unsigned lens field at a test is the plane field at the pushed test, plus the drift. -/
theorem lens_unsigned_apply {l : Lens} (hv : l.valid) (k : ℝ) (z : ℂ)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom)) (h : PlaneField) (φ : HTest) :
    l.unsigned k z h φ =
      h (asTest ⊤ (confPushTest (lens_conformal hv z hinj) φ)) + ∫ x, lensDrift l k x * φ x := by
  have h0 : InjOn (fun u => Complex.exp u + 0) (points l.dom) := fun a ha b hb e => by
    refine hinj ha hb ?_
    simp only [add_zero] at e
    change Complex.exp a + z = Complex.exp b + z
    rw [e]
  have hproj : IsConformalBijection l.project (points hWin) (points (l.window 0)) := by
    simpa only [add_zero] using lens_conformal hv 0 h0
  change pullAdd hWin l.project (lensDrift l k) (moveField ⊤ z 0 h) φ = _
  rw [pullAdd_conformal_apply hproj (continuousOn_lensDrift hv k)]
  have hm : moveField ⊤ z 0 h (asTest ⊤ (confPushTest hproj φ)) =
      h (IGBlueprint.Lib.N28_4.movePush z (asTest ⊤ (confPushTest hproj φ))) := by
    refine (IGBlueprint.Lib.N28_4.pullAdd_move_apply z 0 h _).trans ?_
    rw [zero_mul, add_zero]
  rw [hm]
  congr 2
  set χ : Test ⊤ := asTest ⊤ (confPushTest hproj φ) with hχ
  have htop : tsupport (confPushTest hproj φ) ⊆ points ⊤ := subset_univ _
  have hχc : (χ : ℂ → ℝ) = confPushTest hproj φ := IGBlueprint.Lib.N2_3.coe_asTest _ htop
  have hmv : ∀ w, IGBlueprint.Lib.N28_4.movePush z χ w = χ (w - z) := fun w => by
    have := confPush_forward (IGBlueprint.Lib.N28_4.bij_move z) χ (z := w - z) (mem_univ _)
    rw [sub_add_cancel, IGBlueprint.Lib.N28_4.deriv_move, norm_one, one_pow, mul_one] at this
    exact this
  have htop' : tsupport (confPushTest (lens_conformal hv z hinj) φ) ⊆ points ⊤ := subset_univ _
  ext w
  rw [IGBlueprint.Lib.N2_3.coe_asTest _ htop']
  refine push_unique (lens_conformal hv z hinj) φ _ ?_ ?_ w
  · refine (N29_1.confPush_support_image (IGBlueprint.Lib.N28_4.bij_move z) χ).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hχc] at hy
    obtain ⟨x, hx, rfl⟩ := N29_1.confPush_support_image hproj φ hy
    exact ⟨x, φ.tsupport_subset hx, rfl⟩
  · intro x hx
    rw [hmv, add_sub_cancel_right, deriv_add_const, hχc]
    exact confPush_forward hproj φ hx

end IGBlueprint.Lib.N34_4
