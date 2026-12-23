import IGBlueprint.Lib.N34_4PushRead
import IGBlueprint.Lib.N34_4DiskEvent
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N21_3Var
import IGBlueprint.Lib.N4_6TestCode
import LQGMetric.Field.ZeroBoundary
import IGBlueprint.Lib.N2_2Integrand

/-!
# Node 34.4: the pushed test, sorted by a countable family of compacts

The window of a lens is admissible, the covariance of the pushed test is the half-plane covariance
of the test, and the covariance is continuous in a test supported in a fixed compact of the window.
The walls are sorted by the compacts of a countable family that hold the pushed test; on each
part the pushed test is a measurable function of the walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Classical Distributions
open TopologicalSpace (Opens Compacts)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC

theorem admissible_window {l : Lens} (hv : l.valid) (z : ℂ)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom)) : ZBAdmissible (l.window z) :=
  zbAdmissible_of_conf (inverse_conformal (lens_conformal hv z hinj))
    (LQGMetric.zbAdmissible_of_subset_H subset_rfl)

theorem greenCov_push {l : Lens} (hv : l.valid) (z : ℂ)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom)) (φ : HTest) :
    greenCov (points (l.window z)) (confPushTest (lens_conformal hv z hinj) φ)
      (confPushTest (lens_conformal hv z hinj) φ) = greenCov (points hWin) φ φ :=
  IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain (lens_conformal hv z hinj)
    subset_rfl (lens_conformal hv z hinj) φ φ

/-- The covariance of the window of a conformal image of the half plane is nonnegative. -/
theorem greenCov_image_nonneg {V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f (points hWin) (points V)) (p : Test V) :
    0 ≤ greenCov (points V) p p := by
  have hi := inverse_conformal hf
  rw [← IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain hi subset_rfl hi p p]
  exact IGBlueprint.Lib.N2_2Integrand.greenCov_self_nonneg _

/-- A test supported in a compact, as a test of the plane. -/
def planeTest (K : Compacts ℂ) (p : 𝓓^{⊤}_{K}(ℂ, ℝ)) : PlaneTest :=
  TestFunction.ofSupportedIn (Ω := ⊤) (subset_univ _) p

theorem continuous_greenCov_supported {V : Window} (hadm : ZBAdmissible V) (K : Compacts ℂ)
    (hKV : (K : Set ℂ) ⊆ points V) :
    Continuous fun p : 𝓓^{⊤}_{K}(ℂ, ℝ) =>
      greenCov (points V) (planeTest K p) (planeTest K p) :=
  IGBlueprint.Lib.N21_3.continuous_greenCov_param hadm K.isCompact hKV
    (Φ := planeTest K) (TestFunction.continuous_ofSupportedIn (subset_univ _))
    fun p => p.tsupport_subset

section Sorting

local instance (K : Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := borel _
local instance (K : Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := ⟨rfl⟩

variable {D : Type} [MeasurableSpace D] (Φ : D → ℂ → ℂ) (δ : D → Window) (z : ℂ) (φ : HTest)

/-- A countable dense subset of the support of the test. -/
theorem exists_support_dense :
    ∃ c : Set ℂ, c ⊆ tsupport φ ∧ c.Countable ∧ tsupport φ ⊆ closure c :=
  (TopologicalSpace.IsSeparable.of_separableSpace (tsupport φ)).exists_countable_dense_subset

def supportDense : Set ℂ := (exists_support_dense φ).choose

/-- The walls for which the compact holds the pushed test and lies in the window. -/
def pushSet (K : Compacts ℂ) : Set D :=
  {d | (∀ w ∈ supportDense φ, Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ)) ∧
    (K : Set ℂ) ⊆ (fun x => x + z) '' (Complex.exp '' points (δ d))}

theorem measurableSet_pushSet (hΦ : ∀ w, Measurable fun d => Φ d w) (hδ : Measurable δ)
    (K : Compacts ℂ) : MeasurableSet (pushSet Φ δ z φ K) := by
  refine MeasurableSet.inter ?_ ?_
  · have h1 := (measurable_gridLim hΦ).measurable
    have h2 : ∀ w, MeasurableSet {d | Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ)} := fun w =>
      ((Complex.continuous_exp.measurable.comp (h1.comp measurable_prodMk_right)).add_const z)
        K.isCompact.measurableSet
    have h3 : {d | ∀ w ∈ supportDense φ, Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ)}
        = ⋂ w ∈ supportDense φ, {d | Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ)} := by
      ext d
      simp
    have h4 : MeasurableSet
        (⋂ w ∈ supportDense φ, {d | Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ)}) :=
      MeasurableSet.biInter (exists_support_dense φ).choose_spec.2.1 fun w _ => h2 w
    rwa [← h3] at h4
  · have ho : IsOpenMap fun x : ℂ => Complex.exp x + z :=
      (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp
    have h := measurableSet_image_contains ho K.isCompact
    simp only [image_image] at h ⊢
    exact hδ h

/-- On a good wall the pushed test of the lens is supported in the compact, and is the test read
by the measurable code. -/
theorem pushSet_read {l : Lens} (hv : l.valid)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom))
    {d : D} (hΦd : EqOn (Φ d) l.liftMap (closure H \ {0})) (K : Compacts ℂ)
    (hd : ∀ w ∈ supportDense φ, Complex.exp (gridLim Φ d w) + z ∈ (K : Set ℂ))
    (τ : 𝓓^{⊤}_{K}(ℂ, ℝ))
    (hτ : ∀ f : 𝓓^{⊤}_{K}(ℂ, ℝ), (∀ y, pushRead Φ z φ d y = f y) → τ = f) :
    planeTest K τ = asTest ⊤ (confPushTest (lens_conformal hv z hinj) φ) := by
  set Ψ := confPushTest (lens_conformal hv z hinj) φ with hΨ
  have hcont : ContinuousOn (fun w => l.project w + z) H :=
    (lens_conformal hv z hinj).1.continuousOn
  have hsupp : tsupport φ ⊆ H := φ.tsupport_subset
  have hmem : ∀ w ∈ tsupport φ, l.project w + z ∈ (K : Set ℂ) := by
    intro w hw
    have hwc := (exists_support_dense φ).choose_spec.2.2 hw
    have hsub : supportDense φ ⊆ tsupport φ := (exists_support_dense φ).choose_spec.1
    have hmaps : MapsTo (fun w => l.project w + z) (supportDense φ) (K : Set ℂ) := by
      intro a ha
      have := hd a ha
      rwa [gridLim_lift hv hΦd (hsupp (hsub ha))] at this
    have := (hcont.continuousAt (hWin.isOpen.mem_nhds (hsupp hw))).continuousWithinAt
      (s := supportDense φ) |>.mem_closure hwc hmaps
    rwa [K.isCompact.isClosed.closure_eq] at this
  have hΨK : tsupport Ψ ⊆ (K : Set ℂ) := by
    refine (N29_1.confPush_support_image (lens_conformal hv z hinj) φ).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hmem w hw
  let f : 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    ⟨Ψ, Ψ.contDiff, fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hΨK h)⟩
  have e : τ = f := hτ f fun y => pushRead_eq hv hΦd z hinj φ y
  have htop : tsupport Ψ ⊆ points ⊤ := subset_univ _
  ext y
  rw [IGBlueprint.Lib.N2_3.coe_asTest _ htop, e]
  rfl

/-- Every good wall lies in the set of one compact of the countable family. -/
theorem exists_pushSet {l : Lens} (hv : l.valid)
    (hinj : InjOn (fun u => Complex.exp u + z) (points l.dom))
    {d : D} (hΦd : EqOn (Φ d) l.liftMap (closure H \ {0})) (hδd : δ d = l.dom) :
    ∃ s : Finset ℕ,
      d ∈ pushSet Φ δ z φ ⟨IGBlueprint.Lib.N2_3.kSet s, IGBlueprint.Lib.N2_3.isCompact_kSet s⟩ := by
  have hb := lens_conformal hv z hinj
  have hsupp : tsupport φ ⊆ H := φ.tsupport_subset
  have hC : IsCompact ((fun w => l.project w + z) '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hb.1.continuousOn.mono hsupp)
  have hCV : (fun w => l.project w + z) '' tsupport φ ⊆ points (l.window z) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb.2.mapsTo (hsupp hw)
  obtain ⟨n, hn⟩ := IGBlueprint.Lib.N2_3.exists_sn hC hCV
  refine ⟨IGBlueprint.Lib.N2_3.sn (l.window z) n, fun w hw => ?_, ?_⟩
  · have hw' : w ∈ tsupport φ := (exists_support_dense φ).choose_spec.1 hw
    rw [gridLim_lift hv hΦd (hsupp hw')]
    exact IGBlueprint.Lib.N2_3.oSet_subset_kSet _ (hn ⟨w, hw', rfl⟩)
  · have hpts : points (l.window z) = (fun x => x + z) '' (Complex.exp '' points l.dom) := by
      change interior ((fun x => x + z) '' (Complex.exp '' points l.dom)) = _
      exact ((Homeomorph.addRight z).isOpenMap _
        (Complex.isOpenMap_exp _ l.dom.isOpen)).interior_eq
    rw [hδd, ← hpts]
    exact IGBlueprint.Lib.N2_3.kSet_sn_subset _ n

/-- The pushed test, as a measurable function of the walls with values in the tests
supported in the compact. -/
theorem exists_pushTau (hΦ : ∀ w, Measurable fun d => Φ d w) (K : Compacts ℂ) :
    ∃ τ : D → 𝓓^{⊤}_{K}(ℂ, ℝ), Measurable τ ∧
      ∀ (d : D) (f : 𝓓^{⊤}_{K}(ℂ, ℝ)), (∀ y, pushRead Φ z φ d y = f y) → τ d = f :=
  IGBlueprint.Lib.N4_6TestCode.exists_supported_test_code K (measurable_pushRead Φ hΦ z φ)

end Sorting

end IGBlueprint.Lib.N34_4
