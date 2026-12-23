import IGBlueprint.Lib.N37_4FinLawInhA
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N37_4FinGau

/-!
# Node 37.4, inherited data: the field in the coordinates of a view

`view_formula`: the field of a view, tested in the half plane. `field_rep`: a harmonic mean in the coordinates of the view.
`field_green`: the Green form in the coordinates of the view. `field_law`: a law with the Green form of the view is a free field there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.GFF (testIncl coe_testIncl)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

/-- The chart part of the field of a view. -/
def viewShift (p : Seed) (φ : ℝ) (L : ℂ → ℂ) (α : ℂ → ℝ) (z : ℂ) : ℝ := φ * p.σ - p.A * (L z).im - p.b * (L z).re - p.σ * α z

section View

variable {B C : Window} {v : SlitView} {p : Seed} {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ}

theorem view_conf (hv : v.valid B) : IsConformalBijection (localCoord v.f) (H : Set ℂ) (points v.W) := by
  have hf := hv.2.2.2.2.1
  have hval : ∀ w ∈ H, ∃ y ∈ points v.W, v.f (pt w) = pt y := fun w hw => by
    obtain ⟨y, hy, he⟩ := hf.2.2.1.mapsTo ⟨w, hw, rfl⟩
    exact ⟨y, hy, he.symm⟩
  have hpt : ∀ w ∈ H, v.f (pt w) = pt (localCoord v.f w) := fun w hw => by
    obtain ⟨y, -, he⟩ := hval w hw
    show _ = pt (value (v.f (pt w)))
    rw [he]; rfl
  refine ⟨fun w hw => (hf.2.2.2.2 w ⟨w, hw, rfl⟩ (by rw [hpt w hw]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt,
    fun w hw => ?_, fun w hw u hu h => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, he⟩ := hval w hw
    show value (v.f (pt w)) ∈ points v.W
    rw [he]; exact hy
  · exact OnePoint.coe_injective (hf.2.2.1.injOn ⟨w, hw, rfl⟩ ⟨u, hu, rfl⟩ ((hpt w hw).trans (by rw [h]; exact (hpt u hu).symm)))
  · obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hf.2.2.1.surjOn ⟨y, hy, rfl⟩
    exact ⟨w, hw, by show value (v.f (pt w)) = y; rw [he]; rfl⟩

theorem shift_harm (hv : v.valid B) (hL : v.lifts L α) : Harmonic H (viewShift p φ L α) := by
  have hF := view_conf hv
  have h1 : Harmonic H α := N43_3Fin.Rst.lift_harm hF.1 hL.2.2
  have h2 : ∀ z ∈ H, AnalyticAt ℂ L z := fun z hz => hL.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have h3 : Harmonic H fun z => (L z).im := fun z hz => (h2 z hz).harmonicAt_im
  have h4 : Harmonic H fun z => (L z).re := fun z hz => (h2 z hz).harmonicAt_re
  have h5 : Harmonic H fun _ => φ * p.σ := fun z _ => InnerProductSpace.harmonicAt_const _
  exact ((h5.sub (InteractingSLE.Impl.harmonicOnNhd_const_mul p.A h3)).sub (InteractingSLE.Impl.harmonicOnNhd_const_mul p.b h4)).sub
    (InteractingSLE.Impl.harmonicOnNhd_const_mul p.σ h1)

/-- The transform of a test function in the half plane. -/
def viewTest (hv : v.valid B) (ψ : HTest) : Test B :=
  testIncl v.W B (SupercriticalConformalCovariance.confPushTest (U := hWin) (V := v.W) (view_conf hv) ψ)

theorem viewTest_supp (hv : v.valid B) (ψ : HTest) : tsupport (viewTest hv ψ : ℂ → ℝ) ⊆ points v.W := by
  unfold viewTest
  rw [coe_testIncl hv.1]; exact (SupercriticalConformalCovariance.confPushTest _ ψ).tsupport_subset

theorem viewTest_green (hv : v.valid B) (ψ : HTest) :
    greenCov (points v.W) (viewTest hv ψ) (viewTest hv ψ) = greenCov (points hWin) ψ ψ := by
  unfold viewTest
  rw [coe_testIncl hv.1]
  exact SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal (U := hWin) (V := v.W) (view_conf hv) ψ ψ

theorem viewTest_integral (hv : v.valid B) (u : ℂ → ℝ) (ψ : HTest) : ∫ y, u y * viewTest hv ψ y = ∫ z, u (localCoord v.f z) * ψ z := by
  unfold viewTest
  rw [coe_testIncl hv.1]
  exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (U := hWin) (V := v.W) (view_conf hv) ψ u

/-- The field in the coordinates of the view, from the field in a window. -/
def viewField (v : SlitView) (p : Seed) (φ : ℝ) (L : ℂ → ℂ) (α : ℂ → ℝ) (k : Fld C) : HField :=
  pullAdd hWin (localCoord v.f) (viewShift p φ L α) k

/-- **The field of a view, tested in the half plane.** -/
theorem view_formula (hBC : B ≤ C) (hv : v.valid B) (hL : v.lifts L α) (k : Fld C) (ψ : HTest) :
    viewField v p φ L α k ψ = restrictField B k (viewTest hv ψ) + ∫ z, viewShift p φ L α z * ψ z := by
  have hF := view_conf hv
  obtain ⟨R, hR, -, hRf⟩ := N21_2Fin.pullAdd_formula_with_testValues (U := C) (V := hWin) hF.1 hF.2.injOn (hF.2.mapsTo.mono_right (hv.1.trans hBC))
  have hc : ContinuousOn (viewShift p φ L α) (points hWin) := fun z hz =>
    ((shift_harm hv hL) z hz).1.continuousAt.continuousWithinAt
  rw [part_apply hBC]
  have e : testIncl B C (viewTest hv ψ) = R ψ := DFunLike.coe_injective (by
    rw [coe_testIncl hBC]
    unfold viewTest
    rw [coe_testIncl hv.1]
    funext y
    rw [hR, show localCoord v.f '' points hWin = points v.W from hF.2.image_eq]
    rfl)
  rw [e]
  exact hRf _ hc k ψ

theorem restrict_self (k : Fld B) : restrictField B k = k := N25_2Pin.fld_ext fun ψ => by
  rw [part_apply le_rfl]
  exact congrArg k (DFunLike.coe_injective (coe_testIncl le_rfl ψ))

theorem viewField_restrict (hBC : B ≤ C) (hv : v.valid B) (hL : v.lifts L α) (k : Fld C) :
    viewField v p φ L α k = viewField v p φ L α (restrictField B k) := N25_2Pin.fld_ext fun ψ => by
  rw [view_formula hBC hv hL, view_formula le_rfl hv hL, restrict_self]

theorem measurable_viewField (hv : v.valid B) (hL : v.lifts L α) : Measurable (viewField v p φ L α : Fld B → HField) :=
  N25_2.measurable_fld_iff.2 fun ψ => by
    simp only [view_formula le_rfl hv hL, restrict_self]
    exact (measurable_distOn_apply _).add_const _

/-- A harmonic field is represented by its values. -/
theorem harm_rep {A : Set ℂ} (hA : IsOpen A) (hAB : A ⊆ points B) {M : Fld B} (hM : HarmonicDist M A) :
    Harmonic A (hvalue M) ∧ Represents M A (hvalue M) := by
  obtain ⟨g, h1, h2⟩ := hM
  have e : ∀ w ∈ A, hvalue M w = g w := fun w hw => N26_2.hvalue_eq (U := B) hA hAB h1 h2 hw
  refine ⟨fun w hw => ?_, fun φ hφ => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h1 w hw)
    filter_upwards [hA.mem_nhds hw] with v hv using e v hv
  · rw [h2 φ hφ]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show g w * φ w = hvalue M w * φ w
    by_cases hw : w ∈ A
    · rw [e w hw]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ h), mul_zero, mul_zero]

/-- **A harmonic mean in the coordinates of the view.** -/
theorem field_rep (hv : v.valid B) (hL : v.lifts L α) {M : Fld B} (hM : HarmonicDist M (points v.W)) :
    Harmonic H (hvalue (viewField v p φ L α M)) ∧ (∀ ψ : HTest, viewField v p φ L α M ψ = ∫ z, hvalue (viewField v p φ L α M) z * ψ z) ∧
      ∀ z ∈ H, hvalue (viewField v p φ L α M) z = hvalue M (localCoord v.f z) + viewShift p φ L α z := by
  have hF := view_conf hv
  obtain ⟨h1, h2⟩ := harm_rep v.W.isOpen hv.1 hM
  set u : ℂ → ℝ := fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z with hu
  have h3 : Harmonic H fun z => hvalue M (localCoord v.f z) := fun w hw =>
    N4_1.harmonicAt_comp (h1 _ (hF.2.mapsTo hw)) (hF.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw))
  have h4 : Harmonic H (viewShift p φ L α) := shift_harm hv hL
  have h5 : Harmonic H u := h3.add h4
  have hct : ∀ {g : ℂ → ℝ}, Harmonic H g → ContinuousOn g (points hWin) := fun hg z hz => (hg z hz).1.continuousAt.continuousWithinAt
  have h6 : ∀ ψ : HTest, viewField v p φ L α M ψ = ∫ z, u z * ψ z := fun ψ => by
    rw [view_formula le_rfl hv hL, restrict_self, h2 _ (viewTest_supp hv ψ), viewTest_integral,
      ← integral_add (N25_2.integrable_mul_test (hct h3) ψ) (N25_2.integrable_mul_test (hct h4) ψ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show hvalue M (localCoord v.f z) * ψ z + viewShift p φ L α z * ψ z = u z * ψ z
    rw [hu]; ring
  have h7 : HarmonicDist (viewField v p φ L α M) (points hWin) := ⟨u, h5, fun ψ _ => h6 ψ⟩
  have h8 : ∀ z ∈ H, hvalue (viewField v p φ L α M) z = u z := fun z hz =>
    N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl h5 (fun ψ _ => h6 ψ) hz
  obtain ⟨h9, h10⟩ := harm_rep (B := hWin) QuantumZipper.isOpen_H subset_rfl h7
  exact ⟨h9, fun ψ => h10 ψ ψ.tsupport_subset, h8⟩

/-- **A law with the Green form of the view is a free field in its coordinates.** -/
theorem field_law (hv : v.valid B) (hL : v.lifts L α) {M : Fld B} (hM : HarmonicDist M (points v.W))
    {κ : Measure (Fld B)} [IsProbabilityMeasure κ]
    (hc : ∀ ψ : Test B, ∫ k, cis (k ψ) ∂κ = charGaussian (M ψ) (greenCov (points v.W) ψ ψ)) :
    κ.map (viewField v p φ L α) = gffLaw hWin (hvalue (viewField v p φ L α M)) := by
  obtain ⟨h1, h2, -⟩ := field_rep (p := p) (φ := φ) hv hL hM
  have hm := measurable_viewField (p := p) (φ := φ) hv hL
  have hloc : LocallyIntegrableOn (hvalue (viewField v p φ L α M)) (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (h1 z hz).1.continuousAt.continuousWithinAt) hWin.isOpen.measurableSet
  refine N37_3.map_eq_gffLaw hloc (N26_1Fin.gff_of_char N37_3.hWin_adm hloc hm fun ψ => ?_)
  have e : ∀ k : Fld B, cis (viewField v p φ L α k ψ) = cis (∫ z, viewShift p φ L α z * ψ z) * cis (k (viewTest hv ψ)) := fun k => by
    rw [view_formula le_rfl hv hL, restrict_self, add_comm, N42_1Fin.cis_add]
  simp only [e]
  rw [integral_const_mul, hc, viewTest_green, ← h2 ψ, view_formula le_rfl hv hL, restrict_self]
  unfold charGaussian
  rw [N26_1Fin.cis_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

end View

end IGBlueprint.Lib.N37_4Fin
