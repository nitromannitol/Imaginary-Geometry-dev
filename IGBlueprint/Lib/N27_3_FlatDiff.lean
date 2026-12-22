import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N4_7

/-!
# The difference of the own field and the pulled residual (node 27.3)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- A pullback only sees the restriction of the field to a window containing the image. -/
theorem pullAdd_restrict_any {U V W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hm : MapsTo f (points W) (points V)) (hv : V ≤ U)
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (ha : ContinuousOn a (points W)) (h : Fld U) :
    pullAdd W f a (restrictField V h) = pullAdd W f a h := by
  have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
  have hcomp := N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := W) (f := id) (g := f)
    (a := fun _ => (0 : ℝ)) (b := a) differentiableOn_id (injOn_id (points V))
    (show MapsTo id (points V) (points U) from hv) h0 hd hi hm ha h
  rw [← N21_2.pullAdd_id_restrict hv h, hcomp]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) (fun z _ => zero_add _)

theorem restrictField_represented {U A : Window} (hAU : A ≤ U) {m : ℂ → ℝ}
    (hm : ContinuousOn m (points A)) {M : Fld U} (hrep : Represents M (points A) m) :
    restrictField A M = regular A m := by
  have hml : LocallyIntegrableOn m (points A) := hm.locallyIntegrableOn A.isOpen.measurableSet
  ext φ
  rw [N4_7.restrictField_apply hAU, N25_2.regular_apply (W := A) hml]
  have hsub : tsupport (asTest U φ) ⊆ points A := by
    have he : ((asTest U φ : Test U) : ℂ → ℝ) = (φ : ℂ → ℝ) :=
      funext fun z => N4_7.asTest_apply hAU φ z
    rw [he]
    exact φ.tsupport_subset
  rw [hrep _ hsub]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [N4_7.asTest_apply hAU φ z]

/-- **The difference identity.** The own field minus a mean, against the residual pulled back
without correction, is the integral of the pulled harmonic mean plus the correction minus the
mean. -/
theorem own_difference {U A V : Window} (hAU : A ≤ U) {f : ℂ → ℂ} {b m μ : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hfA : MapsTo f (points V) (points A)) (hb : ContinuousOn b (points V))
    (hm : ContinuousOn m (points A)) (hμ : ContinuousOn μ (points V))
    {M : Fld U} (hrep : Represents M (points A) m) (h : Fld U) (ψ : Test V) :
    (pullAdd V f b h - regular V μ - pullAdd V f (fun _ => 0) (h - M)) ψ
      = ∫ z, (b z + m (f z) - μ z) * ψ z := by
  have hVm := V.isOpen.measurableSet
  have hmf : ContinuousOn (fun z => m (f z)) (points V) := hm.comp hd.continuousOn hfA
  have h0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
  have hml : LocallyIntegrableOn m (points A) := hm.locallyIntegrableOn A.isOpen.measurableSet
  have hμl : LocallyIntegrableOn μ (points V) := hμ.locallyIntegrableOn hVm
  set h' : Fld A := restrictField A (h - M) with hh'
  have hsplit : restrictField A h = h' + regular A m := by
    rw [hh', ← restrictField_represented hAU hm hrep]
    ext φ
    show restrictField A h φ = restrictField A (h - M) φ + restrictField A M φ
    simp only [N4_7.restrictField_apply hAU]
    show h (asTest U φ) = (h (asTest U φ) - M (asTest U φ)) + M (asTest U φ)
    ring
  have e1 : pullAdd V f b h = pullAdd V f (fun z => b z + m (f z)) h' := by
    rw [← pullAdd_restrict_any hfA hAU hd hi hb h, hsplit]
    exact N27_1.TotalField.pullAdd_add_regular hd hi hfA hb hmf hml h'
  have e2 : pullAdd V f (fun _ => 0) (h - M) = pullAdd V f (fun _ => 0) h' :=
    (pullAdd_restrict_any hfA hAU hd hi h0 (h - M)).symm
  obtain ⟨P, -, hP⟩ := PlaneTurn.pullAdd_formula (U := A) (V := V) (f := f) hd hi hfA
  have hsum : ContinuousOn (fun z => b z + m (f z)) (points V) := hb.add hmf
  have f1 := hP _ hsum h' ψ
  have f2 := hP _ h0 h' ψ
  have hreg : regular V μ ψ = ∫ z, μ z * ψ z := N25_2.regular_apply (W := V) hμl ψ
  have hint : ∀ g : ℂ → ℝ, ContinuousOn g (points V) → Integrable (fun z => g z * ψ z) := by
    intro g hg
    exact N25_2.integrable_mul_test hg ψ
  show pullAdd V f b h ψ - regular V μ ψ - pullAdd V f (fun _ => 0) (h - M) ψ = _
  rw [e1, e2, f1, f2, hreg]
  simp only [zero_mul, integral_zero, add_zero]
  rw [show (fun z => (b z + m (f z) - μ z) * ψ z)
      = fun z => (b z + m (f z)) * ψ z - μ z * ψ z from funext fun z => by ring,
    integral_sub (hint _ hsum) (hint μ hμ)]
  ring

end IGBlueprint.Lib.N27_3
