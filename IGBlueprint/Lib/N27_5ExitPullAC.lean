import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N27_1Fields

/-! # Node 27.5, exit light: a field read through an interior conformal map

A Dirichlet field on `N`, pulled back by an injective holomorphic `g : E' → N` with a harmonic
correction and observed in a smaller window `E`, has a law absolutely continuous with respect to
the Dirichlet field of `E'` seen in `E`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem exit_pull_ac {N E E'' E' : Window} {m β : ℂ → ℝ} {g : ℂ → ℂ}
    (hN : ZBAdmissible N) (hm : Harmonic (points N) m)
    (hE''ne : (points E'').Nonempty) (hE : insideCompactly E E'')
    (hE'' : insideCompactly E'' E') (hZ : ZBAdmissible E')
    (hd : DifferentiableOn ℂ g (points E')) (hi : InjOn g (points E'))
    (hmaps : MapsTo g (points E') (points N)) (hβ : Harmonic (points E') β) :
    (gffLaw N m).map (pullAdd (U := N) E g β) ≪
      (gffLaw E' fun _ => 0).map (restrictField (U := E') E) := by
  have hEE'' : E ≤ E'' := fun z hz => hE.2 (subset_closure hz)
  have hE''E' : E'' ≤ E' := fun z hz => hE''.2 (subset_closure hz)
  have hEE' : E ≤ E' := hEE''.trans hE''E'
  have hd'' : DifferentiableOn ℂ g (points E'') := hd.mono hE''E'
  have hi'' : InjOn g (points E'') := hi.mono hE''E'
  have hd0 : ∀ z ∈ points E', deriv g z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn E'.isOpen hd hi hz
  set V : Window := N4_1.imgWin E'' g hd'' hi'' with hVdef
  set W0 : Window := N4_1.imgWin E' g hd hi with hW0def
  have hVW0 : V ≤ W0 := image_mono (f := g) hE''E'
  have hW0N : W0 ≤ N := hmaps.image_subset
  have hVN : V ≤ N := hVW0.trans hW0N
  have hgc : ContinuousOn g (closure (points E'')) := hd.continuousOn.mono hE''.2
  have hcl : closure (points V) ⊆ g '' closure (points E'') :=
    closure_minimal (image_mono (f := g) subset_closure)
      (hE''.1.image_of_continuousOn hgc).isClosed
  have hVc : IsCompact (closure (points V)) :=
    (hE''.1.image_of_continuousOn hgc).of_isClosed_subset isClosed_closure hcl
  have hVclW0 : closure (points V) ⊆ points W0 :=
    hcl.trans (image_mono (f := g) hE''.2)
  have hβE : ContinuousOn β (points E) :=
    (N25_2.continuousOn_of_harmonic hβ).mono hEE'
  have hβli : LocallyIntegrableOn β (points E) :=
    hβE.locallyIntegrableOn E.isOpen.measurableSet
  have hW0ne : (points W0).Nonempty := (hE''ne.image g).mono (image_mono (f := g) hE''E')
  have hW0adm : ZBAdmissible W0 := zbAdmissible_mono hW0N hN
  have hself : ∀ T : Fld W0, restrictDist W0 T = T := fun T =>
    ContinuousLinearMap.ext fun φ => congrArg T (by
      ext z; exact congrFun (coe_testIncl le_rfl φ) z)
  -- the observation through `V`
  set Φ : Fld V → Fld E := fun v =>
    restrictField E (distPullback (N4_1.bij_imgWin hd'' hi'') v) + regular E β with hΦ
  have hfac : ∀ (U : Window) (hVU : V ≤ U),
      pullAdd (U := U) E g β = Φ ∘ restrictField (U := U) V := by
    intro U hVU
    funext T
    rw [N4_1.pullAdd_eq_pull hd'' hi'' hVU hEE'' (fun z hz => hd0 z (hE''E' hz)) hβli T]
    simp only [Function.comp_apply, hΦ, N25_2.restrictField_eq hVU]
    rfl
  have hrE : (restrictField (U := E'') E) = restrictDist E :=
    funext (N25_2.restrictField_eq hEE'')
  have hΦm : Measurable Φ := by
    have hA : Measurable (restrictField (U := E'') E) := by
      rw [hrE]; exact measurable_restrictDist E
    exact (measurable_add_fld (regular E β)).comp
      (hA.comp (measurable_distPullback (N4_1.bij_imgWin hd'' hi'')))
  have hrV : ∀ (U : Window), V ≤ U → Measurable (restrictField (U := U) V) := by
    intro U hVU
    rw [funext (N25_2.restrictField_eq hVU)]
    exact measurable_restrictDist V
  have h1 : (gffLaw N m).map (pullAdd (U := N) E g β) ≪
      (gffLaw W0 fun _ => 0).map (pullAdd (U := W0) E g β) := by
    rw [hfac N hVN, hfac W0 hVW0, ← Measure.map_map hΦm (hrV N hVN),
      ← Measure.map_map hΦm (hrV W0 hVW0)]
    exact (N25_2.proper_equiv_ref hN hm hW0N hVc hVclW0 hW0ne).1.map hΦm
  -- pulling the Dirichlet field of the image window back to `E'`
  set ψ : Fld W0 → Fld E' := distPullback (N4_1.bij_imgWin hd hi) with hψ
  have hψm : Measurable ψ := measurable_distPullback (N4_1.bij_imgWin hd hi)
  have hψlaw : (gffLaw W0 fun _ => 0).map ψ = gffLaw E' fun _ => 0 :=
    N25_2.map_eq_gffLaw_zero hZ (isZeroBoundaryGFF_distPullback (N4_1.bij_imgWin hd hi)
      (N25_2.isZeroBoundaryGFF_gffLaw_zero hW0adm))
  have hrE' : (restrictField (U := E') E) = restrictDist E :=
    funext (N25_2.restrictField_eq hEE')
  set χ : Fld E' → Fld E := fun w => restrictField E w + regular E β with hχ
  have hχm : Measurable χ := by
    refine (measurable_add_fld (regular E β)).comp ?_
    rw [hrE']
    exact measurable_restrictDist E
  have h2 : (gffLaw W0 fun _ => 0).map (pullAdd (U := W0) E g β) =
      (gffLaw E' fun _ => 0).map χ := by
    rw [← hψlaw, Measure.map_map hχm hψm]
    congr 1
    funext T
    rw [N4_1.pullAdd_eq_pull hd hi le_rfl hEE' hd0 hβli T]
    simp only [Function.comp_apply, hχ, hψ]
    rw [hself T]
  -- the harmonic correction is a change of mean
  have hβ' : LocallyIntegrableOn β (points E') :=
    (N25_2.continuousOn_of_harmonic hβ).locallyIntegrableOn E'.isOpen.measurableSet
  haveI : IsProbabilityMeasure (gffLaw E' fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw hZ locallyIntegrableOn_zero
  have hadd : Measurable fun w : Fld E' => w + regular E' β := measurable_add_fld _
  have hshift : (gffLaw E' fun _ => 0).map (fun w => w + regular E' β) = gffLaw E' β := by
    refine N27_1.map_eq_gffLaw_of hZ hβ' ((N25_2.gff_iff hβ').2 ⟨inferInstance, hadd, ?_⟩)
    simp only [add_sub_cancel_right]
    exact N25_2.isZeroBoundaryGFF_gffLaw_zero hZ
  have hEreg : regular E β = restrictField E (regular E' β) := by
    rw [N25_2.restrictField_eq hEE']
    refine ContinuousLinearMap.ext fun φ => ?_
    change (regular E β) φ = (regular E' β) (testIncl E E' φ)
    rw [N25_2.regular_apply hβli, N25_2.regular_apply hβ', coe_testIncl hEE']
  have h3 : (gffLaw E' fun _ => 0).map χ = (gffLaw E' β).map (restrictField (U := E') E) := by
    have hm' : Measurable (restrictField (U := E') E) := by
      rw [hrE']; exact measurable_restrictDist E
    rw [← hshift, Measure.map_map hm' hadd]
    congr 1
    funext w
    simp only [Function.comp_apply, hχ, hEreg, N25_2.restrictField_eq hEE']
    exact ContinuousLinearMap.ext fun φ => rfl
  have hEc : IsCompact (closure (points E)) := hE.1
  have h4 := (N25_2.proper_equiv_ref hZ hβ (le_refl E') hEc
    (hE.2.trans hE''E') (hE''ne.mono hE''E')).1
  exact h1.trans (h2 ▸ h3 ▸ h4)

end IGBlueprint.Lib.N27_5
