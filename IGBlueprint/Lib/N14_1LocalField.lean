import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N37_3G1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The frozen distributional pullback is determined by the chart and
additive correction on its actual open observation window. -/
theorem pullAdd_congrOn {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) (h : Fld U) :
    pullAdd V f a h = pullAdd V g b h := by
  have him : f '' points V = g '' points V := image_congr hfg
  have hd : EqOn (deriv f) (deriv g) (points V) := fun z hz =>
    (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hz) hfg).deriv_eq
  have hint (φ : Test V) : (∫ z, a z*φ z) = ∫ z, b z*φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change a z*φ z = b z*φ z
    by_cases hz : z ∈ points V
    · rw [hab hz]
    · rw [φ.zero_on_compl hz]
      simp
  have he : PullAdd f a h = (PullAdd g b h : Fld V → Prop) := by
    funext k
    apply propext
    constructor
    · intro hk φ
      obtain ⟨ψ,hψs,hψd,hψ⟩ := hk φ
      refine ⟨ψ,him ▸ hψs,fun z hz => ?_,?_⟩
      · rw [← hfg hz,← hd hz]; exact hψd z hz
      · rw [← hint φ]; exact hψ
    · intro hk φ
      obtain ⟨ψ,hψs,hψd,hψ⟩ := hk φ
      refine ⟨ψ,him.symm ▸ hψs,fun z hz => ?_,?_⟩
      · rw [hfg hz,hd hz]; exact hψd z hz
      · rw [hint φ]; exact hψ
  unfold pullAdd
  rw [he]

/-- Reading a conformal cap field only uses the restriction of the physical
field to any ambient window containing the entire image of the cap. -/
theorem coordField_restrict_ambient {V M : Window} (hM : M ≤ hWin)
    {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ) (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points M))
    (ha : ContinuousOn a (points V)) (h : HField) :
    coordField V f a σ (restrictField M h) = coordField V f a σ h := by
  have hzero : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points M) := continuousOn_const
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (points M) := differentiableOn_id
  have him : MapsTo (fun z : ℂ => z) (points M) (points hWin) := hM
  have hb : ContinuousOn (fun z => -σ*a z) (points V) := continuousOn_const.mul ha
  have he := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := M) (W := V)
    hid (fun _ _ _ _ he => he) him hzero hd hi hm hb h
  rw [N37_3.pullAdd_id hM _ (fun _ => rfl)] at he
  simpa only [Function.comp_def,zero_add,coordField] using he

/-- Two full fields agreeing on a physical neighborhood give exactly the
same coordinate field in a conformal cap contained in that neighborhood. -/
theorem coordField_eq_of_local_agreement {V M : Window} (hM : M ≤ hWin)
    {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ) (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points M))
    (ha : ContinuousOn a (points V)) {h h' : HField}
    (he : restrictField M h = restrictField M h') : coordField V f a σ h = coordField V f a σ h' := by
  rw [← coordField_restrict_ambient hM σ hd hi hm ha h,
    ← coordField_restrict_ambient hM σ hd hi hm ha h',he]

/-- Exact addition of the calibrated chart lifts gives exact functoriality
of the frozen coordinate field on a smaller observation window. -/
theorem coordField_comp_on {U V W : Window} {f g j : ℂ → ℂ} {a b c : ℂ → ℝ}
    (σ : ℝ) (hf : DifferentiableOn ℂ f (points V)) (hfi : InjOn f (points V))
    (hfm : MapsTo f (points V) (points U)) (ha : ContinuousOn a (points V))
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points V)) (hb : ContinuousOn b (points W))
    (hj : EqOn (f ∘ g) j (points W)) (hc : EqOn (fun z => a (g z)+b z) c (points W))
    (h : Fld U) : coordField W g b σ (coordField V f a σ h) = coordField W j c σ h := by
  have ha' : ContinuousOn (fun z => -σ*a z) (points V) := continuousOn_const.mul ha
  have hb' : ContinuousOn (fun z => -σ*b z) (points W) := continuousOn_const.mul hb
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hf hfi hfm ha' hg hgi hgm hb']
  exact pullAdd_congrOn hj (fun z hz => by rw [← hc hz]; ring) h

end IGBlueprint.Lib.N14_1
