import IGBlueprint.Lib.N29_4CanonicalTrace
import IGBlueprint.Lib.N29_4LocalWindowFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The ordinary driver is the generating driver of the requested
stage law. This statement works with either source of the stopped first
sine coefficient and bracket martingales. -/
theorem ordinary_stage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ}
    (hd : ∀ᵐ x ∂P, (X x).driven (V x) ∧ ∀ t, V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    (hfirst : ∀ (R : ℝ), 0 < R → ∀ T : ℝ≥0,
      ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime (usualAugmentation F P) τ ∧
      (∀ x, τ x ≤ T) ∧ (∀ᵐ x ∂P, τ x = min ((exitTime (ball 0 R) (X x).η : ℝ≥0∞) : WithTop ℝ≥0) T) ∧
      ∃ U Z : ℝ≥0 → Ω → ℝ, Martingale U (usualAugmentation F P) P ∧ Martingale Z (usualAugmentation F P) P ∧
        ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt τ t x) (V x (cutAt τ t x)) 0) ∧
          Z t x = U t x^2-4*((X x).cap (cutAt τ t x) : ℝ)) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∀ᵐ x ∂P, (X x).collapse (Y x) ∧ V x = (Y x).W ∘ (X x).cap := by
  obtain ⟨ν,hν,hνc,hνlaw,hWin⟩ := ordinary_local_window_family hX hA hq hw b hd hVa hfirst
  letI : IsProbabilityMeasure ν := hν
  have hinf := infinite_capacity_of_local_window_family hX hA (hd.mono fun x hx => hx.1)
    (hνc.mono fun a ha => ha.2) hWin
  obtain ⟨W,hWm,hW⟩ := full_capacity_driver hX hA (hd.mono fun x hx => hx.1.2.1) hVa hinf
  have hWlaw := full_driver_law hX hA hWm hW hinf hWin
  let Y := fun x => canonicalStage w (W x)
  have hY : HasLawOn P Y (stageLaw q w) := by
    refine ⟨((measurable_canonicalStage w).comp hWm).aemeasurable,?_⟩
    change P.map (canonicalStage w ∘ W) = _
    rw [←Measure.map_map (measurable_canonicalStage w) hWm,hWlaw.2,canonical_stage_law hq hw hνlaw]
  have hgen := ae_canonicalGenerates hq hw hνlaw
  rw [←hWlaw.2] at hgen
  have hgen' := ae_of_ae_map hWm.aemeasurable hgen
  refine ⟨Y,hY,?_⟩
  filter_upwards [hX,hd,hinf,hW,hgen'] with x hx hv hi hwc hg
  have hYW : (Y x).W = W x := StageLaw.reg_eq hwc.1
  have hgenY : IsGeneratingTrace (Y x).W (Y x).life (Y x).η := hg.2
  have hYlife : (Y x).life = ⊤ := rfl
  have hVY : V x = (Y x).W ∘ (X x).cap := by rw [hYW]; exact hwc.2
  obtain ⟨v,hv',hmap⟩ := hv.1.2.2
  have hsurj : Function.Surjective (X x).cap := fun u => by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hi.eventually_ge_atTop u)
    obtain ⟨t,_,ht⟩ := cap_range_Icc hx (hT T le_rfl)
    exact ⟨t,ht⟩
  have he : v = (Y x).W := by
    funext u
    obtain ⟨t,rfl⟩ := hsurj u
    exact (congrFun hv' t).symm.trans (congrFun hVY t)
  have hh (t : ℝ≥0) : (X x).exterior t = H \ (Y x).toDrive.hull ((X x).cap t) := by
    rw [hmap,he]; rfl
  exact ⟨collapse_of_hull_agreement hx hYlife hgenY hi hh,hVY⟩

end IGBlueprint.Lib.N29_4
