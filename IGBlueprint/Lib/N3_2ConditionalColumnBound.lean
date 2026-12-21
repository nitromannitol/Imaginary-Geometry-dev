import InteractingSLE.Spec.ZhanGT4.A1LawPatch
import InteractingSLE.Spec.ZhanGT4.A1PatchNull

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4.A1Patch InteractingSLE.ZhanGT4.A1Law

/-- Every stopped measurable event under a rectangular coupling is
integrated by the actual conditional column density against the
unchanged second marginal. -/
theorem rectDens_event_column_integral {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {P₁ : Measure X} {P₂ : Measure Y} [SFinite P₁] [SFinite P₂]
    {μ : Measure (X×Y)} {𝓐 : MeasurableSpace X} {𝓑 : MeasurableSpace Y}
    (h𝓐 : 𝓐≤mX) (h𝓑 : 𝓑≤mY) {D : X×Y→ℝ≥0∞} (hD : Measurable D)
    (h : RectDens 𝓐 𝓑 P₁ P₂ μ D)
    {E : Set (X×Y)} (hE : MeasurableSet[@Prod.instMeasurableSpace X Y 𝓐 𝓑] E) :
    μ E=∫⁻ y, (P₁.withDensity (fun x=>D (x,y))) {x | (x,y)∈E} ∂P₂ := by
  have hEm : MeasurableSet E := hE.mono (MeasurableSpace.prod_mono h𝓐 h𝓑)
  have heq := h (E.indicator (fun _=>(1:ℝ≥0∞)))
    (by letI : MeasurableSpace (X×Y) := @Prod.instMeasurableSpace X Y 𝓐 𝓑
        exact measurable_const.indicator hE)
  rw [lintegral_indicator_one hEm] at heq
  rw [heq,lintegral_prod_symm _ ((measurable_const.indicator hEm).mul hD).aemeasurable]
  apply lintegral_congr
  intro y
  have hEy : MeasurableSet {x | (x,y)∈E} := hEm.preimage (measurable_id.prodMk measurable_const)
  rw [withDensity_apply _ hEy,←lintegral_indicator hEy]
  apply lintegral_congr
  intro x
  by_cases hx : (x,y)∈E <;> simp [hx]

/-- Transfer a pointwise bound on the actual tilted conditional
columns to the coupling, without any measurable choice of the
column Brownian extensions. -/
theorem rectDens_event_bound {X Y Z : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [MeasurableSpace Z] {P₁ : Measure X} {P₂ : Measure Y} {Q : Measure Z}
    [SFinite P₁] [SFinite P₂] [SFinite Q]
    {μ : Measure (X×Y)} {𝓐 : MeasurableSpace X} {𝓑 : MeasurableSpace Y}
    (h𝓐 : 𝓐≤mX) (h𝓑 : 𝓑≤mY) {D : X×Y→ℝ≥0∞} (hD : Measurable D)
    (h : RectDens 𝓐 𝓑 P₁ P₂ μ D)
    {E : Set (X×Y)} (hE : MeasurableSet[@Prod.instMeasurableSpace X Y 𝓐 𝓑] E)
    {A : Set (Z×Y)} (hA : MeasurableSet A)
    (hBound : ∀ᵐ y∂P₂,(P₁.withDensity (fun x=>D (x,y))) {x | (x,y)∈E}≤Q {z | (z,y)∈A}) :
    μ E≤(Q.prod P₂) A := by
  rw [rectDens_event_column_integral h𝓐 h𝓑 hD h hE,Measure.prod_apply_symm hA]
  exact lintegral_mono_ae hBound

/-- Countable cofinal prefix tests can be transferred with one
common universal-path probability bound when the selected universal
events are disjoint. There is no sum of duplicate bounds from
overlapping physical rectangle covers. -/
theorem countable_column_cover_bound {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure (X×Y)} {ν : Measure (Z×Y)}
    {E : ℕ→Set (X×Y)} {A : ℕ→Set (Z×Y)}
    (hA : ∀ n,MeasurableSet (A n)) (hAd : Pairwise (Disjoint on A))
    (hBound : ∀ n, μ (E n)≤ν (A n)) :
    μ (⋃ n,E n)≤ν (⋃ n,A n) := by
  calc
    μ (⋃ n,E n)≤∑' n,μ (E n) := measure_iUnion_le E
    _≤∑' n,ν (A n) := ENNReal.tsum_le_tsum hBound
    _=ν (⋃ n,A n) := (measure_iUnion hAd hA).symm

end IGBlueprint.Lib.N3_2
