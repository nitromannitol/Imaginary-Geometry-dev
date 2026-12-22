import IGBlueprint.Lib.N17_2Root
import IGBlueprint.Lib.N27_3_FullSection

/-! 27.3/25: completion of a jointly conditioned sample by a sample of a reference field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem joint_completion {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → X} {D : Ω → Z}
    (hR : AEMeasurable R P) (hD : AEMeasurable D P)
    {Y H : Type} [MeasurableSpace Y] [MeasurableEq Y]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    {ν : Measure H} [IsProbabilityMeasure ν] {L : H → Y} (hL : Measurable L)
    {J : X × Z → Y} (hJ : Measurable J)
    {T : Set H} (ht : ∀ᵐ h ∂ν, h ∈ T)
    {E : Set (X × H)} (he : MeasurableSet E) :
    ∀ᵐ ω ∂P, (condDistrib D R P (R ω)).map (fun d => J (R ω,d)) ≪ ν.map L →
      (∀ᵐ h ∂ν, (R ω,h) ∈ E) →
      ∃ h ∈ T, L h = J (R ω,D ω) ∧ (R ω,h) ∈ E := by
  set T₀ : Set H := (toMeasurable ν Tᶜ)ᶜ with hT₀
  have hT₀m : MeasurableSet T₀ := (measurableSet_toMeasurable _ _).compl
  have hT₀T : T₀ ⊆ T := fun h hh => by
    by_contra hn
    exact hh (subset_toMeasurable _ _ hn)
  have hT₀0 : ν T₀ᶜ = 0 := by
    rw [hT₀, compl_compl, measure_toMeasurable]
    exact ae_iff.1 ht
  have : IsProbabilityMeasure (ν.map fun h => (L h,h)) :=
    (Measure.isProbabilityMeasure_map_iff (hL.prodMk measurable_id).aemeasurable).2 inferInstance
  set κ := (ν.map fun h => (L h,h)).condKernel with hκ
  set U : Set ((X × Y) × H) := {p | L p.2 = p.1.2 ∧ p.2 ∈ T₀ ∧ (p.1.1,p.2) ∈ E} with hUdef
  have hU : MeasurableSet U :=
    (measurableSet_eq_fun (hL.comp measurable_snd) (measurable_snd.comp measurable_fst)).inter
      ((measurable_snd hT₀m).inter
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd) he))
  set B : Set (X × Y) := {q | κ q.2 (Prod.mk q ⁻¹' Uᶜ) = 0} with hBdef
  have hB : MeasurableSet B :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd) hU.compl)
      (measurableSet_singleton 0)
  have hA : MeasurableSet ((fun p : X × Z => (p.1, J p)) ⁻¹' B) :=
    (measurable_fst.prodMk hJ) hB
  filter_upwards [full_section hR hD hA] with ω hω hac hE
  have h1 : ∀ᵐ y ∂ν.map L, (R ω,y) ∈ B := by
    have hG : MeasurableSet (T₀ ∩ Prod.mk (R ω) ⁻¹' E) :=
      hT₀m.inter (measurable_prodMk_left he)
    have h0 : ν (T₀ ∩ Prod.mk (R ω) ⁻¹' E)ᶜ = 0 := by
      rw [compl_inter]
      exact measure_union_null hT₀0 (ae_iff.1 hE)
    filter_upwards [N17_2Root.ae_condKernel ν L hL hG h0] with y hy
    show κ y (Prod.mk (R ω,y) ⁻¹' Uᶜ) = 0
    refine measure_mono_null ?_ (ae_iff.1 hy)
    intro c hc hc'
    exact hc ⟨hc'.1, hc'.2.1, hc'.2.2⟩
  have h2 : ∀ᵐ d ∂condDistrib D R P (R ω), (R ω,d) ∈ (fun p : X × Z => (p.1, J p)) ⁻¹' B :=
    ae_of_ae_map (hJ.comp measurable_prodMk_left).aemeasurable (hac.ae_le h1)
  have h3 := hω h2
  obtain ⟨h, hh⟩ := (show ∀ᵐ h ∂κ (J (R ω, D ω)), ((R ω, J (R ω,D ω)), h) ∈ U from
    ae_iff.2 h3).exists
  exact ⟨h, hT₀T hh.2.1, hh.1, hh.2.2⟩

end IGBlueprint.Lib.N27_3
