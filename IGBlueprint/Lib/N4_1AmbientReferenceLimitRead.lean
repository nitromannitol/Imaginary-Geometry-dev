import IGBlueprint.Lib.N4_1AmbientReferenceSumRead
import IGBlueprint.Lib.N21_2MeasureLimit

/-! Equivalent reference record laws identify the same tested reference
mean limit; the reader can be chosen once on the common record space. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N4_1

variable {Ω Ω' Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Z : Ω → Y} {Z' : Ω' → Y}

theorem ambient_reference_limit_read (hZ : Measurable Z) (hZ' : Measurable Z')
    (hAC : Q.map Z' ≪ P.map Z)
    {f : ℕ → Y → ℝ} (hf : ∀ n, Measurable (f n))
    {J : Ω → ℝ} {J' : Ω' → ℝ}
    (hJ : TendstoInMeasure P (fun n => f n ∘ Z) atTop J)
    (hJ' : TendstoInMeasure Q (fun n => f n ∘ Z') atTop J') :
    ∃ r : Y → ℝ, Measurable r ∧ J=ᵐ[P] r ∘ Z ∧ J'=ᵐ[Q] r ∘ Z' := by
  obtain ⟨s,hs,hlim⟩ := hJ.exists_seq_tendsto_ae
  let r (y : Y) := limUnder atTop (fun n => f (s n) y)
  have hr : Measurable r := (StronglyMeasurable.limUnder fun n => (hf (s n)).stronglyMeasurable).measurable
  have he : J=ᵐ[P] r ∘ Z := by
    filter_upwards [hlim] with ω hω
    exact hω.limUnder_eq.symm
  have hP : TendstoInMeasure (P.map Z) f atTop r :=
    (N21_2.tendstoInMeasure_map_iff_ae hZ
      (fun n => (hf n).aemeasurable) hr.aemeasurable).2 (hJ.congr_right he)
  have hQ := ambient_tendstoInMeasure_of_ac hAC (fun n => (hf n).aestronglyMeasurable) hP
  have hQ' : TendstoInMeasure Q (fun n => f n ∘ Z') atTop (r ∘ Z') :=
    (N21_2.tendstoInMeasure_map_iff_ae hZ'
      (fun n => (hf n).aemeasurable) hr.aemeasurable).1 hQ
  exact ⟨r,hr,he,tendstoInMeasure_ae_unique hJ' hQ'⟩

end IGBlueprint.Lib.N4_1
