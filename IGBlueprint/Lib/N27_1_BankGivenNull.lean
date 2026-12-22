import IGBlueprint.Fields
import IGBlueprint.Lib.N1_1Cond

/-! 27.1: conditional nullity of the sections gives nullity of the observed event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric

theorem BankGivenNull {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {rec₀ : Ω → X} {raw : Ω → Y}
    {K : X → Measure Y} (hK : Given P rec₀ raw K)
    {D : Set X} (hD : MeasurableSet D) {E : Set Ω} {col : Ω → Fld hWin}
    {g : X × Y → Fld hWin} (hg : Measurable g)
    (hloc : ∀ᵐ ω ∂P, ω ∈ E → rec₀ ω ∈ D ∧ col ω = g (rec₀ ω, raw ω))
    {B : X → Set (Fld hWin)} (hB : MeasurableSet {p : X × Fld hWin | p.2 ∈ B p.1})
    (hn : ∀ᵐ r ∂P.map rec₀, r ∈ D → K r {y | g (r,y) ∈ B r} = 0) :
    P (E ∩ {ω | col ω ∈ B (rec₀ ω)}) = 0 := by
  have hbm : MeasurableSet {p : X × Y | p.1 ∈ D ∧ g p ∈ B p.1} :=
    (measurable_fst hD).inter ((measurable_fst.prodMk hg) hB)
  have hae := N1_1.ae_of_given hK hbm.compl (by
    filter_upwards [hn] with r hr
    by_cases hrD : r ∈ D
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hr hrD)] with y hy h
      exact hy h.2
    · exact ae_of_all _ fun y h => hrD h.1)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae, hloc] with ω h1 h2 hmem
  obtain ⟨hD', hcol⟩ := h2 hmem.1
  refine h1 ⟨hD', ?_⟩
  change g (rec₀ ω, raw ω) ∈ B (rec₀ ω)
  rw [← hcol]
  exact hmem.2

end IGBlueprint.Lib.N27_1
