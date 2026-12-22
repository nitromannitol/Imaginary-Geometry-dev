import IGBlueprint.Lib.N27_1_BankSliceNull
import IGBlueprint.Lib.N27_1_BankGivenNull

/-! 27.1: the recordwise bank null statement for a measurable family of events. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric RefLaw

theorem BankFamilyNull {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {rec₀ : Ω → X} {raw : Ω → Y}
    {K : X → Measure Y} (hK : Given P rec₀ raw K)
    {D : Set X} (hD : MeasurableSet D) {E : Set Ω} {col : Ω → Fld hWin}
    {g : X × Y → Fld hWin} (hg : Measurable g)
    (hloc : ∀ᵐ ω ∂P, ω ∈ E → rec₀ ω ∈ D ∧ col ω = g (rec₀ ω, raw ω))
    {R : X → Set ℂ} {mb : X → ℝ}
    (hs : ∀ᵐ r ∂P.map rec₀, r ∈ D →
      let L := K r
      let G := fun y => g (r,y)
      let R := R r
      let mb := mb r
      ∃ (V : Window) (C : Corridor) (m : ℂ → ℝ) (σ : ℝ) (F : Y → Fld V),
      C.fits V ∧ Harmonic (points V) m ∧
      (∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb)) ∧
      Measurable F ∧ L.map F = gffLaw V m ∧
      ((fun y => restrictField C.obs (G y)) =ᵐ[L]
        (fun y => coordField C.obs C.f C.a σ (F y))) ∧
      ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points C.obs)
    {B : X → Set (Fld hWin)} (hB : MeasurableSet {p : X × Fld hWin | p.2 ∈ B p.1})
    (hb : ∀ᵐ r ∂P.map rec₀, r ∈ D → MeasurableSet[nearFld (R r)] (B r) ∧
      gffLaw hWin (fun _ => mb r) (B r) = 0) :
    P (E ∩ {ω | col ω ∈ B (rec₀ ω)}) = 0 := by
  refine BankGivenNull hK hD hg hloc hB ?_
  filter_upwards [hs, hb] with r hr hn hrD
  have hG : Measurable (fun y => g (r, y)) := hg.comp (measurable_const.prodMk measurable_id)
  exact BankSliceNull (L := K r) (R := R r) (mb := mb r) hG (hr hrD) (B r) (hn hrD).1 (hn hrD).2

end IGBlueprint.Lib.N27_1
