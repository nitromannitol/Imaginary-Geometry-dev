import IGBlueprint.Lib.N25_1Positive

/-! 25.3: a local mean on the original space represents the window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem Represent {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} {h : Ω → Fld b.U} (hh : AEMeasurable h P)
    {A D : Ω → Window} (hd : Measurable D) (he : A =ᵐ[P] D)
    {M : Ω → Fld b.U} (hm : LocalMean b P h D M) :
    LocalExperiment b P h A :=
  ⟨⟨Ω, mΩ, P⟩, h, M, D,
    ⟨hh.prodMk hd.aemeasurable, Measure.map_congr (he.mono fun x hx => by simp only [hx])⟩, hm⟩

end IGBlueprint.Lib.N25_3
