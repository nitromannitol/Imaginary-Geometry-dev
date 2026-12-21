import IGBlueprint.Lib.N3_2ZhanTerminalCurve

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

/-- The common terminal coupling transfers actual path reversal to
equality of the two complete curve laws. The paired maps are the
physical post-Möbius curve reads, with no chosen speed required. -/
theorem terminal_coupling_reversal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω→Curve} (hA : Measurable A) (hB : Measurable B)
    (he : ∀ᵐ ω∂P,(A ω).rev=B ω) :
    (P.map A).map Curve.rev=P.map B := by
  rw [Measure.map_map N17_2Rev.continuous_rev.measurable hA]
  exact Measure.map_congr he

/-- After normalizing the reversed endpoint chart by the physical
antiholomorphic exchange, the original one-force law has the star
invariance used in the adjacent rectangle cancellation. -/
theorem terminal_coupling_star {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω→Curve} (hA : Measurable A) (hB : Measurable B)
    {Q : Measure Curve} (hLawA : P.map A=Q)
    (hLawB : inChart antiExchange (P.map B)=Q)
    (he : ∀ᵐ ω∂P,(A ω).rev=B ω) :
    Q.map starPath=Q := by
  rw [star_map,←hLawA,terminal_coupling_reversal hA hB he]
  exact hLawB

end IGBlueprint.Lib.N3_2
