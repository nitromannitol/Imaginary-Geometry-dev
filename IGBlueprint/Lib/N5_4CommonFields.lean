import IGBlueprint.Lib.N14_1CommonObservation
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N7_1Field
import LQGMetric.Field.StandardBorelRange

/-! Complete the common corridor observation with each actual exterior
law and read both full-field graph paths. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_4

/-- Complete the reference observation by the original conditional exterior
law. The exact reference full field law and AC original field law are retained. -/
theorem common_corridor_fields {k : ℝ} {w v : Word} {O : Window}
    {f : ℂ → ℂ} {a : ℂ → ℝ} (hO : points O ⊆ H)
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H)
    (ha : Lift H f a)
    (he : Equivalent ((w.field k).map (coordField O f a (chi k)))
      ((v.field k).map (restrictField O))) :
    ∃ P : Measure (HField × HField), IsProbabilityMeasure P ∧
      P.map Prod.fst = v.field k ∧ P.map Prod.snd ≪ w.field k ∧
      ∀ᵐ z ∂P, restrictField O z.1 = coordField O f a (chi k) z.2 := by
  haveI := N7_1F.isProb_word k v
  haveI := N7_1F.isProb_word k w
  have hR : Measurable (restrictField (U := hWin) O) := N25_2.measurable_restrictField hO
  have hC : Measurable (coordField O f a (chi k) : HField → Fld O) := by
    exact N4_1.measurable_pullAdd (hf.mono hO) (hi.mono hO) (hm.mono hO subset_rfl)
      (fun z hz => (ha.2 z (hO hz)).1) (continuousOn_const.mul (ha.1.mono hO))
  exact N14_1.exists_common_observation (v.field k) (w.field k)
    (restrictField O) hR (coordField O f a (chi k)) hC he.2

/-- The pair of actual graph paths on a full-field comparison has
the exact reference chordal law and an AC original chordal law. -/
theorem corridor_graph_marginals {k : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.ordered) (hv : v.ordered) {P : Measure (HField × HField)}
    (hP₁ : P.map Prod.fst = v.field k) (hP₂ : P.map Prod.snd ≪ w.field k) :
    let G := fun z : HField × HField => (graphPath k v z.1,graphPath k w z.2)
    (P.map G).map Prod.fst = chordal k v ∧ (P.map G).map Prod.snd ≪ chordal k w := by
  intro G
  have hvG := (N15_6.fieldGraph_graphPath hk hv).1
  have hwG := (N15_6.fieldGraph_graphPath hk hw).1
  have hG : Measurable G := (hvG.comp measurable_fst).prodMk (hwG.comp measurable_snd)
  constructor
  · rw [Measure.map_map measurable_fst hG]
    change P.map (graphPath k v ∘ Prod.fst) = _
    rw [← Measure.map_map hvG measurable_fst,hP₁]
    exact (N15_6.hasLawOn_graphPath hk hv).2
  · rw [Measure.map_map measurable_snd hG]
    change P.map (graphPath k w ∘ Prod.snd) ≪ _
    rw [← Measure.map_map hwG measurable_snd,← (N15_6.hasLawOn_graphPath hk hw).2]
    exact hP₂.map hwG

end IGBlueprint.Lib.N5_4
