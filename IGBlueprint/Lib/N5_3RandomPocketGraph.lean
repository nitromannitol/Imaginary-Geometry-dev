import IGBlueprint.Lib.N5_3RandomPocketWord
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N5_3ActualPocketGraph
import IGBlueprint.Lib.N4_6RandomMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A jointly Borel physical component graph at each designated wall mark,
with exact actual conditional field law whenever that incident pocket exists. -/
theorem exists_random_pocket_graph (k d b : ℝ) (w : Word) (side : Side) :
    ∃ A : ℝ → Curve × HField → Curve, (∀ x, Measurable (A x)) ∧
      ∀ {v : Word} {c : Curve} {x : ℝ} {p : Pocket} {P : Measure HField} [IsProbabilityMeasure P],
        ordinary k → w.legal → v.legal → DiffBy k d w v →
        x ∈ side.ray → N9_8.ispec c x p → -2 < b →
        side.sign*lam k-d = -side.sign*lam k*(1+b) → PocketFields k w c P →
        ∀ᵐ H ∂P, A x (c,H) = (secondPocketPath k d b w p H).map p.chart := by
  obtain ⟨E,hEm,hEe⟩ := exists_pocket_field_code k side
  let W := w.more (d/lam k) (-(d/lam k))
  let C (x : ℝ) (c : Curve) := wallChartAt side x c
  let G (x : ℝ) (z : Curve × HField) :=
    uniformGraph ((k,bankWord side W b (C x z.1)),E (C x z.1,shift z.2 (-d)))
  let A (x : ℝ) (z : Curve × HField) := Curve.ofRaw (N4_6RandomMap.rawImage (C x z.1) (G x z))
  have hGm (x : ℝ) : Measurable (G x) := by
    have hCm := (measurable_wallChartAt side x).comp (measurable_fst : Measurable fun z : Curve × HField => z.1)
    have hS : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
    exact measurable_uniformGraph.comp ((measurable_const.prodMk ((measurable_bankWord side W b).comp hCm)).prodMk
      (hEm.comp (hCm.prodMk (hS.comp measurable_snd))))
  have hAm (x : ℝ) : Measurable (A x) :=
    CurveBorel.continuous_ofRaw.measurable.comp ((N4_6RandomMap.measurable_rawImage isClosed_closure.isCompact
      ⟨pole,N17_2Chart.pole_mem⟩).comp (((measurable_wallChartAt side x).comp measurable_fst).prodMk (hGm x)))
  refine ⟨A,hAm,?_⟩
  intro v c x p P _ hk hw hv h hx hp hb hsep hP
  have hs : p.side = side := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
  have hchart := wallChartAt_spec hx hp
  have hu : W.legal := (shifted_word_cum hk.1 hw.1 hv h).1
  have hW : bankWord side W b (C x c) = secondPocketWord k d b w p :=
    bankWord_eq hp.1 hs hchart hu.1 b
  let u := secondPocketWord k d b w p
  obtain ⟨hu',hread,hfield⟩ := shifted_pocket_fieldLaw_fixed hk.1 hw hv h hp.1 hb (by rw [hs]; exact hsep) hP
  have hfield' : HasLawOn P (fun H => p.inPocket k (shift H (-d))) (u.field k) := hfield
  have hGraph : ∀ᵐ H ∂u.field k, uniformGraph ((k,u),H) = graphPath k u H := uniformGraph_ae_eq hk.1 hu'.1
  rw [←hfield'.2] at hGraph
  have hGraph' := ae_of_ae_map hfield'.1 hGraph
  have hpPath : PathOf k u P (fun H => p.inPocket k (shift H (-d))) (secondPocketPath k d b w p) :=
    pathOf_graphPath hk.1 hu'.1 hfield'
  have hpLaw : P.map (secondPocketPath k d b w p) = chordal k u := by
    rw [←N4_5ZT.paired_fst hk.1 (show u.ordered from hu'.1),←hpPath.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpPath.1]
    rfl
  have htr : ∀ᵐ y ∂chordal k u, y.trace ⊆ closure half := ae_trace hk.1 hu'.1
  rw [←hpLaw] at htr
  filter_upwards [hGraph',ae_of_ae_map (measurable_fst.comp_aemeasurable hpPath.1) htr] with H hG hT
  have hEq : G x (c,H) = secondPocketPath k d b w p H := by
    change uniformGraph ((k,bankWord side W b (C x c)),E (C x c,shift H (-d))) = _
    rw [hW,hEe p c (C x c) hp.1 hs hchart (shift H (-d))]
    exact hG
  unfold A
  rw [hEq]
  exact N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hp.1.2.2.2.2.1.1.1.2
    (fun z => (fill_at _ z.2).symm.trans (hchart z.2)) hT

end IGBlueprint.Lib.N5_3
