import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N79_1RulInd
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N27_1CorridorFit

/-!
# Node 79.1, step 1b: the law of the moving line for one held line

`Seen` collects what the parts give for one held line `A` under the conditional law `Q`. Here: the laws of the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N27_5FinLR (mapOn measurable_mapOn)

attribute [local instance] N22_1Fin.fldStd

/-- The derivative of the chart of a disk of the annulus has a continuous argument. -/
theorem exists_arg {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} (hD : D ∈ I.disks A second) :
    ∃ a : ℂ → ℝ, Lift H (localCoord D.chart) a := by
  have hc := (chart_strip hD.2.1).1.1.1
  have hU : ∀ z ∈ H, D.chart (pt z) ∈ D.U := fun z hz => hc.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hs : ∀ x ∈ D.U, ∃ u : ℂ, x = pt u := fun x hx => by
    obtain ⟨y, -, h2⟩ := hD.1
    rw [h2] at hx
    obtain ⟨u, -, h3⟩ := (connectedComponentIn_subset _ _ hx).1
    exact ⟨u, h3.symm⟩
  refine N27_1.exists_lift_H (fun z hz => ?_) fun z hz y hy h => ?_
  · obtain ⟨u, hu⟩ := hs _ (hU z hz)
    exact (hc.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hu]; exact OnePoint.coe_ne_infty u)).differentiableWithinAt
  · obtain ⟨u, hu⟩ := hs _ (hU z hz)
    obtain ⟨v, hv⟩ := hs _ (hU y hy)
    have h1 : value (D.chart (pt z)) = value (D.chart (pt y)) := h
    rw [hu, hv] at h1
    have h2 : u = v := h1
    exact OnePoint.coe_injective (hc.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩ (hu.trans ((congrArg pt h2).trans hv.symm)))

/-- The disks which carry a field: the complete ones and the last one. -/
abbrev Cell (I : AnnularCut) (A : Curve) (second : Bool) (D₀ : Chamber) := {D : Chamber // D ∈ complete I A second ∨ D = D₀}

/-- What the parts give for one held line. -/
structure Seen (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (B : Ω → Curve) (D₀ : Chamber) (X : Chamber → Ω → HField) (w : Chamber → Word) : Prop where
  q : p.q ∈ Ioo 0 4
  marked : I.marked
  prob : IsProbabilityMeasure Q
  meas : AEMeasurable B Q
  count : (complete I A second).Countable
  last : IsLast I A second D₀
  bounded : pole ∉ closure D₀.U
  off : D₀.enter ∉ I.oneEdge
  word : ∀ D ∈ I.disks A second, rightWord p I A second D (w D)
  law : ∀ D ∈ I.disks A second, HasLawOn Q (X D) ((w D).field p.q)
  ind : iIndepFun (fun D : Cell I A second D₀ => X D.1) Q
  prior : ∀ᵐ ω ∂Q, ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C (B ω) ∨ C.prior D (B ω)
  piece : ∀ᵐ ω ∂Q, ∀ D ∈ complete I A second, D.piece (B ω) = (graphPath p.q (w D) (X D ω)).map D.chart
  rest : ∀ᵐ ω ∂Q, (B ω).after ((B ω).through {D₀.enter}) = ((graphPath p.q (w D₀) (X D₀ ω)).map D₀.chart).through I.oneEdge
  past : Recovers Q (fun ω => fun D : complete I A second => X D.1 ω) (fun ω => (B ω).through {D₀.enter})
  order : ∀ᵐ ω ∂Q, I.ordered (pair second A (B ω))

namespace Seen

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {B : Ω → Curve} {D₀ : Chamber} {X : Chamber → Ω → HField} {w : Chamber → Word} (h : Seen p I second A Q B D₀ X w)
include h

theorem cell (D : Cell I A second D₀) : D.1 ∈ I.disks A second := D.2.elim (fun h1 => h1.1) fun h1 => by rw [h1]; exact h.last.1

omit h in
theorem disk_marked {D : Chamber} (hD : D ∈ I.disks A second) : D.marked := hD.2.1

theorem ordered {D : Chamber} (hD : D ∈ I.disks A second) : (w D).ordered := (h.word D hD).1.1

theorem not_complete : D₀ ∉ complete I A second := fun h1 =>
  disjoint_left.1 h1.2 (leave_mem (disk_marked h.last.1)) h.last.2

/-- The graph read in the disk, with measurable maps. -/
theorem read {D : Chamber} (hD : D ∈ I.disks A second) :
    HasLawOn Q (fun ω => graphPath p.q (w D) (X D ω)) (chordal p.q (w D)) ∧
      ∀ᵐ ω ∂Q, (graphPath p.q (w D) (X D ω)).trace ⊆ closure half ∧ (graphPath p.q (w D) (X D ω)).start = pt 0 := by
  have hq := h.q.1
  have hw := h.ordered hD
  have hG := (N15_6.fieldGraph_graphPath hq hw).1
  have h1 : HasLawOn Q (fun ω => graphPath p.q (w D) (X D ω)) (chordal p.q (w D)) := by
    refine ⟨hG.comp_aemeasurable (h.law D hD).1, ?_⟩
    rw [← law_graph hq hw, ← (h.law D hD).2, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (h.law D hD).1]
    rfl
  refine ⟨h1, ?_⟩
  have h2 : ∀ᵐ c ∂chordal p.q (w D), c.trace ⊆ closure half ∧ c.start = pt 0 :=
    (N3_2.ae_trace hq hw).and (N4_3Start.ae_start hq hw (PathMeasurable.aemeasurable_path hq hw))
  rw [← h1.2] at h2
  exact ae_of_ae_map h1.1 h2

/-- The last piece has the law of the rule. -/
theorem rest_law : Q.map (fun ω => (B ω).after ((B ω).through {D₀.enter})) =
    (inChart D₀.chart (chordal p.q (w D₀))).map (fun B => B.through I.oneEdge) := by
  have hm := disk_marked h.last.1
  have hf : Measurable fun c : Curve => (mapK D₀.chart c).through (edge' I) :=
    (measurable_edge I).comp (measurable_mapK (chart_cont hm))
  obtain ⟨h1, h2⟩ := h.read h.last.1
  rw [last_law hm h.bounded h.q.1 (h.ordered h.last.1), ← h1.2,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable h1.1]
  refine Measure.map_congr ?_
  filter_upwards [h.rest, h2] with ω h3 h4
  rw [h3]
  show _ = (mapK D₀.chart _).through _
  rw [mapK_of h4.1, through_edge]
  exact fun h5 => h.bounded (chart_image hm (trace_map hm h4.1 h5))

/-- The variables of the complete disks and the one of the last disk are independent. -/
theorem split : IndepFun (fun ω => fun D : complete I A second => X D.1 ω) (X D₀) Q := by
  have : Countable (complete I A second) := h.count.to_subtype
  have hc : Countable (Cell I A second D₀) := by
    have : (complete I A second ∪ {D₀}).Countable := h.count.union (countable_singleton _)
    exact this.to_subtype
  have h1 := indep_split (fun D : Cell I A second D₀ => (h.law D.1 (h.cell D)).1) h.ind {D | D.1 ∈ complete I A second}
    (j := ⟨D₀, Or.inr rfl⟩) h.not_complete
  exact h1.comp (φ := fun f => fun D : complete I A second => f ⟨⟨D.1, Or.inl D.2⟩, D.2⟩) (ψ := id)
    (Measurable.of_eval fun D => measurable_pi_apply _) measurable_id

/-- The last piece as a function of the field of the last disk. -/
theorem rest_eq : ∃ g : HField → Curve, Measurable g ∧
    (fun ω => (B ω).after ((B ω).through {D₀.enter})) =ᵐ[Q] fun ω => g (X D₀ ω) := by
  have hm := disk_marked h.last.1
  refine ⟨fun f => (mapK D₀.chart (graphPath p.q (w D₀) f)).through (edge' I), ((measurable_edge I).comp
    (measurable_mapK (chart_cont hm))).comp (N15_6.fieldGraph_graphPath h.q.1 (h.ordered h.last.1)).1, ?_⟩
  filter_upwards [h.rest, (h.read h.last.1).2] with ω h3 h4
  rw [h3, mapK_of h4.1, through_edge]
  exact fun h5 => h.bounded (chart_image hm (trace_map hm h4.1 h5))

/-- What comes before the last disk is independent of the last piece. -/
theorem given_rest : Given (Q.map B) (fun B => B.through {D₀.enter}) (fun B => B.after (B.through {D₀.enter}))
    (fun _ => (inChart D₀.chart (chordal p.q (w D₀))).map (fun B => B.through I.oneEdge)) := by
  have := h.prob
  have hP : IsProbabilityMeasure (Q.map B) := (Measure.isProbabilityMeasure_map_iff h.meas).2 inferInstance
  obtain ⟨g, hg, hg'⟩ := h.rest_eq
  obtain ⟨-, f, hf, hf'⟩ := h.past
  have h1 : IndepFun (fun ω => (B ω).through {D₀.enter}) (fun ω => (B ω).after ((B ω).through {D₀.enter})) Q :=
    (h.split.comp hf hg).congr hf' hg'.symm
  have h2 := given_const (Q := Q.map B) (measurable_upto _).aemeasurable (measurable_rest D₀.enter).aemeasurable
    (indep_map_two h.meas (measurable_upto _) (measurable_rest _) h1)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_rest _).aemeasurable h.meas] at h2
  rw [← h.rest_law]
  exact h2

/-- The law of a raw piece with its field. -/
def rawLaw (_ : Seen p I second A Q B D₀ X w) (D : Chamber) : Measure (Curve × HField) :=
  (paired p.q (w D)).map (Prod.map (mapK D.chart) id)

theorem rawLaw_fst {D : Chamber} (hD : D ∈ complete I A second) : (h.rawLaw D).map Prod.fst = (Q.map B).map D.piece := by
  have hm := measurable_mapK (chart_cont (disk_marked hD.1))
  obtain ⟨h1, h2⟩ := h.read hD.1
  rw [rawLaw, Measure.map_map measurable_fst (hm.prodMap measurable_id),
    AEMeasurable.map_map_of_aemeasurable (measurable_piece D).aemeasurable h.meas,
    show Prod.fst ∘ Prod.map (mapK D.chart) (id : HField → HField) = mapK D.chart ∘ Prod.fst from rfl,
    ← Measure.map_map hm measurable_fst, N15_6.paired_fst h.q.1 (h.ordered hD.1), ← h1.2,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h1.1]
  refine Measure.map_congr ?_
  filter_upwards [h.piece, h2] with ω h3 h4
  exact (mapK_of h4.1).trans (h3 D hD).symm

/-- Read back in the chart, `rawLaw` is the paired law. -/
theorem back_law {D : Chamber} (hD : D ∈ complete I A second) :
    let F := fun x : Curve × HField => (x.1.map (InverseOn D.chart (closure half)), x.2)
    AEMeasurable F (h.rawLaw D) ∧ (h.rawLaw D).map F = paired p.q (w D) := by
  intro F
  have hm := disk_marked hD.1
  have hK : IsCompact (D.chart '' closure half) := isCompact_half.image_of_continuousOn (chart_cont hm)
  have hi := measurable_mapOn hK (N14_1.continuousOn_inverseOn isCompact_half (chart_cont hm) (chart_inj hm))
  have hr : Measurable (Prod.map (mapK D.chart) (id : HField → HField)) := (measurable_mapK (chart_cont hm)).prodMap measurable_id
  have ht : ∀ᵐ x ∂paired p.q (w D), x.1.trace ⊆ closure half := by
    have := N3_2.ae_trace h.q.1 (h.ordered hD.1)
    rw [← N15_6.paired_fst h.q.1 (h.ordered hD.1)] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have e : F =ᵐ[h.rawLaw D] Prod.map (mapOn (InverseOn D.chart (closure half)) (D.chart '' closure half)) id := by
    refine (ae_map_iff hr.aemeasurable (p := fun x => x.1.trace ⊆ D.chart '' closure half)
      (measurable_fst (measurable_trace hK.isClosed))).2 ?_ |>.mono fun x hx => ?_
    · filter_upwards [ht] with x hx
      show (mapK D.chart x.1).trace ⊆ _
      rw [mapK_of hx]; exact trace_map hm hx
    · show (_, _) = (mapOn _ _ x.1, x.2)
      rw [mapOn, ite_eq_left hx]
  refine ⟨(hi.prodMap measurable_id).aemeasurable.congr e.symm, ?_⟩
  rw [Measure.map_congr e, rawLaw, Measure.map_map (hi.prodMap measurable_id) hr]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ht] with x hx
  show (mapOn _ _ (mapK D.chart x.1), x.2) = x
  rw [mapK_of hx, mapOn, ite_eq_left (trace_map hm hx), map_back hm hx]

end Seen

end IGBlueprint.Lib.N79_1Rul
