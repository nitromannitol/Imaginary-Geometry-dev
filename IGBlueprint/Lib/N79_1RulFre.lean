import IGBlueprint.Lib.N79_1RulSee
import IGBlueprint.Lib.N79_1RulRnd

/-!
# Node 79.1, step 1b: the law of the moving line for one held line, end

`Seen.free`: the law of the moving line is `FreeLaw`. The partner fields `G` of `crossingKernel` have to be functions of the moving
line. They are made from the last piece of the line, which has no atoms and is independent of the pieces in the complete disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)

attribute [local instance] N22_1Fin.fldStd

namespace Seen

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {B : Ω → Curve} {D₀ : Chamber} {X : Chamber → Ω → HField} {w : Chamber → Word} (h : Seen p I second A Q B D₀ X w)
include h

/-- A piece as a function of the field of its disk. -/
def pieceOf (_ : Seen p I second A Q B D₀ X w) (D : Chamber) (f : HField) : Curve := mapK D.chart (graphPath p.q (w D) f)

theorem measurable_pieceOf {D : Chamber} (hD : D ∈ complete I A second) : Measurable (h.pieceOf D) :=
  (measurable_mapK (chart_cont (disk_marked hD.1))).comp (N15_6.fieldGraph_graphPath h.q.1 (h.ordered hD.1)).1

theorem piece_eq {D : Chamber} (hD : D ∈ complete I A second) :
    (fun ω => D.piece (B ω)) =ᵐ[Q] fun ω => h.pieceOf D (X D ω) := by
  filter_upwards [h.piece, (h.read hD.1).2] with ω h3 h4
  rw [h3 D hD, pieceOf, mapK_of h4.1]

theorem ind_pieces : iIndepFun (fun D : complete I A second => fun ω => D.1.piece (B ω)) Q := by
  have h1 := h.ind.precomp (g := fun D : complete I A second => (⟨D.1, Or.inl D.2⟩ : Cell I A second D₀))
    fun a b hab => Subtype.ext (congrArg (fun x : Cell I A second D₀ => x.1) hab)
  have h2 := h1.comp (fun D : complete I A second => h.pieceOf D.1) fun D => h.measurable_pieceOf D.2
  exact h2.congr fun D => (h.piece_eq D.2).symm

theorem ind_rest : IndepFun (fun ω => fun D : complete I A second => D.1.piece (B ω))
    (fun ω => (B ω).after ((B ω).through {D₀.enter})) Q := by
  have hc : Countable (complete I A second) := h.count.to_subtype
  obtain ⟨g, hg, hg'⟩ := h.rest_eq
  have hm : Measurable fun (f : complete I A second → HField) (D : complete I A second) => h.pieceOf D.1 (f D) :=
    Measurable.of_eval fun D => (h.measurable_pieceOf D.2).comp (measurable_pi_apply D)
  refine (h.split.comp hm hg).congr ?_ hg'.symm
  filter_upwards [ae_all_iff.2 fun D : complete I A second => h.piece_eq D.2] with ω h3
  funext D; exact (h3 D).symm

/-- The last piece has no atoms. -/
theorem no_atom (hatom : AtomStep) (c : Curve) : (Q.map B).map (fun B => B.after (B.through {D₀.enter})) {c} = 0 := by
  have hm := disk_marked h.last.1
  have h00 : pt 0 ∈ closure half := (congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0
  have he : D₀.enter ∉ edge' I := fun h1 => h1.elim
    (fun h2 => h.bounded (h2 ▸ chart_image hm ⟨pt 0, h00, chart_zero hm⟩)) h.off
  have hf : Measurable fun c : Curve => (mapK D₀.chart c).through (edge' I) :=
    (measurable_edge I).comp (measurable_mapK (chart_cont hm))
  have h1 : (Q.map B).map (fun B => B.after (B.through {D₀.enter})) =
      Q.map (fun ω => (B ω).after ((B ω).through {D₀.enter})) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_rest _).aemeasurable h.meas
  rw [h1, h.rest_law, last_law hm h.bounded h.q.1 (h.ordered h.last.1), Measure.map_apply hf (N1_2.measurableSet_singleton_curve c)]
  have h3 := hatom p.q (w D₀) D₀.chart D₀.U (edge' I) D₀.enter D₀.leave h.q (h.word D₀ h.last.1).1 (chart_strip hm)
    (isClosed_edge' I) he c
  refine measure_mono_null ?_ (ae_iff.1 (h3.and (N3_2.ae_trace h.q.1 (h.ordered h.last.1))))
  intro a ha h4
  refine h4.1 ?_
  rw [← mapK_of h4.2]; exact ha

/-- The partner fields, for the raw pieces. -/
theorem partners_raw (hatom : AtomStep) : ∃ G : complete I A second → Curve → HField,
    (∀ D : complete I A second, AEMeasurable (fun b => (D.1.piece b, G D b)) (Q.map B) ∧
      (Q.map B).map (fun b => (D.1.piece b, G D b)) = h.rawLaw D.1) ∧
    iIndepFun (fun D : complete I A second => fun b => (D.1.piece b, G D b)) (Q.map B) := by
  have hP0 := h.prob
  have hP : IsProbabilityMeasure (Q.map B) := (Measure.isProbabilityMeasure_map_iff h.meas).2 inferInstance
  have hc : Countable (complete I A second) := h.count.to_subtype
  have hJ : ∀ D : complete I A second, IsProbabilityMeasure (h.rawLaw D.1) := fun D => by
    have := N4_1.isProbabilityMeasure_paired h.q.1 (h.ordered D.2.1)
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_mapK (chart_cont (disk_marked D.2.1))).prodMap measurable_id).aemeasurable).2 inferInstance
  have hp : ∀ D : complete I A second, Measurable fun b : Curve => D.1.piece b := fun D => measurable_piece D.1
  have hall : Measurable fun (b : Curve) (D : complete I A second) => D.1.piece b := Measurable.of_eval hp
  have i1 : iIndepFun (fun (D : complete I A second) (b : Curve) => D.1.piece b) (Q.map B) := indep_map h.meas hp h.ind_pieces
  have i2 : IndepFun (fun (b : Curve) (D : complete I A second) => D.1.piece b) (fun b => b.after (b.through {D₀.enter})) (Q.map B) :=
    indep_map_two h.meas hall (measurable_rest _) h.ind_rest
  exact exists_partners (fun D => (hp D).aemeasurable) (measurable_rest _).aemeasurable i1 (h.no_atom hatom) i2
    (fun D => h.rawLaw D.1) (fun D => h.rawLaw_fst D.2)

/-- The partner fields. -/
theorem partners (hatom : AtomStep) : ∃ G : Chamber → Curve → HField,
    (∀ D ∈ complete I A second, HasLawOn (Q.map B) (fun B => ((D.piece B).map (InverseOn D.chart (closure half)),G D B))
      (paired p.q (AnnularCut.word p second I A D))) ∧
    iIndepFun (fun D : complete I A second => fun B => (D.val.piece B,G D.val B)) (Q.map B) := by
  obtain ⟨G, hG, hG'⟩ := h.partners_raw hatom
  refine ⟨fun D b => if hD : D ∈ complete I A second then G ⟨D, hD⟩ b else 0, fun D hD => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.back_law hD
    obtain ⟨h3, h4⟩ := hG ⟨D, hD⟩
    rw [← (h.word D hD.1).2.1 hD]
    simp only [dite_eq_left hD]
    rw [← h4] at h1 h2
    exact ⟨h1.comp_aemeasurable h3, by rw [← h2, AEMeasurable.map_map_of_aemeasurable h1 h3]; rfl⟩
  · convert hG' using 3 with D b
    exact congrArg (Prod.mk (D.1.piece b)) (dite_eq_left D.2)

/-- **The law of the moving line for one held line.** -/
theorem free [StandardBorelSpace Ω] (hatom : AtomStep) (hmatch : MatchStep) : FreeLaw p I second A (Q.map B) := by
  have hP0 := h.prob
  have hP : IsProbabilityMeasure (Q.map B) := (Measure.isProbabilityMeasure_map_iff h.meas).2 inferInstance
  have push : ∀ {P : Curve → Prop}, (∀ᵐ ω ∂Q, P (B ω)) → ∀ᵐ b ∂Q.map B, P b := fun {P} h1 => by
    rw [Measure.map_congr h.meas.ae_eq_mk]
    refine AeFactor.ae_map_of_ae h.meas.measurable_mk ?_
    filter_upwards [h1, h.meas.ae_eq_mk] with ω h2 h3
    rwa [← h3]
  refine ⟨hP, h.partners hatom, ⟨D₀, h.last.1, ⟨_, leave_mem (disk_marked h.last.1), h.last.2⟩, w D₀, (h.word D₀ h.last.1).2.2 h.last, h.given_rest⟩, push h.prior,
    push h.order, push ?_⟩
  filter_upwards [h.rest, (h.read h.last.1).2] with ω h3 h4 h5
  obtain ⟨h6, h7⟩ := stop_spec (disk_marked h.last.1) h4.1 h4.2 I.oneEdge
  rw [← h3] at h6 h7
  exact ⟨D₀, h.last.1, hmatch I h.marked second A (B ω) D₀ h5 h.last h6 h7⟩

end Seen

end IGBlueprint.Lib.N79_1Rul
