import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1Graph
import IGBlueprint.Lib.N4_1Stage

/-! # Node 4.1, L3: the graph clause of `agreement` from the exterior decomposition

IG.tex 1481-1494. Let `ξ` be the exterior coordinates of the middle cap, with the field a Borel
function `Ψ` of (middle field, `ξ`), and with `ξ` independent of (segment, middle field). Then
the segment is a Borel function of the middle field (`agreement_graph_of`). The IG I path is a
Borel function of the whole field (`N4_1Stage.exists_fieldGraph`). The segment is a Borel
function of the path off a null set (`aemeasurable_segment_curve`). So the segment is a Borel
function of `(middle field, ξ)`, and `exists_graph_of_indepFun` removes `ξ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

theorem isProbabilityMeasure_coupled {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (coupled k w) := by
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, -⟩, -⟩, -, hlaw⟩ := coupled_spec hk hw
  rw [← hlaw]
  haveI := hP.1
  infer_instance

theorem isProbabilityMeasure_paired {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (paired k w) := by
  haveI := isProbabilityMeasure_coupled hk hw
  unfold paired
  infer_instance

/-- The segment map is a.e. measurable for the law of the IG I path. -/
theorem aemeasurable_segment_curve {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) : AEMeasurable (A.segment N) ((paired q A.word).map Prod.fst) := by
  set E := A.embed '' N.inner.edge.trace
  set F := A.embed '' closure (onSphere N.inner.inside)
  have hΦ : Measurable fun c : Curve => c.through E :=
    N37_3.measurable_through (isClosed_E hN hA)
  have hgeom : ∀ᵐ c ∂(paired q A.word).map Prod.fst, c.start = pt 0 ∧ c.trace ⊆ closure half := by
    have hS : MeasurableSet {c : Curve | c.start = pt 0 ∧ c.trace ⊆ closure half} :=
      (N4_3Start.measurableSet_start (pt 0)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
    exact (ae_map_iff measurable_fst.aemeasurable hS).2 (ae_paired_geom hq hA.1.1)
  have hae : ∀ᵐ c ∂((paired q A.word).map Prod.fst).map (fun c : Curve => c.through E),
      c.trace ⊆ F := by
    refine (ae_map_iff hΦ.aemeasurable
      (N17_2Chart.isClosed_traceIn (isCompact_F hN hA).isClosed).measurableSet).2 ?_
    filter_upwards [hgeom] with c hc
    exact segment_trace_subset hN hA hc.1 hc.2
  exact (N17_2Chart.aemeasurable_map (isCompact_F hN hA) (continuousOn_inverseOn hN hA)
    hae).comp_aemeasurable hΦ.aemeasurable

/-- **L3, graph clause, from the exterior decomposition and its independence.** -/
theorem agreement_graph_of {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {ξ : HField → ℕ → ℝ} {Ψ : Fld N.middle.inside × (ℕ → ℝ) → HField}
    (hξ : Measurable ξ) (hΨ : Measurable Ψ)
    (hdec : ∀ᵐ x ∂paired q A.word, x.2 = Ψ (A.localField N q x.2, ξ x.2))
    (hind : IndepFun (fun x : Curve × HField => (A.segment N x.1, A.localField N q x.2))
      (fun x => ξ x.2) (paired q A.word)) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ x ∂paired q A.word, G (A.localField N q x.2) = A.segment N x.1 := by
  haveI := isProbabilityMeasure_paired hq hA.1.1
  set P := paired q A.word
  -- a measurable version of the segment map
  have hsm := aemeasurable_segment_curve hq hN hA
  set S := hsm.mk (A.segment N)
  have hSm : Measurable S := hsm.measurable_mk
  have hSe : ∀ᵐ x ∂P, S x.1 = A.segment N x.1 := by
    have h := hsm.ae_eq_mk
    exact MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable h.symm
  -- the path is a Borel function of the field
  obtain ⟨F0, hF0m, hF0⟩ := N4_1Stage.exists_fieldGraph hq hA.1.1
  have hY : Measurable fun x : Curve × HField => A.localField N q x.2 :=
    (measurable_localField hN hA q).comp measurable_snd
  have hZ : Measurable fun x : Curve × HField => ξ x.2 := hξ.comp measurable_snd
  have hX : Measurable fun x : Curve × HField => S x.1 := hSm.comp measurable_fst
  have hXF : ∀ᵐ x ∂P, S x.1 = (S ∘ F0 ∘ Ψ) (A.localField N q x.2, ξ x.2) := by
    filter_upwards [hF0, hdec] with x h1 h2
    simp only [Function.comp]
    rw [← h2, h1]
  have hind' : IndepFun (fun x : Curve × HField => (S x.1, A.localField N q x.2))
      (fun x => ξ x.2) P := by
    refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with x hx
    rw [hx]
  obtain ⟨G, hGm, hG⟩ := exists_graph_of_indepFun hX hY hZ (hSm.comp (hF0m.comp hΨ)) hXF hind'
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hG, hSe] with x h1 h2
  rw [← h1, h2]

end IGBlueprint.Lib.N4_1
