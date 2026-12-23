import IGBlueprint.Lib.ExtWangWuLevelStep
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N1_1RestartJoin

/-! # The contact event and the turned field

The contact event at a fixed time is measurable, and the exchanged field of an unzipped field is the
pullback of the exchanged field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin
open InteractingSLE.WangWu (revChartInv negInv negInv_negInv negInv_mem_H)
open QuantumZipper (fwdMapInv)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The forward line of the exchanged field passes through the exchanged tip at time `t`. -/
def Contact (w : Word) (t : ℝ≥0) (p : Stage × HField) : Prop :=
  p.1.life = ⊤ → p.1.η t ∈ H → (graphPath 4 w (N7_1F.turn p.2)).run 1 = pole →
    exchange (pt (p.1.η t)) ∈ (graphPath 4 w (N7_1F.turn p.2)).trace

/-- Membership of a point in a trace is measurable in the pair. -/
theorem measurableSet_mem_trace_pair : MeasurableSet {q : Sph × Curve | q.1 ∈ q.2.trace} := by
  have hB := TopologicalSpace.isBasis_countableBasis Sph
  have e : {q : Sph × Curve | q.1 ∈ q.2.trace}ᶜ =
      ⋃ U ∈ TopologicalSpace.countableBasis Sph,
        U ×ˢ {c : Curve | Disjoint c.trace (closure U)} := by
    ext ⟨x, c⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]
    constructor
    · intro hx
      have hcl : IsClosed c.trace := (N37_3.isCompact_trace c).isClosed
      obtain ⟨U, hU, hxU, hUc⟩ := hB.exists_closure_subset (hcl.isOpen_compl.mem_nhds hx)
      exact ⟨U, hU, hxU, disjoint_left.2 fun y hy hy' => hUc hy' hy⟩
    · rintro ⟨U, -, hxU, hd⟩ hx
      exact disjoint_left.1 hd hx (subset_closure hxU)
  rw [← MeasurableSet.compl_iff, e]
  exact MeasurableSet.biUnion (TopologicalSpace.countable_countableBasis Sph) fun U hU =>
    ((TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet).prod
      (N4_1.measurableSet_disjoint_trace isClosed_closure.isCompact)

theorem measurableSet_contact {w : Word} (hw : w.ordered) (t : ℝ≥0) :
    MeasurableSet {p : Stage × HField | Contact w t p} := by
  have hG : Measurable fun p : Stage × HField => graphPath 4 w (N7_1F.turn p.2) :=
    (N15_6.fieldGraph_graphPath (by norm_num) hw).1.comp (N7_1F.measurable_turn.comp measurable_snd)
  have hη : Measurable fun p : Stage × HField => p.1.η t :=
    (PathMeasurable.measurable_eta_at t).comp measurable_fst
  have h1 : MeasurableSet {p : Stage × HField | p.1.life = ⊤} :=
    (PathMeasurable.measurable_life.comp measurable_fst) (measurableSet_singleton _)
  have h2 : MeasurableSet {p : Stage × HField | p.1.η t ∈ H} :=
    hη QuantumZipper.isOpen_H.measurableSet
  have h3 : MeasurableSet {p : Stage × HField | (graphPath 4 w (N7_1F.turn p.2)).run 1 = pole} :=
    (N1_1.measurable_finish.comp hG) (measurableSet_singleton _)
  have h4 : MeasurableSet {p : Stage × HField |
      exchange (pt (p.1.η t)) ∈ (graphPath 4 w (N7_1F.turn p.2)).trace} :=
    (((N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).measurable.comp hη).prodMk hG)
      measurableSet_mem_trace_pair
  exact h1.imp (h2.imp (h3.imp h4))

theorem pull_neg {m : ℂ → ℂ} (hd : DifferentiableOn ℂ m H) (hi : InjOn m H) (hm : MapsTo m H H)
    (h : HField) : pull m (-h) = -pull m h := by
  obtain ⟨P, -, hP, -⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hd hi hm
    (b := fun _ => 0) continuousOn_const
  ext φ
  show pullAdd hWin m (fun _ => 0) (-h) φ = -(pullAdd hWin m (fun _ => 0) h φ)
  rw [hP, hP]
  simp

/-- **The exchanged field of a pulled back field.** -/
theorem turn_pull {U : ℂ → ℂ} (hd : DifferentiableOn ℂ U H) (hi : InjOn U H) (hm : MapsTo U H H)
    (f : HField) :
    N7_1F.turn (pull U f) = pull (fun z => negInv (U (negInv z))) (N7_1F.turn f) := by
  have hJd := N7_1F.differentiableOn_J
  have hJi := N7_1F.injOn_J
  have hJm := N7_1F.mapsTo_J
  have hVd : DifferentiableOn ℂ (N7_1F.J ∘ U ∘ N7_1F.J) H :=
    hJd.comp (hd.comp hJd hJm) (hm.comp hJm)
  have hVi : InjOn (N7_1F.J ∘ U ∘ N7_1F.J) H := hJi.comp (hi.comp hJi hJm) (hm.comp hJm)
  have hVm : MapsTo (N7_1F.J ∘ U ∘ N7_1F.J) H H := hJm.comp (hm.comp hJm)
  show pull N7_1F.J (-(pull U f)) = pull (N7_1F.J ∘ U ∘ N7_1F.J) (pull N7_1F.J (-f))
  rw [← pull_neg hd hi hm, pull_comp hd hi hm hJd hJi hJm, pull_comp hJd hJi hJm hVd hVi hVm]
  refine pull_congr (fun z _ => ?_) _
  show U (N7_1F.J z) = N7_1F.J (N7_1F.J (U (N7_1F.J z)))
  exact (negInv_negInv _).symm

/-- **The exchanged active field.** -/
theorem turn_active {a : Stage} (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (t : ℝ≥0) (f : HField) :
    N7_1F.turn (a.active 4 f t) = pull (revChartInv a.toDrive.realDriver t) (N7_1F.turn f) := by
  have hc := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 t.coe_nonneg
  have e : a.active 4 f t = pull (a.unzip t) f := by
    unfold Stage.active pull
    rw [chi_four]
    simp only [zero_mul]
  rw [e]
  exact turn_pull hc.1 hc.2.injOn (fun z hz => (hc.2.mapsTo hz).1) f

end IGBlueprint.Lib.ExtWangWuLevel
