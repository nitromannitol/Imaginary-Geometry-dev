import IGBlueprint.Lib.N6_3Field
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1All
import IGBlueprint.Lib.N7_1
import IGBlueprint.Profiles

/-!
# Node 9.1: the terminal run identity for every positive k
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3 IGBlueprint.Lib.StageMarkov

/-- Exact `0 < k` version of `N6_3.hterm_run`. -/
theorem hterm_run_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (N : ℕ) {t : ℝ≥0}
    (ht : 0 < t) (hNt : (rad N ^ 2).toNNReal ≤ t)
    (hlife : ∀ᵐ a ∂stageLaw k w, a.life = ⊤)
    (Θ : Stage → Curve → Curve)
    (hΘ : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ p.1 p.2)
    (hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ a (rpath w t a) ∈ G))
    (hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (Θ a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G)
    (E : Set (Curve × Curve)) (hE : MeasurableSet E)
    (hs : ∀ y, Germ stubSeq (Prod.mk y ⁻¹' E)) :
    chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      ∫⁻ c, termRef k (w.total .right) (w.total .left) (Prod.mk (stubSeq N c) ⁻¹' E)
        ∂chordal k w := by
  set β := termRef k (w.total .right) (w.total .left) with hβ
  haveI : IsProbabilityMeasure β := isProbabilityMeasure_ref hk
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  have hch : chordal k w = e.law.map fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    chordal_eq_raw hk hw.1 hR
  have hpathω := hpath e X hR hlaw
  have hkerω := hker e X hR hlaw
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hfg⟩ := hR
  have hY : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at hlife
  have hlifeω := ae_of_ae_map hXm.aemeasurable hlife
  have hstub : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧
      Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path ∧
      stubSeq N (X ω).path = pstub N (X ω) := by
    filter_upwards [hfg, hEv.2.2.2.2.2, hlifeω] with ω h hp hl
    exact ⟨hl, (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.2)).symm,
      (pstub_eq h.2 hl h.1.1 hp.1 N).symm⟩
  set D : Set (Stage × Curve) := {p | (pstub N p.1, Θ p.1 p.2) ∈ E} with hDdef
  have h1 : Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => pstub N p.1 := by
    intro S hS
    have e1 : (fun p : Stage × Curve => pstub N p.1) ⁻¹' S = (pstub N ⁻¹' S) ×ˢ univ := by
      ext p; simp
    rw [e1]
    exact @MeasurableSet.prod Stage Curve (pastσ w t) _ _ _
      (measurable_pstub_past w N hNt hS) MeasurableSet.univ
  have hD : MeasurableSet[(pastσ w t).prod inferInstance] D := (h1.prodMk hΘ) hE
  have hDb : MeasurableSet D := prod_past_le w t D hD
  have hT : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
    measurableSet_lt measurable_const PathMeasurable.measurable_life
  have hSm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} :=
    hT.inter ((measurable_id.prodMk (measurable_rpath w t)) hDb)
  have hmk := markov_past hk hw.1 ht hD
  have hL : chordal k w {c | (stubSeq N c, c.rev) ∈ E} =
      stageLaw k w {a | (t : ℝ≥0∞) < a.life ∧ (a, rpath w t a) ∈ D} := by
    rw [hch, Measure.map_apply hY (s := {c : Curve | (stubSeq N c, c.rev) ∈ E})
      ((measurable_stubRev N) hE), ← hlaw, Measure.map_apply hXm hSm]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hstub, hpathω] with ω h hp
    obtain ⟨hl, hc, hst⟩ := h
    have hmem := hp (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
    simp only [mem_preimage, mem_setOf_eq, hc, hst, hl, ENNReal.coe_lt_top, true_and, hDdef]
    exact hmem
  have hβm : Measurable fun y : Curve => β (Prod.mk y ⁻¹' E) := measurable_measure_prodMk_left hE
  have hTae : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | (t : ℝ≥0∞) < a.life} := by
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable hT).2 ?_
    filter_upwards [hlifeω] with ω hl
    show (t : ℝ≥0∞) < (X ω).life
    rw [hl]
    exact ENNReal.coe_lt_top
  rw [hL, hmk, Measure.restrict_eq_self_of_ae_mem hTae]
  haveI := isFiniteKernel_rker hk w t
  have hκm : Measurable fun a => rker hk w t a (Prod.mk a ⁻¹' D) :=
    Kernel.measurable_kernel_prodMk_left hDb
  have hR1 : ∫⁻ a, rker hk w t a (Prod.mk a ⁻¹' D) ∂(e.law.map X) =
      ∫⁻ a, β (Prod.mk (pstub N a) ⁻¹' E) ∂(e.law.map X) := by
    rw [lintegral_map hκm hXm, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
      (hβm.comp (measurable_pstub N)) hXm]
    refine lintegral_congr_ae ?_
    filter_upwards [hkerω] with ω ha
    exact ha (Prod.mk (pstub N (X ω)) ⁻¹' E) (hs _)
  rw [← hlaw, hR1, lintegral_map (f := fun a => β (Prod.mk (pstub N a) ⁻¹' E))
    (hβm.comp (measurable_pstub N)) hXm, hch,
    lintegral_map (f := fun c => β (Prod.mk (stubSeq N c) ⁻¹' E))
      (hβm.comp (measurable_stub _)) hY]
  refine lintegral_congr_ae ?_
  filter_upwards [hstub] with ω h
  obtain ⟨_, hc, hst⟩ := h
  simp only [Function.comp_apply, hc, hst]

end IGBlueprint.Lib.N9_1
