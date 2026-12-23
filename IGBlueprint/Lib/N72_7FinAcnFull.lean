import IGBlueprint.Lib.N72_7FinAcnWlk
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N72_7FinFdeTip

/-!
# Node 72.7, `AbsNear`: a walk with one turn whose path lives forever

`first_chord`: if the word of the data plus `θ χ` is legal, the walk with one instruction is the path of this word, and it is a simple chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N69_4Fin (fst ini_turn' ini_strand' first_line)

variable {k θ : ℝ} {b : Steps} {s : Side}

theorem first_chord (hk : flowing k) (hb : b.valid) (hV : BoundaryPlan.valid [foreverTurn θ s]) (hp : b.permits k [foreverTurn θ s])
    (h : ∀ s : Side, ∀ᶠ z in 𝓝[>] (0:ℝ), -2 < b.reading k θ s (s.sign * z)) (hl : ((tw k θ b).word k 0 0).legal) :
    ∀ᵐ g ∂b.law, (Outward.result k b [foreverTurn θ s] g).state.past = graphPath k ((tw k θ b).word k 0 0) (shift g (θ * chi k)) ∧
      (Outward.result k b [foreverTurn θ s] g).state.past.Simple ∧ halfChord (Outward.result k b [foreverTurn θ s] g).state.past := by
  obtain ⟨S, hS, h1⟩ := tw_heights (θ := θ) hk.1 hb
  have hr := (tw_ready hk.1 hb h).2
  have h0 := N49_3Fin.graph_side hk.1 hl
  rw [← tw_law hb hk.1] at h0
  have h0' : ∀ᵐ g ∂b.law, (graphPath k ((tw k θ b).word k 0 0) (shift g (θ * chi k))).start = pt 0 ∧
      (graphPath k ((tw k θ b).word k 0 0) (shift g (θ * chi k))).finish = pole ∧
      (graphPath k ((tw k θ b).word k 0 0) (shift g (θ * chi k))).trace ⊆ closure half :=
    ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h0
  filter_upwards [ae_path hk hb hV hp, first_line hk hb θ hr (N5_2.word_ordered _ _ _ _) hS h1, h0'] with g hP h2 h5
  rw [← h2.1] at h5 ⊢
  set c := Outward.initial k b g with hc
  set i := foreverTurn θ s
  have hrun : c.state.runs k i.θ := ⟨rfl, by rw [ini_turn']; exact hr⟩
  have hg : N42_1Fin.Good k (c.state.turn k i.θ) (c.state.strand k i.θ) := hP.launch 0 i rfl hrun
  have hX := ini_strand' (k := k) (b := b) (h := g) θ
  have hne : ¬ c.ended [foreverTurn θ s] := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact absurd (show 1 ≤ 0 from h) (by norm_num)
  have hs1 : Outward.atStage k b [foreverTurn θ s] g 1 = c.flow k i := (atStage_succ 0).trans (step_flow hne rfl hrun)
  have hreg := hg.ok.reg
  have hlife := hg.ok.pos
  rw [← hX] at h5 ⊢
  have ht : (c.state.strand k i.θ).life = ⊤ := by
    by_contra ht
    have h6 : (c.state.strand k i.θ).path.finish = pole := h5.2.1
    rw [N59_1Fin.path_seg hreg hlife (lt_top_iff_ne_top.2 ht), _root_.IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde.seg_fin hreg] at h6
    exact OnePoint.coe_ne_infty _ h6
  have hf : ftime c k i = ⊤ := (min_eq_right le_top).trans ht
  have d1 : (c.flow k i).state.done = true := by rw [flow_top hf]
  have d2 : (c.flow k i).state.past = c.state.past.join ((c.state.strand k i.θ).path.map c.state.chart) := by rw [flow_top hf]
  have e : (c.flow k i).state.past = (c.state.strand k i.θ).path := by
    rw [d2]
    have h4 : (c.state.strand k i.θ).path.start = pt 0 := h5.1
    rw [show c.state.chart = id from N42_1Fin.translate_zero, N1_1.map_id]
    have : c.state.past = Curve.const (c.state.strand k i.θ).path.start := by rw [h4]; exact congrArg Curve.const N7_3Fin.realPt_zero
    rw [this, N7_4Fin.const_join_all]
  have e1 : (Outward.result k b [foreverTurn θ s] g).state.past = (c.state.strand k i.θ).path := by
    rw [result_eq hk hV.2.2 hP, atStage_ended (m := 1) (by unfold bound; omega) (Or.inl (by rw [hs1]; exact d1)), hs1, e]
  rw [e1]
  have h7 := (hP.st 1).tame.simple
  rw [hs1, e] at h7
  have h8 : halfChord (c.state.strand k i.θ).path := h5
  refine ⟨rfl, h7 ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, h5.1⟩, pole, ⟨1, ⟨zero_le_one, le_rfl⟩, h5.2.1⟩, OnePoint.coe_ne_infty _⟩, h8⟩

end IGBlueprint.Lib.N72_7Fin.Acn
