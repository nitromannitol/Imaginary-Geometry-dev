import IGBlueprint.Lib.N57_2FinCev
import IGBlueprint.Lib.N38_4FinSteps
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N5_3FinFour

/-!
# Node 57.2: the word of a cell

`crit_word`: the inner word of a cell without original interval has the coupled law of the critical pair. `dil_graph`: this law is invariant under
dilations, and the chord of a dilated field is the dilated chord.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.Lib.N47_2FinLaw (marks_finite meas_joint)

variable {K : ℝ}

/-- The law of the field of a cell. -/
abbrev Jc (K : ℝ) : Measure HField := (criticalPair K).field K

/-- The chord of the field of a cell. -/
def Gc (K : ℝ) (h : HField) : Curve := jointGraph ((K, criticalPair K), h)

theorem meas_Gc (K : ℝ) : Measurable (Gc K) := meas_joint _

theorem crit_legal (hK : narrow K) : (criticalPair K).legal := by
  refine ⟨(N38_4Fin.critical_ready hK).1, fun s r hr => ?_⟩
  unfold criticalPair
  rw [N5_3Fin.cum_adjacent _ _ _ hr]
  have := hK.1
  cases s <;> simp only [Side.select, crit] <;> norm_num <;> linarith

theorem graph_ae (hK : 0 < K) {w : Word} (hw : w.ordered) : ∀ᵐ p ∂paired K w, jointGraph ((K, w), p.2) = p.1 := (N47_2Fin.Wal.jointGraph_spec.2 K w hK hw).2

theorem paired_graph (hK : 0 < K) {w : Word} (hw : w.ordered) : (w.field K).map (fun h => (jointGraph ((K, w), h), h)) = paired K w := by
  have hm : Measurable fun h : HField => (jointGraph ((K, w), h), h) := (meas_joint w).prodMk measurable_id
  rw [← N37_3.paired_snd hK hw, Measure.map_map hm measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [graph_ae hK hw] with p hp
  exact Prod.ext hp rfl

/-- **The inner word of a cell without original interval.** -/
theorem crit_word (hK : narrow K) {d : RoundCell} {u : ℂ} {w : Word} (h : d.inherits K w u) (hg : d.genuine u = ∅) :
    paired K (d.b.innerWord K) = paired K (criticalPair K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨-, hl, -, -, -, h6, -⟩ := h
  have hinj : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
  refine N33_1FinBd.paired_eq_of_heights hK0 hl.1 (crit_legal hK).1
    (S := {0} ∪ (d.b.innerWord K).marks ∪ (criticalPair K).marks ∪ (fun y : ℝ => -y⁻¹) ⁻¹' (d.b.changes : Set ℝ))
    ((((finite_singleton _).union (marks_finite _)).union (marks_finite _)).union ((Finset.finite_toSet _).preimage hinj.injOn)) fun y hy => ?_
  simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
  obtain ⟨⟨⟨y0, y1⟩, y2⟩, y3⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.opp.ray := by
    rcases lt_or_gt_of_ne y0 with h2 | h2
    · exact ⟨.right, by show 0 < (-1 : ℝ) * y; linarith⟩
    · exact ⟨.left, by show 0 < (1 : ℝ) * y; linarith⟩
  have hsg : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have ht : -y⁻¹ ∈ s.ray := by
    have h1 : 0 < s.opp.sign * y := hs
    rw [hsg] at h1
    show 0 < s.sign * -y⁻¹
    have : s.sign * -y⁻¹ = -s.sign * y * (y⁻¹) ^ 2 := by field_simp
    rw [this]; positivity
  have h7 := (h6 s _ ht y3 (by rw [hg]; exact notMem_empty _)).2
  rw [show |(-y⁻¹)⁻¹| = |y| by rw [inv_neg, inv_inv, abs_neg]] at h7
  have h8 : (criticalPair K).cum s.opp |y| = crit K := by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ _ (abs_nonneg y)]; cases s <;> rfl
  rw [N42_1Fin.heights_cum hl.1 hs y1, N42_1Fin.heights_cum (crit_legal hK).1 hs y2, h7, h8]

theorem crit_field (hK : narrow K) {d : RoundCell} {u : ℂ} {w : Word} (h : d.inherits K w u) (hg : d.genuine u = ∅) :
    (d.b.innerWord K).field K = Jc K ∧ ∀ᵐ h ∂Jc K, jointGraph ((K, d.b.innerWord K), h) = Gc K h := by
  have hK0 : 0 < K := by linarith [hK.1]
  have e := crit_word hK h hg
  have hl : (d.b.innerWord K).legal := h.2.1
  have e1 := N37_3.paired_snd hK0 hl.1
  have e2 := N37_3.paired_snd hK0 (crit_legal hK).1
  refine ⟨by rw [← e1, e, e2], ?_⟩
  have h1 := graph_ae hK0 hl.1
  rw [e] at h1
  rw [Jc, ← e2]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (meas_joint _) (meas_Gc K))).2 ?_
  filter_upwards [h1, graph_ae hK0 (crit_legal hK).1] with p a1 a2
  exact a1.trans a2.symm

/-- **Dilations.** -/
theorem dil_graph (hK : narrow K) {k : ℝ} (hk : 0 < k) : HasLawOn (Jc K) (dilField hk) (Jc K) ∧
    ∀ᵐ h ∂Jc K, Gc K (dilField hk h) = (Gc K h).map (dilation k) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have ho := (crit_legal hK).1
  have hm : Measurable (dilField hk) := measurable_dilField hk
  have hc : Measurable fun A : Curve => A.map (dilation k) := N61_1.measurable_cmap (N61_1.continuous_dilation hk.ne')
  have e : (paired K (criticalPair K)).map (fun p => (p.1.map (dilation k), dilField hk p.2)) = paired K (criticalPair K) :=
    (ExtWangWuLevel.paired_dil hK0 ho hk).trans (congrArg (paired K) (ExtWangWuLevel.wdil_adjacent _ _ _))
  have hmm : Measurable fun p : Curve × HField => (p.1.map (dilation k), dilField hk p.2) := (hc.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have e2 := N37_3.paired_snd hK0 ho
  refine ⟨⟨hm.aemeasurable, ?_⟩, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd hmm, e2] at h1
    rw [Jc, ← e2, Measure.map_map hm measurable_snd]
    rw [e2]; exact h1
  · have h1 := graph_ae hK0 ho
    rw [← e] at h1
    rw [Jc, ← e2]
    refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun ((meas_Gc K).comp hm) (hc.comp (meas_Gc K)))).2 ?_
    filter_upwards [ae_of_ae_map hmm.aemeasurable h1, graph_ae hK0 ho] with p a1 a2
    show jointGraph _ = (jointGraph _).map _
    rw [a2]; exact a1

end IGBlueprint.Lib.N57_2Fin
