import IGBlueprint.Lib.N69_4FinSeeWor
import IGBlueprint.Lib.N47_3FinExi
import IGBlueprint.Lib.N62_6FinBal
import IGBlueprint.Lib.N62_6FinFlw
import IGBlueprint.Lib.N50_2FinYTrf

/-!
# Node 69.4, `SeedStep`: every program begins as its first flow line

`first_way`: if the first turn of a plan can be launched at `0` and its test does not fire at once, then the path of the plan and the path of the first strand have
a common beginning. `test_pos`: the test of `hitTurn` does not fire at once if its set does not contain the image of `0`. `first_line`: almost surely the path
of the first strand is the flow line of the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b : Steps} {V : BoundaryPlan} {i : BoundaryTurn} {h : HField}

/-- The first strand with the angle `φ`. -/
def fst (k : ℝ) (b : Steps) (φ : ℝ) (h : HField) : Stage := sampleStage (k, turnW k (b.word k 0 0) φ, shift h (φ * chi k))

theorem ini_turn' (φ : ℝ) : (Outward.initial k b h).state.turn k φ = turnW k (b.word k 0 0) φ := by
  show turnW k (b.word k 0 0) (φ - 0) = _
  rw [sub_zero]

theorem ini_strand' (φ : ℝ) : (Outward.initial k b h).state.strand k φ = fst k b φ h := by
  unfold SwitchState.strand fst
  rw [ini_turn']
  congr 3
  show shift (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h) _ = _
  rw [pullAdd_zero]

theorem first_way (hk : flowing k) (hV : V.valid) (hP : N42_1Fin.Path k b V h) (hi : V[0]? = some i) (hr : (turnW k (b.word k 0 0) i.θ).ready)
    (hpos : 0 < i.test [] (fst k b i.θ h)) :
    Reg (turnW k (b.word k 0 0) i.θ) (fst k b i.θ h) ∧ 0 < (fst k b i.θ h).life ∧
      (Outward.result k b V h).state.past.initialAgreement (fst k b i.θ h).path := by
  set c := Outward.initial k b h with hc
  have hrun : c.state.runs k i.θ := ⟨rfl, by rw [ini_turn']; exact hr⟩
  have hg : N42_1Fin.Good k (c.state.turn k i.θ) (c.state.strand k i.θ) := hP.launch 0 i hi hrun
  have hX := ini_strand' (k := k) (b := b) (h := h) i.θ
  have hne : ¬ c.ended V := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · have h' : V.length ≤ 0 := h
      rw [List.getElem?_eq_none h'] at hi; exact absurd hi (by simp)
  have hs1 : Outward.atStage k b V h 1 = c.flow k i := (atStage_succ 0).trans (step_flow hne hi hrun)
  have hreg := hg.ok.reg
  have hlife := hg.ok.pos
  have hF : 0 < ftime c k i := by
    refine lt_min ?_ hlife
    show 0 < i.test [] (c.state.strand k i.θ)
    rw [hX]; exact hpos
  obtain ⟨T, hT0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hF
  have hT0' : 0 < T := by exact_mod_cast hT0
  have hTl : (T : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := hT.le.trans (min_le_right _ _)
  have h1 : ((c.state.strand k i.θ).segment T).Prefix (Outward.result k b V h).state.past := by
    have h2 := N47_3Fin.seg_flow hg hT.le
    rw [← hs1] at h2
    rw [result_eq hk hV.2.2 hP]
    exact StrongMarkov.prefix_trans h2 (N47_3Fin.run_pre hk hP (by unfold bound; omega))
  have hgs : c.state.strand k i.θ ∈ N10_6Fin.GSt := ⟨hreg.gen, hreg.fr.1, hreg.zero⟩
  have h3 := N4_6PrefixGeom.segment_prefix_path_alive hreg.gen (N10_6Fin.Lpos hgs hlife) T
  rw [← ini_turn' (k := k) (b := b) (h := h), ← hX]
  refine ⟨hreg, hlife, _, ?_, h1, h3⟩
  refine ⟨_, mem_segment hreg T (zero_le : 0 ≤ T), _, mem_segment hreg T le_rfl, fun e => ?_⟩
  exact hT0'.ne (hreg.inj (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ _ from zero_le) hTl (OnePoint.coe_injective e))

/-- **The first test does not fire at once.** -/
theorem test_pos {F : SphereMap} (hF : ContinuousOn F (closure half)) {A : Set Sph} (hA : IsClosed A) (h0 : F (pt 0) ∉ A) {v : Word} {X : Stage} (hX : Reg v X)
    (φ : ℝ) : 0 < (N47_3Fin.hitTurn F A φ).test [] X := by
  by_contra hn
  have h1 : N47_3Fin.robT A (N47_3Fin.logG F []) X.η ≤ ((0 : ℝ≥0) : ℝ≥0∞) := (not_lt.1 hn)
  have hΓ : ContinuousOn (fun z : ℂ => F (pt z)) {z | 0 ≤ z.im} :=
    hF.comp OnePoint.continuous_coe.continuousOn fun z hz => N6_1.pt_mem_closure_half' hz
  rw [N47_3Fin.robT_le (N47_3Fin.continuous_logG (hF.mono subset_closure) _)] at h1
  obtain ⟨s, hs, h2⟩ := (N47_3Fin.hitBy_iff hA hΓ (G := N47_3Fin.logG F []) (fun z => rfl) hX.cont (N47_3Fin.eta_im hX) 0).1 h1
  have e : s = 0 := le_antisymm hs zero_le
  rw [e, hX.gen.1.1] at h2
  exact h0 h2

/-! ### The first strand is a flow line -/

theorem mvf_zero (φ : ℝ) (h : HField) : N62_6Fin.mvf k 0 φ h = shift h (φ * chi k) := by
  refine Eq.trans ?_ (N50_2Fin.LowY.id_shift (φ * chi k) h)
  unfold N62_6Fin.mvf
  congr 1
  funext z
  rw [Complex.ofReal_zero, add_zero]

/-- **The path of the first strand is the flow line of the data**, read with any word which has the same heights. -/
theorem first_line (hk : flowing k) (hb : b.valid) (φ : ℝ) (hr : (turnW k (b.word k 0 0) φ).ready) {v : Word} (hv : v.ordered) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ y ∉ S, b.value y + φ * chi k = v.heights k y) :
    ∀ᵐ h ∂b.law, (fst k b φ h).path = graphPath k v (shift h (φ * chi k)) ∧ b.line k 0 φ h = graphPath k v (shift h (φ * chi k)) := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have ho := N5_2.word_ordered b k 0 φ
  have hlaw : HasLawOn b.law (fun h => shift h (φ * chi k)) ((turnW k (b.word k 0 0) φ).field k) := by
    refine ⟨(N25_2.measurable_add_fld _).aemeasurable, ?_⟩
    exact map_turn (κ := b.law) (Y := id) hk.1 measurable_id (by rw [Measure.map_id, N42_1Fin.field_word hk.1 hb]) φ
  have h0 := N65_1Fin.pathOf_sample hk hr hlaw
  have e1 : paired k (turnW k (b.word k 0 0) φ) = paired k (b.word k 0 φ) :=
    N33_1FinBd.paired_eq_of_heights hk.1 hr.1 ho ((b.changes.finite_toSet).insert 0) fun y hy => by
      rw [mem_insert_iff, not_or] at hy
      have h1 := N5_2Fin.heights_value hk.1 hb 0 φ hy.1 (by rw [add_zero]; exact hy.2)
      have h2 := N5_2Fin.heights_value hk.1 hb 0 0 hy.1 (by rw [add_zero]; exact hy.2)
      rw [turnW_heights hk.1 _ _ hy.1, h1, h2]; ring
  have e2 : paired k (b.word k 0 φ) = paired k v :=
    N33_1FinBd.paired_eq_of_heights hk.1 ho hv (((b.changes.finite_toSet).insert 0).union hS) fun y hy => by
      rw [mem_union, mem_insert_iff, not_or, not_or] at hy
      rw [N5_2Fin.heights_value hk.1 hb 0 φ hy.1.1 (by rw [add_zero]; exact hy.1.2), add_zero]
      exact hc y hy.2
  have h3 : PathOf k (b.word k 0 φ) b.law (fun h => shift h (φ * chi k)) fun h => (fst k b φ h).path := ⟨h0.1, h0.2.trans e1⟩
  have h2 : PathOf k v b.law (fun h => shift h (φ * chi k)) fun h => (fst k b φ h).path := ⟨h0.1, h0.2.trans (e1.trans e2)⟩
  filter_upwards [N6_3Fin.ae_graph hk.1 hv h2, N6_3Fin.ae_graph hk.1 ho h3] with h a1 a2
  refine ⟨a1.symm, ?_⟩
  rw [N62_6Fin.line_chd, N42_1Fin.translate_zero, N1_1.map_id]
  unfold N62_6Fin.chd
  rw [mvf_zero, a2, a1]

end IGBlueprint.Lib.N69_4Fin
