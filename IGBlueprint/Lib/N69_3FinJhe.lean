import IGBlueprint.Lib.N69_3FinJco
import IGBlueprint.Lib.N47_3FinExi
import IGBlueprint.Lib.N47_3FinHat

/-!
# Node 69.3, `JunctStep`: the beginning of a run

**`first_head`**: a run begins with a piece of the strand, or of the walk, of its first turn, when no time of the first step is zero. **`first_pos`**: the first test
has a positive time when the root is not in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf hitTurn robT robT_eq logG mv_run planOf_get eta_im)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

theorem init_chart : (Outward.initial k b h).state.chart = id := N42_1Fin.translate_zero

theorem init_past (X : Curve) (hX : X.start = pt 0) :
    (Outward.initial k b h).state.past.join (X.map (Outward.initial k b h).state.chart) = X := by
  rw [init_chart, N1_1.map_id]
  have : (Outward.initial k b h).state.past = Curve.const X.start := by rw [hX]; exact congrArg Curve.const N7_3Fin.realPt_zero
  rw [this, N7_4Fin.const_join_all]

/-- A common beginning which is not constant. -/
theorem head_of {A B C : Curve} (h1 : C.Prefix A) (h2 : C.Prefix B) (hC : C.start ≠ C.finish) :
    ∃ p ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ioc (0:ℝ) 1, A.part 0 p = B.part 0 q := by
  obtain ⟨p, hp, e1⟩ := h1
  obtain ⟨q, hq, e2⟩ := h2
  have key : ∀ (X : Curve) (x : ℝ), X.part 0 x = C → x ≠ 0 := fun X x e e0 => hC (by
    rw [← e, e0, N31_6.start_part, N31_6.finish_part])
  exact ⟨p, ⟨hp.1.lt_of_ne (key _ _ e1).symm, hp.2⟩, q, ⟨hq.1.lt_of_ne (key _ _ e2).symm, hq.2⟩, e1.trans e2.symm⟩

/-- **The beginning of a run.** -/
theorem first_head (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hP : Path k b u h) {i : BoundaryTurn} (hi : u[0]? = some i)
    (h1 : ((Outward.initial k b h).state.turn k i.θ).ready → 0 < i.test [] ((Outward.initial k b h).state.strand k i.θ)) (h2 : ∀ s, 0 < i.walk [] s) :
    ∃ S : Curve, (∃ p ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ioc (0:ℝ) 1, (Outward.result k b u h).state.past.part 0 p = S.part 0 q) ∧
      ((((Outward.initial k b h).state.turn k i.θ).ready ∧ S = ((Outward.initial k b h).state.strand k i.θ).path) ∨
        (¬ ((Outward.initial k b h).state.turn k i.θ).ready ∧ S = alongRay (wside (Outward.initial k b h) k i))) := by
  set x := Outward.initial k b h with hx
  have hd : x.state.done = false := rfl
  have hne : ¬ x.ended u := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · have := List.getElem?_eq_none (show u.length ≤ 0 from h)
      rw [this] at hi; exact absurd hi (by simp)
  have hs1 : Outward.atStage k b u h 1 = x.step k u := atStage_succ 0
  have hres : (Outward.atStage k b u h 1).state.past.Prefix (Outward.result k b u h).state.past := by
    rw [result_eq hk hu hP]; exact N47_3Fin.run_pre hk hP (by unfold bound; omega)
  have hidx : u[x.index]? = some i := hi
  by_cases hr : x.state.runs k i.θ
  · have hg : Good k (x.state.turn k i.θ) (x.state.strand k i.θ) := hP.launch 0 i hidx hr
    set a := x.state.strand k i.θ with ha
    have hreg : N42_1Fin.Reg (x.state.turn k i.θ) a := hg.ok.reg
    have hf : 0 < ftime x k i := lt_min (h1 hr.2) hg.ok.pos
    obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) ≤ ftime x k i := by
      obtain ⟨T, hT0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hf
      exact ⟨T, by exact_mod_cast hT0, hT.le⟩
    have hgs : a ∈ N10_6Fin.GSt := ⟨hreg.gen, (N47_3Fin.Good.cont hg).1.1, hreg.zero⟩
    have hLp := N10_6Fin.Lpos hgs hg.ok.pos
    refine ⟨a.path, ?_, Or.inl ⟨hr.2, rfl⟩⟩
    refine head_of (C := a.segment T) (StrongMarkov.prefix_trans ?_ hres) (N4_6PrefixGeom.segment_prefix_path_alive hreg.gen hLp T) ?_
    · rw [hs1, step_flow hne hidx hr]; exact N47_3Fin.seg_flow hg hT
    · rw [N40_1Fin.seg_finish hreg, N47_3Fin.seg_start hreg]
      intro e
      have e2 := OnePoint.coe_injective e
      rw [← hreg.gen.1.1] at e2
      exact hT0.ne (hreg.inj (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by simp) (show (T : ℝ≥0∞) ≤ a.life from hT.trans (min_le_right _ _)) e2)
  · have hn : ¬ (x.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
    set s := wside x k i with hsd
    refine ⟨alongRay s, ?_, Or.inr ⟨hn, rfl⟩⟩
    have hlin : ∀ y : ℝ, 0 < s.sign * y → (linePiece 0 y).start ≠ (linePiece 0 y).finish := fun y hy e => by
      rw [N8_2Fin.finish_line, (N59_1Fin.line_simple (x := 0) (y := y) (fun h => by rw [← h, mul_zero] at hy; exact lt_irrefl _ hy)).2] at e
      have := N7_3Fin.realPt_inj (e.trans (show translate (y : ℂ) (pt 0) = realPt y by show pt ((0:ℂ) + (y:ℂ)) = _; rw [zero_add]; rfl))
      rw [← this, mul_zero] at hy; exact lt_irrefl _ hy
    rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
    · have hpos : 0 < s.sign * wend x k i := by
        by_cases hle : i.walk x.log s ≤ Outward.lengthToVertex (x.state.turn k i.θ) s
        · have h3 : wtime x k i = i.walk x.log s := min_eq_left hle
          have h4 : 0 < wtime x k i := h3 ▸ h2 s
          show 0 < s.sign * (s.sign * _)
          rw [← mul_assoc, sg_sq, one_mul]
          exact ENNReal.toReal_pos h4.ne' ht.ne
        · exact (wend_site ht hle).2
      refine head_of (C := linePiece 0 (wend x k i)) (StrongMarkov.prefix_trans ?_ hres) (N47_3Fin.line_pre hpos) (hlin _ hpos)
      rw [hs1, step_walk hne hidx hr, walk_fin ht]
      show (linePiece 0 (wend x k i)).Prefix (x.state.past.join ((linePiece 0 (wend x k i)).map x.state.chart))
      rw [init_past _ ((N59_1Fin.line_simple (x := 0) (y := wend x k i) (fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos)).2.trans N7_3Fin.realPt_zero)]
      exact N43_1Fin.prefix_refl _
    · have hpos : 0 < s.sign * (s.sign * 1) := by rw [← mul_assoc, sg_sq]; norm_num
      refine head_of (C := linePiece 0 (s.sign * 1)) (StrongMarkov.prefix_trans ?_ hres) (N47_3Fin.line_pre hpos) (hlin _ hpos)
      rw [hs1, step_walk hne hidx hr, walk_top ht]
      show (linePiece 0 _).Prefix (x.state.past.join ((alongRay s).map x.state.chart))
      rw [init_past _ (N14_1.alongRay_start s)]
      exact N47_3Fin.line_pre hpos

variable {D : HitBook} {p : HitProgram} {F : SphereMap}

/-- **The time of the first test is positive.** -/
theorem first_pos (hF : ContinuousOn F (closure half)) (hP : Path k b (planOf p D F) h) (h0 : F (pt 0) ∉ p.aim D 0) {X : ℝ≥0 → ℂ} (hX : Continuous X)
    (hi : ∀ t, 0 ≤ (X t).im) (hX0 : X 0 = 0) : 0 < robT (p.aim D 0) (logG F []) X := by
  have hc : ContinuousOn (fun z : ℂ => F (pt z)) {z | 0 ≤ z.im} :=
    hF.comp OnePoint.continuous_coe.continuousOn fun z hz => N1_1.pt_mem_cl hz
  have hG : ∀ z : N47_3Fin.HP, logG F [] z = F (pt z) := fun z => by
    unfold logG
    have := mv_run hP 0 rfl (z := z)
    rw [show (Outward.atStage k b (planOf p D F) h 0).log = [] from rfl] at this
    rw [this]
    show F ((Outward.initial k b h).state.chart (pt z)) = _
    rw [init_chart]; rfl
  rw [robT_eq (aim_closed 0) hc hG hX hi]
  refine pos_iff_ne_zero.2 fun e => h0 ?_
  have h1 := N47_4Fin.firstHit_mem (X := fun t => F (pt (X t))) (aim_closed (p := p) (D := D) 0) (hc.comp_continuous hX hi) (by rw [e]; exact ENNReal.zero_lt_top)
  rw [e, ENNReal.toNNReal_zero, hX0] at h1
  exact h1

end IGBlueprint.Lib.N69_3Fin
