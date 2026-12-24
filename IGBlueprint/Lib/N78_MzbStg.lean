import IGBlueprint.Lib.N78_MyrStg
import IGBlueprint.Lib.N78_MyqDet
import IGBlueprint.Lib.N78_MxhAes
import IGBlueprint.Lib.N78_MzbWrd
import IGBlueprint.Lib.N11_4SsrFlt

/-!
# Node 78.1, `HeadWordStep`: the stage of the line at the stop

`ae_head`: for almost every field a line which goes on after the stop is a stage cut at a time `T`, and its head has all properties of `HeadOK`. The part of `N78_Myq.headStep` which
is needed here, proved from the stage law without the module `N78_MyqTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin (Facts)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word}

/-- What holds for almost every stage holds for a stage of the line of almost every field. -/
theorem ae_of_stage (hq : flowing q) (hw : w.ready) {Q : Stage → Prop} (h : ∀ᵐ a ∂stageLaw q w, Q a) :
    ∀ᵐ h ∂w.field q, ∃ a : Stage, a.path = graphPath q w h ∧ Q a := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec (k := q) ⟨hq.1, hq.2.le⟩ hw
  rw [← h2] at h
  have h5 : ∀ᵐ c ∂chordal q w, ∃ a : Stage, a.path = c ∧ Q a := by
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h] with c a b using ⟨_, a.1, b⟩
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  rw [← N78_Mae.graph_law hq.1 hw.1] at h5
  exact ae_of_ae_map hG.1.aemeasurable h5

/-- The cut of a stage on which the stop is live, with the tip in the open half plane (`N78_Myq.cut_of`). -/
theorem cut_at {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) {a : Stage} (hF : Facts w a) (hR : N42_1Fin.Reg w a) (hr : N11_4Gate.Rat w a)
    (hG : a ∈ N10_6Fin.Gd) (hl : a.path ∈ S.live) (ht : (S.cut a.path).finish ∈ half) : ∃ t : ℝ≥0, N78_Myq.Cut w a t ∧ a.segment t = S.cut a.path := by
  have hE := (N11_4Gate.live_iff_ES hS h0 hG).1 hl
  obtain ⟨h1, -, h3, -⟩ := N10_6Fin.ES_spec hS hE
  have hpos := N11_4Gate.Tm_pos hS h0 hE
  have hfin : (a.segment (N10_6Fin.Tm S a)).finish = pt (a.η (N10_6Fin.Tm S a)) := by
    obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts hF).exists_cuts hpos h1
    have hL : N7_4.ZipConj.LiveStage a (N10_6Fin.Tm S a) := ⟨hF.gen, hF.frozen.1, hF.zero, hpos, h1.le⟩
    rw [hd.tip, hL.closed.2.2.2.1]
  have hH : a.η (N10_6Fin.Tm S a) ∈ H := by
    rw [← h3, hfin] at ht
    obtain ⟨z, hz, e⟩ := ht
    exact OnePoint.coe_injective e ▸ hz
  exact ⟨_, ⟨hF, hR, hr, N10_6Fin.Gd.gst hG, hpos, h1, hH⟩, h3⟩

/-- At a tip in the open half plane the marks of the head are away from 0. -/
theorem mark_ne {a : Stage} {T : ℝ≥0} (hG : a ∈ GoodSt) (hc : N78_Myq.Cut w a T) (σ : Side) : N14_1FinTrcFwd.img a T σ 0 ≠ 0 := fun h => by
  obtain ⟨U, -, hch⟩ := segChart_chord hG hc.pos
  have e : a.zipChart T (realPt 0) = pt (a.η T) := by
    rw [← hc.chart (N9_8.realPt_mem_closure_half 0), ← hc.finish, ← hch.2.1]
    show _ = segChart (a.segment T) (pt 0)
    unfold realPt; rw [Complex.ofReal_zero]
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, a.zipChart T (realPt x) ∈ half :=
    (N78_Myn.zip_cont hG hc.pos).continuousAt.eventually_mem (N17_2Far.isOpen_half.mem_nhds (by rw [e]; exact ⟨_, hc.tip, rfl⟩))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hs : σ.sign * (σ.sign * (r / 2)) = r / 2 := by cases σ <;> simp [Side.sign]
  have ha : |σ.sign * (r / 2)| = r / 2 := by
    cases σ <;> simp only [Side.sign] <;> [rw [neg_one_mul, abs_neg]; rw [one_mul]] <;> exact abs_of_pos (half_pos hr)
  obtain ⟨y, -, e'⟩ := N78_Myn.zip_out hG hc.pos (σ := σ) (x := σ.sign * (r / 2)) (by rw [h, mul_zero, hs]; exact half_pos hr)
  have h3 : a.zipChart T (realPt (σ.sign * (r / 2))) ∈ half := h2 (by rw [Real.dist_eq, sub_zero, ha]; linarith)
  rw [e'] at h3
  obtain ⟨z, hz, e2⟩ := h3
  have hz : 0 < z.im := hz
  rw [OnePoint.coe_injective e2, Complex.ofReal_im] at hz
  exact lt_irrefl _ hz

/-- Without a stop the argument is 0. -/
theorem arg_none (y : Curve) : Lift H (localCoord (headChart none y)) (headArg none y) ∧ EqOn (headArg none y) (fun _ => 0) H :=
  N78_Myq.arg_spec (S := none) (y := y) (N37_3.lift_id H) tendsto_const_nhds

theorem ok_none (hw : w.ready) : HeadOK w (Curve.const (pt 0)) (headChart none (Curve.const (pt 0))) (headArg none (Curve.const (pt 0)))
    (headWord none w (Curve.const (pt 0))) := by
  have hf : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
  have ht : (Curve.const (pt 0)).trace = {pt 0} := N7_3Base.curve_trace_const _
  have h0 : (0 : ℂ) ∉ H := by simp [H, QuantumZipper.H]
  have he : H \ (Curve.const (pt 0)).finiteTrace = H := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz h1 => h0 ?_)
    have h2 : pt z ∈ (Curve.const (pt 0)).trace := h1
    rw [ht] at h2
    rw [← OnePoint.coe_injective (mem_singleton_iff.1 h2)]
    exact hz
  have hI : Complex.I ∈ H := by simp [H, QuantumZipper.H]
  refine ⟨Or.inr rfl, N7_3Base.curve_const_run _ _, ?_, hw, fun s => (ite_eq_left hf).symm, hf.symm, rfl, ⟨Complex.I, he.symm ▸ hI, ?_⟩, (arg_none _).1⟩
  · rw [ht, singleton_subset_iff]
    exact N10_7.mem_closure_half_pt (by simp)
  · have hc : IsPreconnected H := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
    rw [he, hc.connectedComponentIn hI]
    exact N11_4Ssr.Flt.ext_id

/-- **The head of the line**, with and without a stop. -/
theorem ae_head (hq : flowing q) {l r : ℝ} (hl : (Word.adjacent l r).legal) {S : Stop} (hS : S.good) :
    ∀ᵐ h ∂(Word.adjacent l r).field q, let X := graphPath q (Word.adjacent l r) h
      goes S X → HeadOK (Word.adjacent l r) (S.head X) (headChart S (S.head X)) (headArg S (S.head X)) (headWord S (Word.adjacent l r) (S.head X)) ∧
        ∀ S' : PrefixStop, S = some S' → ∃ (a : Stage) (T : ℝ≥0), a ∈ GoodSt ∧ a ∈ wordM (Word.adjacent l r) ∧ N78_Myq.Cut (Word.adjacent l r) a T ∧
          a.segment T = S.head X := by
  have hw : (Word.adjacent l r).ready := N5_2.ready_of_legal hl
  cases S with
  | none => exact Eventually.of_forall fun _ _ => ⟨ok_none hw, fun _ h => by cases h⟩
  | some S =>
    have e : ∀ σ : Side, (Word.adjacent l r).atSide σ = [(0, σ.select l r)] := fun σ => by cases σ <;> rfl
    have h1 : -2 < l := by simpa [cum_single (e .left), Side.select] using hl.2 .left 0 le_rfl
    have h2 : -2 < r := by simpa [cum_single (e .right), Side.select] using hl.2 .right 0 le_rfl
    obtain ⟨hL, hR⟩ := N78_Mxh.adj_sum h1 h2
    have h4 : ∀ᵐ a ∂stageLaw q (Word.adjacent l r), (Facts (Word.adjacent l r) a ∧ N42_1Fin.Reg (Word.adjacent l r) a ∧ N11_4Gate.Rat (Word.adjacent l r) a ∧
        a ∈ N10_6Fin.Gd) ∧ a ∈ GoodSt ∧ a ∈ wordM (Word.adjacent l r) ∧ ∀ t : ℝ≥0, (a.reword (Word.adjacent l r) t).ready := by
      filter_upwards [N8_2Fin.ae_stage ⟨hq.1, hq.2.le⟩ hw, N40_1Fin.ae_reg hq hw, N11_4Gate.ae_rat hq.1 hw.1, N10_6Fin.ae_Gd hq.1 hw.1,
        N6_5.ae_goodSt_legal hq.1 hl, N6_5.ae_wordM_legal hq.1 hl, ae_all_iff.2 fun u : ℚ => N15_1M.ae_ready_reword hq.1 hw.1 (u : ℝ).toNNReal]
        with a a1 a2 a3 a4 a5 a6 a7
      exact ⟨⟨a1, a2.1, a3, a4⟩, a5, a6, N78_Mxh.ready_all a5 hL hR fun u => a7 u (by rw [a5.2.1]; exact ENNReal.coe_lt_top)⟩
    filter_upwards [ae_of_stage hq hw h4] with h ⟨a, e', ⟨b1, b2, b3, b4⟩, b5, b6, b7⟩
    intro X
    have e₂ : a.path = X := e'
    clear_value X
    subst e₂
    intro hg
    obtain ⟨T, c1, c3⟩ := cut_at hS.1 hS.2 b1 b2 b3 b4 hg.1 hg.2
    have c4 : a.segment T = Stop.head (some S) a.path := c3.trans (ite_eq_left hg.1.1).symm
    refine ⟨?_, fun _ _ => ⟨a, T, b5, b6, c1, c4⟩⟩
    rw [← c4]
    refine c1.ok S (by rw [c3]; exact (hS.1.2.2 _ hg.1.1).1) (b7 T) fun σ => ?_
    rw [StrongMarkov.reword_eq_segWord _ b5 b6 c1.pos, cum_single (seg_side b5 b6 c1.pos σ), ite_eq_right]
    rw [not_le, abs_pos]
    exact mark_ne b5 c1 σ

/-- `ae_head` for the line of a pair. -/
theorem ae_move {p : PairParameters} (hp : p.good) (j : Bool) {S : Stop} (hS : S.good) : ∀ᵐ h ∂(movingWord p j).field p.q, let X := graphPath p.q (movingWord p j) h
    goes S X → HeadOK (movingWord p j) (S.head X) (headChart S (S.head X)) (headArg S (S.head X)) (headWord S (movingWord p j) (S.head X)) ∧
      ∀ S' : PrefixStop, S = some S' → ∃ (a : Stage) (T : ℝ≥0), a ∈ GoodSt ∧ a ∈ wordM (movingWord p j) ∧ N78_Myq.Cut (movingWord p j) a T ∧
        a.segment T = S.head X := by
  have hl := N78_Mpk.moving_legal hp j
  cases j
  · exact ae_head hp.1 hl hS
  · exact ae_head hp.1 hl hS

end IGBlueprint.Lib.N78_Mzb
