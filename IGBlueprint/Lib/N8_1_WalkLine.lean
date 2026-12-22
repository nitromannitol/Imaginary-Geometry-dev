import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.N42_1RawRecords
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_CodeCompLimit
import IGBlueprint.Lib.N8_1_AffineLimits
import IGBlueprint.Lib.N8_1_PieceLimit
import IGBlueprint.Lib.N8_1_AttachTip
import IGBlueprint.Lib.N8_1_PassSites
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N8_1_ConnectSite
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

open N42_1RootCode

set_option maxHeartbeats 1000000 in
attribute [local irreducible] compCode mapCurve root translateCode rawLine in
theorem WalkLine {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (hne : (p.2.1.sites s ∩ s.ray).Nonempty) :
    ∃ M : ℕ, Travels k s (afterWalk k s p) (fun n => afterWalk k s (q (n+M))) := by
  obtain ⟨hrd, hsi, -⟩ := pass_cases h.good h.goods h.moving
  have hne' : ∀ n, ((q n).2.1.sites s ∩ s.ray).Nonempty := fun n =>
    Set.nonempty_iff_ne_empty.2 fun e => hne.ne_empty ((hsi n).1 e)
  obtain ⟨f, h0f, htf, hef, hof⟩ := pass_sites h.good.1 h.moving
  obtain ⟨-, -, hx⟩ := connect_site h.good.1 h0f htf hef hof hne
  obtain ⟨M, hM⟩ := connect_moving h.good h.goods h.moving hne
  refine ⟨M, ?_⟩
  have hsh : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  have H := TravelSub h hsh
  set x := N7_3Geometry.connectX s p.2.1 with hxd
  set y : ℕ → ℝ := fun n => N7_3Geometry.connectX s (q (n+M)).2.1 with hyd
  have hy : Tendsto y atTop (𝓝 x) := hx.comp hsh
  have hw : afterWalk k s p = (compCode (p.1,translateCode x), root k p.2.1 x, false,
      p.2.2.2.join (mapCurve p.1 (Curve.ofRaw (rawLine x)))) := by
    unfold afterWalk
    rw [if_neg hne.ne_empty]
  have hwn : (fun n => afterWalk k s (q (n+M))) = fun n =>
      (compCode ((q (n+M)).1,translateCode (y n)), root k (q (n+M)).2.1 (y n), false,
        (q (n+M)).2.2.2.join (mapCurve (q (n+M)).1 (Curve.ofRaw (rawLine (y n))))) := by
    funext n
    unfold afterWalk
    rw [if_neg (hne' _).ne_empty]
  have hA := AffineLimits hy
  have hline : ∀ d : ℝ, (Curve.ofRaw (rawLine d)).trace ⊆ closure half ∧
      (Curve.ofRaw (rawLine d)).start = pt 0 ∧ (Curve.ofRaw (rawLine d)).finish = realPt d := by
    intro d
    refine ⟨?_,?_,?_⟩
    · rw [linePiece_eq, N42_1RawRecords.line_trace]
      rintro _ ⟨r, -, rfl⟩
      exact N4_5J.realPt_mem_closure r
    · rw [N4_3Rep.start_ofRaw]
      unfold rawLine
      change realPt (((0 : unitInterval) : ℝ) * d) = pt 0
      simp [realPt]
    · rw [N4_3Rep.finish_ofRaw]
      unfold rawLine
      change realPt (((1 : unitInterval) : ℝ) * d) = realPt d
      simp
  have htip : ∀ (c : CodedCursor) (d : ℝ) (w : Word), AtTip c →
      AtTip (compCode (c.1,translateCode d), w, false,
        c.2.2.2.join (mapCurve c.1 (Curve.ofRaw (rawLine d)))) := by
    intro c d w hc
    refine AttachTip hc (hline d).1 (hline d).2.1 (translateCode_maps d) ?_ w
    rw [(hline d).2.2]
    have h00 : pt 0 ∈ closure half := N1_1.pt_mem_cl le_rfl
    unfold foldChart
    rw [Function.comp_apply, foldS_eqOn h00]
    have e : N42_1ChartRead.eval (translateCode d) (id (pt 0)) = translateCode d ⟨pt 0,h00⟩ := by
      simp [N42_1ChartRead.eval, h00]
    rw [e]
    unfold translateCode
    change pt (0 + (d:ℂ)) = realPt d
    rw [zero_add]
    rfl
  have hok : ∀ u : Word, PassWordOK k s u → ¬u.ready → (u.sites s ∩ s.ray).Nonempty →
      PassWordOK k s (root k u (N7_3Geometry.connectX s u)) := by
    intro u hu hr hE
    rw [N7_3Pocket.root_eq hu.1]
    exact (connect_ok hk hu hr hE).1
  rw [hw, hwn]
  refine
    { live := rfl
      lives := fun _ => rfl
      tip := htip p x _ h.tip
      tips := fun n => htip _ _ _ (H.tips n)
      good := hok _ h.good hn hne
      goods := fun n => hok _ (h.goods _) (fun r => hn ((hrd _).1 r)) (hne' _)
      moving := hM
      charts := CodeCompLimit H.charts hA.1 (translateCode_maps x)
        (fun n => translateCode_maps (y n))
      pasts := PieceLimit H hA.2.1 (hline x).1 (fun n => (hline (y n)).1) (hline x).2.1
        (fun n => (hline (y n)).2.1) }

end IGBlueprint.Lib.N8_1StageAlign
