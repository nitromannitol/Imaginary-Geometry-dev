import IGBlueprint.Lib.N78_MzlLns
import IGBlueprint.Lib.N78_MzlCut
import IGBlueprint.Lib.N78_MzcTop
import IGBlueprint.Lib.N78_Mzm
import IGBlueprint.Lib.N78_MyuObs
import IGBlueprint.Lib.N77_1FinLin
import IGBlueprint.Lib.N79_1ImageAe

/-!
# Node 78.1, `cx_mass`: `N78_Mzc.MovingPart joined`

`joint_fin`: finitely many points of the edge go to the joint of `L` and `Cn`. `ae_sees_line`: the boundary line is in the open half plane at a dense set of times.
**`movingPart_of`**: `LensPart joined` gives `MovingPart joined`. **`movingPart`**, with `N78_Mzc.lensPart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzd IGBlueprint.Lib.N78_Mzc
open IGBlueprint.Lib.N78_Muf (wOf)
open IGBlueprint.Lib.N79_1Rul (place edge_place chart_inj)

attribute [-instance] IGBlueprint.curveTopology

/-- **Finitely many points of the edge go to a given point.** -/
theorem joint_fin {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {l : Lens} {F : SphereMap} (hI : I.marked)
    (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hc : I.outer.diskChart = (Datum.bare e m).diskChart)
    (hs : ∀ z ∈ closure half, look l (F z) = I.logPoint (value (D.chart z))) (hS : ∀ x, N78_Bds.SideReads e m x) {w : Sph}
    (hT : ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = look l w}.Finite) : {t : ℝ | D.chart (realPt t) ∈ I.oneEdge ∧ F (realPt t) = w}.Finite := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ y : ℝ, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U → y ∈ Icc a b := by
    cases second
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).2 rfl⟩
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).1 rfl⟩
  have hm : D.marked := hD.2.1
  have hmo := I.edgeAngle_mono hI
  have h1 : {y ∈ Icc a b | Datum.edge e m (I.edgeAngle y) = look l w}.Finite :=
    ((seen_fin hS hT (I.edgeAngle a) (I.edgeAngle b)).preimage hmo.injective.injOn).subset fun y hy => ⟨⟨hmo.monotone hy.1.1, hmo.monotone hy.1.2⟩, hy.2⟩
  refine Set.Finite.of_finite_image (f := place D) (h1.subset ?_) ?_
  · rintro _ ⟨t, ⟨ht, hw⟩, rfl⟩
    refine ⟨hab _ (edge_place ht ▸ N79_1Rul.chart_image hm ⟨_, N9_8.realPt_mem_closure_half t, rfl⟩), ?_⟩
    rw [← edge_point hI hc, ← hw, hs _ (N9_8.realPt_mem_closure_half t), edge_place ht]
    rfl
  · intro t ht t' ht' he
    have h2 : D.chart (realPt t) = D.chart (realPt t') := by rw [edge_place ht.1, edge_place ht'.1, he]
    exact Complex.ofReal_injective (OnePoint.coe_injective (chart_inj hm (N9_8.realPt_mem_closure_half t) (N9_8.realPt_mem_closure_half t') h2))

/-- The boundary line of a legal word. -/
theorem ae_sees_line {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) : ∀ᵐ h ∂w.field q, N78_Mxh.Sees (graphPath q w h) := by
  have hP : IsProbabilityMeasure (paired q w) := N18_1Fin.isProb_paired hq.1 hw.1
  have h1 := N78_Mxh.ae_sees hq (N5_2.ready_of_legal hw)
  rw [← N15_6.paired_fst hq.1 hw.1] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  have h3 : ∀ᵐ x ∂paired q w, N78_Mxh.Sees (graphPath q w x.2) := by
    filter_upwards [h2, (N47_3Fin.graph_spec hq.1 hw.1).2] with x a b
    rw [b]; exact a
  have h4 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable (P := fun h : HField => N78_Mxh.Sees (graphPath q w h)) h3
  rwa [N4_1.paired_snd' hq.1 hw.1] at h4

/-- What the observation must have. -/
structure Obd (e : Exp) (j : Bool) (x : DirectedPair) (γ : Ray × Ray) : Prop where
  fit : Piece.Fit e (N78_Mzc.two e x γ)
  side : ∀ y, N78_Bds.SideReads e (N78_Mzc.two e x γ) y

theorem obd {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (j : Bool) :
    Conull p P e {q | Base e q.1 q.2 → Obd e j q.1 q.2} := fun S => by
  filter_upwards [N78_Bax.auxReads p P hp hP e S] with ω h1 hB
  exact ⟨Piece.fit_of_base e _ _ hB, N78_Bds.side_reads hB (h1 hB) (N78_Btl.tailReads e _ _ hB)⟩

theorem ord_conull {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (e : Exp) (j : Bool) : Conull p P e (N78_Myu.Ord j) := fun S => by
  have h := N78_Myu.ae_held hP j
  rw [← S.law] at h
  exact (ae_of_ae_map S.hX h).mono fun ω a => a.2

/-- **`MovingPart joined`** from the lens step. -/
theorem movingPart_of (hLen : LensPart N78_Myz.joined) : MovingPart N78_Myz.joined := by
  intro p P hp hP u hu δ hδ hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hLen p P hp hP u hu δ hδ hf ht e D j
  refine ⟨G₁ ∩ ({q | Base e q.1 q.2 → Obd e j q.1 q.2} ∩ N78_Myu.Ord j), N78_Mxy.conull_inter c₁ (N78_Mxy.conull_inter (obd hp hP e j) (ord_conull hP e j)), ?_⟩
  filter_upwards [o₁] with x hx hs Cn hCn S hS
  have zm : zM e j x ∈ H := N78_Mxf.point_mem hs.1
  have gm := N78_Myu.gap_of hs.1
  have hag := hCn.2.1
  filter_upwards [hx hs Cn hCn S hS, hag, N78_Myu.ae_ln (θ := 0) hp.1 zm, ae_sees_line hp.1 (N78_Mpk.moving_legal hp j), N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j)]
    with h a₁ a₂ hL hX hX' hJ x' γ hW
  have hJ : N78_Myu.JoinedAt p e j x h := hJ
  intro _ _ _ g1 g2 g3 g4 D₀ hD₀ hne v hv F hF
  obtain ⟨⟨N, E₀, hN⟩, hpin, -, -⟩ := a₁ hJ x' γ (N78_Mxy.witness_mono (fun _ h => h.1) hW) g1 g2 g3 g4 D₀ hD₀ hne v hv F hF
  obtain ⟨⟨-, w0, w1⟩, w2, w3, -, w5, w6, -⟩ := hW
  have hB : Base e x' γ := w2.1
  have hO := w0 hB
  have hM' : N78_Muf.Moves (pr x j) (pr x' (!j)) := w3 ▸ (show N78_Muf.Moves (pr x' j) (pr x' (!j)) from w1)
  obtain ⟨⟨T, hLns⟩, b1, b2, b3, b0, t', b4, b5, b6⟩ := lns_of hB hM' gm.1 gm.2.1 hL hX hX'.2.1 hJ (a₂ (N78_Myu.Joined.merged hX.1 hJ)) w5 w6
  have hok : N29_7Fin.LiftOK (lensM e j x) := N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered hM'.lifts) gm.1
  have hoff := off_ends hL hX.1 hX.2.1 hX'.2.1 b4 b5 b6 b1 hLns.move
  obtain ⟨z₀, -, hext⟩ := hF.ext
  have hFc : ContinuousOn F (closure half) := hext.2
  have hlo : Datum.lineOf (N78_Mzc.two e x' γ) (!j) = line e x' γ (!j) := by cases j <;> rfl
  rw [← hlo] at hLns
  obtain ⟨n₀, hn₀⟩ := cut_run hok hLns (Piece.lineLift_spec e _ hO.fit (!j)) b1 b2 hoff hFc
  obtain ⟨c1, c2, B, c3⟩ := N78_Mzm.cut_cross (j := j) w2
  have hq0 : look (lensM e j x) (seedCurve p.q (movingWord p j) (zM e j x) 0 h).finish ≠ pt 0 := by
    by_cases h1 : (seedCurve p.q (movingWord p j) (zM e j x) 0 h).finish = pole
    · rw [h1]; exact b0
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
      have hw : (seedCurve p.q (movingWord p j) (zM e j x) 0 h).finish = pt w := hw.symm
      have h2 : w ≠ 0 := fun h0 => by
        have h3 : (lineAt p j h).run t' = (lineAt p j h).run 0 := by
          rw [show (lineAt p j h).run 0 = pt 0 from hX.2.1, ← h0, ← hw, b1, b6]; exact (N47_3Fin.run_part_zero _ _ _).symm
        exact b4.ne' (hX.1 ⟨b4.le, b5⟩ ⟨le_rfl, zero_le_one⟩ h3)
      have h3 : pt w ∈ closure half := hw ▸ hL.shut ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [hw, look_lift hok h3 h2]
      exact fun h4 => Complex.exp_ne_zero _ (OnePoint.coe_injective h4)
  have hfin := joint_fin c1 c3 hD₀ (e := e) (m := N78_Mzc.two e x' γ) (by rw [c2]; rfl) hF.same hO.side
    (w := (seedCurve p.q (movingWord p j) (zM e j x) 0 h).finish) fun i => by
      have hli : Datum.lineOf (N78_Mzc.two e x' γ) i = line e x' γ i := by cases i <;> rfl
      rw [hli]
      refine line_times hB i ?_ hq0
      rw [N78_Mwd.pr_union x' j]; exact Or.inr b3
  have key : ∀ t : ℝ, t ≠ 0 → t ∉ E₀ ∪ hfin.toFinset → D₀.chart (realPt t) ∈ (wOf e δ u D j x' γ).1.oneEdge → ∀ (k : ℤ) (up : Bool),
      ReadAt e (N78_Mzc.two e x' γ) (wOf e δ u D j x' γ).1 D₀ t (!j) k up → _ := fun t h0 hE he k up hr =>
    hn₀ (k + N) up t (hN t h0 (fun h => hE (Finset.mem_union_left _ h)) he (!j) k up hr) fun h => hE (Finset.mem_union_right _ (hfin.mem_toFinset.2 ⟨he, h⟩))
  have hNn : N = n₀ := by
    obtain ⟨t, ⟨h0, he, up, hr⟩, hE⟩ := hpin.exists_notMem_finset (E₀ ∪ hfin.toFinset)
    have := (key t h0 hE he 0 up hr).1
    rwa [zero_add] at this
  refine ⟨E₀ ∪ hfin.toFinset, fun t h0 hE he k up hr => ?_⟩
  obtain ⟨k1, k2⟩ := key t h0 hE he k up hr
  exact ⟨by omega, k2⟩

/-- **`MovingPart joined`.** -/
theorem movingPart : MovingPart N78_Myz.joined := movingPart_of (lensPart _)

end IGBlueprint.Lib.N78_Mzl
