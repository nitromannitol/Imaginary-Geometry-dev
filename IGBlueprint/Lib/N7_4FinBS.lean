import IGBlueprint.Lib.N7_4FinBR

/-!
# Node 7.4: the laws of the cut lines, read from the two pieces

`law_A`: `lawA` is the mean over the two pieces, the first line first. `law_B`: the same for `lawB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (cut farSet isClosed_farSet pt_mem_farSet measurable_cut)

variable {k : ℝ} {s : Side} {w : Word}

/-- **The image of a cut curve is the cut of the image**, when the chart detects the cut. -/
theorem map_through {Y : Curve} {f : SphereMap} (hY : Y.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) {A B : Set Sph} (hA : IsClosed A)
    (h : ∀ q ∈ closure half, q ∈ A ↔ f q ∈ B) : (Y.map f).through B = (Y.through A).map f := by
  have hp : ∀ u, Y.rep u ∈ closure half := fun u => hY (N17_2Chart.rep_mem_trace Y u)
  obtain ⟨τ, h1, h2⟩ := raw_first Y.rep hA
  have e1 : Y.through A = Curve.ofRaw (N6_1C.cut.curry (Y.rep, τ)) := by
    have := N6_1.through_ofRaw Y.rep h1 h2
    rwa [N17_2Chart.ofRaw_rep] at this
  have hp' : ∀ u, N6_1C.cut.curry (Y.rep, τ) u ∈ closure half := fun u => hp (N6_1C.tmul τ u)
  set q := N17_2Chart.comp f Y.rep hf hp with hq
  have e2 : (Y.through A).map f = Curve.ofRaw (N6_1C.cut.curry (q, τ)) := by
    rw [e1, N17_2Chart.map_ofRaw compactH hp' hf]
    rfl
  have e3 : Y.map f = Curve.ofRaw q := N17_2Chart.map_eq compactH hY hf
  rw [e2, e3]
  exact N6_1.through_ofRaw q (fun u hu hm => h1 u hu ((h _ (hp u)).2 hm)) (h2.imp (fun h3 => (h _ (hp τ)).1 h3) id)

/-- The piece of a stage up to the first visit is the cut of its path. -/
theorem seg_through {F : Set Sph} (hF : IsClosed F) {a : Stage}
    (ha : a ∈ N10_6Fin.ES (N4_6ClosedHit.closedHit F)) : a.segment (cT F a) = a.path.through F :=
  (N10_6Fin.ES_spec (N4_6ClosedHit.closedHit_valid hF) ha).2.2.1

/-- The cut of the image of a path is the image of its piece. -/
theorem cut_img {R : ℝ} (hR : 0 < R) {f : SphereMap} (hf : ContinuousOn f (closure half)) (h0 : f (pt 0) = pt 0)
    {a : Stage} (ha : a ∈ N10_6Fin.ES (N4_6ClosedHit.closedHit (closure half ∩ f ⁻¹' farSet R))) :
    cut R (a.path.map f) = (a.segment (cT (closure half ∩ f ⁻¹' farSet R) a)).map f := by
  obtain ⟨g1, -, g3⟩ := seen_far hR hf h0
  rw [seg_through g1 ha]
  exact map_through (N4_1.trace_path_subset (N10_6Fin.Gd.gst ha.1).1) hf g1 g3

/-- Means over the paths are means over the stages. -/
theorem lint_path (hk : 0 < k) {v : Word} (hv : v.ordered) {R : ℝ} {f : SphereMap}
    (hf : ContinuousOn f (closure half)) {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Y, g (cut R (Y.map f)) ∂chordal k v = ∫⁻ a, g (cut R (a.path.map f)) ∂stageLaw k v ∧
      AEMeasurable (fun a : Stage => g (cut R (a.path.map f))) (stageLaw k v) := by
  have h1 : AEMeasurable (fun Y : Curve => g (cut R (Y.map f))) (chordal k v) :=
    (hg.comp (measurable_cut R)).comp_aemeasurable (N17_2Chart.aemeasurable_map compactH hf (N3_2.ae_trace hk hv))
  have hp := PathMeasurable.aemeasurable_path hk hv
  have h2 : chordal k v = (stageLaw k v).map Stage.path := rfl
  rw [h2] at h1 ⊢
  exact ⟨lintegral_map' h1 hp, h1.comp_aemeasurable hp⟩

theorem mE_flk (d : Side) (a : Stage) (T : ℝ≥0) : mE d 0 a T = flk d a T := by
  cases d
  · show -InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) (-0) T -
      a.toDrive.realDriver T = _
    rw [neg_zero]; rfl
  · rfl

/-- The chart after the exit of the first line fixes the origin. -/
theorem cA_facts {R : ℝ} {a : Stage} (ha : Ok₁ s w R a) :
    N7_3Fin.Pre (cA s R a) ∧ cA s R a (pt 0) = pt 0 := by
  refine ⟨pre_comp ha.1.chart (N7_3Fin.Emb.aff one_pos _), ?_⟩
  show a.zipChart _ (aff 1 (eA s R a) (pt 0)) = _
  rw [← realPt_zero, aff_realPt, mul_zero, zero_add]
  exact ha.1.val (by simp)

theorem yC_zero {b : Stage} {T : ℝ≥0} {v : Word} (hb : Slt s.opp v b T) :
    N7_3Fin.Pre (yC s 0 b T) ∧ yC s 0 b T (pt 0) = pt 0 := by
  refine ⟨hb.yPre s 0, ?_⟩
  show aff 1 0 (b.zipChart T (aff 1 (-yE s 0 b T) (pt 0))) = _
  rw [aff_zero', id_eq, ← realPt_zero, aff_realPt, mul_zero, zero_add]
  have h1 := hb.val (e := 0) (by simp)
  have h2 : -yE s 0 b T = mE s.opp 0 b T := by
    rw [show mE s.opp 0 b T = mE s.opp (-0) b T by rw [neg_zero], ← yE_eq', neg_neg]
  rw [h2]; exact h1

/-- **The law of the cut lines, the first line first.** -/
theorem law_A (hk : ordinary k) {R : ℝ} (hR : 0 < R) (hA : OkA k s w R) {G : Curve × Curve → ℝ≥0∞}
    (hG : Measurable G) :
    lawA k s w R G = ∫⁻ a, ∫⁻ b, G (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a))
      ∂stageLaw k w ∧
    ∀ᵐ a ∂stageLaw k w, AEMeasurable (fun b => G (sgA R a, alA s R a b))
      (stageLaw k (oword k s (wA k w R a) (eA s R a))) := by
  have key : ∀ᵐ a ∂stageLaw k w,
      ∫⁻ Y, G (cut R a.path, cut R (Y.map (a.zipChart (exT R a) ∘ aff 1 (flk s a (exT R a)))))
        ∂chordal k (sw k s (hh k s) w a (exT R a)) =
      ∫⁻ b, G (sgA R a, alA s R a b) ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) ∧
      AEMeasurable (fun b => G (sgA R a, alA s R a b)) (stageLaw k (oword k s (wA k w R a) (eA s R a))) := by
    filter_upwards [hA.cl₁, hA.ok₁, hA.cl₂] with a h1 h2 h3
    obtain ⟨c1, c2⟩ := cA_facts h2
    have e1 : cut R a.path = sgA R a := (seg_through (isClosed_farSet R) h1.1).symm
    have e2 : eA s R a = flk s a (exT R a) := mE_flk s a _
    have e3 : oword k s (wA k w R a) (eA s R a) = sw k s (hh k s) w a (exT R a) := by
      rw [oword_eq, e2]
      unfold wA mW sw
      rw [(can_facts hk.1 h2.1.rord).2.2.1]
      rfl
    have e4 : a.zipChart (exT R a) ∘ aff 1 (flk s a (exT R a)) = cA s R a := by rw [← e2]; rfl
    rw [e1, ← e3, e4]
    have hvo : (oword k s (wA k w R a) (eA s R a)).ordered := N5_2.word_ordered _ _ _ _
    obtain ⟨d1, d2⟩ := lint_path hk.1 hvo (R := R) c1.cont (g := fun y => G (sgA R a, y))
      (hG.comp measurable_prodMk_left)
    have h4 : (fun b : Stage => G (sgA R a, cut R (b.path.map (cA s R a))))
        =ᵐ[stageLaw k (oword k s (wA k w R a) (eA s R a))] fun b => G (sgA R a, alA s R a b) := by
      filter_upwards [h3] with b hb
      rw [cut_img hR c1.cont c2 hb.1]; rfl
    exact ⟨d1.trans (lintegral_congr_ae h4), d2.congr h4⟩
  exact ⟨lintegral_congr_ae (key.mono fun a ha => ha.1), key.mono fun a ha => ha.2⟩

/-- **The law of the cut lines, the second line first.** -/
theorem law_B (hk : ordinary k) {R : ℝ} (hR : 0 < R) (hB : OkB k s w R) {G : Curve × Curve → ℝ≥0∞}
    (hG : Measurable G) :
    lawB k s w R G = ∫⁻ b, ∫⁻ a, G (sgB s R b a, sgA R b) ∂stageLaw k (yW k s w 0 b (cT (farSet R) b))
      ∂stageLaw k (oword k s w 0) := by
  refine lintegral_congr_ae ?_
  filter_upwards [hB.cl₁, hB.ok₁, hB.cl₂] with b h1 h2 h3
  obtain ⟨c1, c2⟩ := yC_zero h2.1
  have e1 : cut R b.path = sgA R b := (seg_through (isClosed_farSet R) h1.1).symm
  have e2 : -yE s 0 b (exT R b) = flk s.opp b (exT R b) := by
    rw [← mE_flk, show mE s.opp 0 b (exT R b) = mE s.opp (-0) b (exT R b) by rw [neg_zero], ← yE_eq', neg_neg]
  have e3 : yW k s w 0 b (exT R b) = sw k s.opp (-hh k s) (oword k s w 0) b (exT R b) := by
    unfold yW; rw [e2]; rfl
  have e4 : b.zipChart (exT R b) ∘ aff 1 (flk s.opp b (exT R b)) = yC s 0 b (exT R b) := by
    unfold yC; rw [e2, aff_zero']; rfl
  rw [e1, ← e3, e4]
  have hvo : (yW k s w 0 b (exT R b)).ordered := wdOf_ordered _ _ _
  obtain ⟨d1, -⟩ := lint_path hk.1 hvo (R := R) (f := yC s 0 b (exT R b)) c1.cont (g := fun y => G (y, sgA R b))
    (hG.comp measurable_prodMk_right)
  refine d1.trans (lintegral_congr_ae ?_)
  filter_upwards [h3] with a ha
  have := cut_img hR c1.cont c2 ha.1
  show G (cut R (a.path.map (yC s 0 b (exT R b))), sgA R b) = _
  rw [show cut R (a.path.map (yC s 0 b (exT R b))) = sgB s R b a from this]

end IGBlueprint.Lib.N7_4Fin
