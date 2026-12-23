import IGBlueprint.Lib.N7_4FinBQ

/-!
# Node 7.4: the two lines, read from the cuts in the two orders

`sum_A`: the mean of a function of the pair is the mean of `GA` over the cuts, the first line first. `sum_B`: the
same for the kernel of the other order and `GB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet pt_mem_farSet)

variable {k : ℝ} {s : Side} {w : Word}

/-- The image of a piece continued by a rest. -/
theorem join_img {P z : Curve} {f g : SphereMap} (hP : P.trace ⊆ closure half) (hz : z.trace ⊆ closure half)
    (hf : ContinuousOn f (closure half)) (hm : MapsTo f (closure half) (closure half))
    (hg : ContinuousOn g (closure half)) (hj : P.finish = f z.start) :
    (P.join (z.map f)).trace ⊆ closure half ∧ (P.join (z.map f)).map g = (P.map g).join (z.map (g ∘ f)) := by
  obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts hz hf
  have hj' : P.finish = (z.map f).start := hj.trans m1.symm
  have ht : (z.map f).trace ⊆ closure half := by rw [m3]; exact (image_mono hz).trans hm.image_subset
  refine ⟨?_, ?_⟩
  · rw [N7_3Fin.trace_join hj']; exact union_subset hP ht
  · rw [N8_2Fin.map_join' hj' hP ht hg, N17_2Chart.map_map compactH compactH hz hf hm hg]

theorem img_sub {z : Curve} {f : SphereMap} (hz : z.trace ⊆ closure half) (hf : ContinuousOn f (closure half))
    (hm : MapsTo f (closure half) (closure half)) : (z.map f).trace ⊆ closure half := by
  rw [(N7_3Fin.map_facts hz hf).2.2]; exact (image_mono hz).trans hm.image_subset

theorem maps_cl {f : SphereMap} (hf : N7_3Fin.Pre f) : MapsTo f (closure half) (closure half) := fun _ hp =>
  closure_mono hf.up.image_subset (hf.cont.image_closure ⟨_, hp, rfl⟩)

theorem Slt.yPre {d : Side} {v : Word} {b : Stage} {T : ℝ≥0} (h : Slt d v b T) (s : Side) (e : ℝ) :
    N7_3Fin.Pre (yC s e b T) := by
  have h1 := pre_comp h.chart (N7_3Fin.Emb.aff one_pos (-yE s e b T))
  exact pre_pre (N7_3Fin.Emb.aff one_pos e).pre h1 (maps_cl h1)

/-- The chart after the cut of the second line sends its launch point to the end of the piece. -/
theorem yC_start {v : Word} {b : Stage} {T : ℝ≥0} {e : ℝ} (h : Slt s.opp v b T) :
    ((b.segment T).map (aff 1 e)).finish = yC s e b T (realPt (yE s e b T)) := by
  have hG := h.geo
  rw [(N7_3Fin.map_facts hG.sub (N7_3Fin.Emb.aff one_pos e).cont).2.1]
  show _ = aff 1 e (b.zipChart T (aff 1 (-yE s e b T) (realPt (yE s e b T))))
  rw [aff_realPt, one_mul, add_neg_cancel, realPt_zero, hG.tip]

/-- **The pair, read from the cuts, the first line first.** -/
theorem sum_A (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hA : OkA k s w R) {J : Measure (Curve × Curve)} [IsFiniteMeasure J] (hJ : FstLaw k s w 0 J)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ z ∂J =
      ∫⁻ a, ∫⁻ b, GA k s w R Ψ a b ∂stageLaw k (oword k s (wA k w R a) (eA s R a)) ∂stageLaw k w := by
  rw [m_cut hk h41 (by simp) h (isClosed_farSet R) (zero_not_far hR) hA.cl₁ hJ hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [hA.ok₁, hA.st₁, hA.fcl, hA.cl₂, hA.ok₂] with a h1 h2 h3 h4 h5
  have hz := h1.1.chart
  obtain ⟨m, hm, hmc⟩ := exists_mmap hz.cont
  set T := cT (farSet R) a with hT
  obtain ⟨J₂, hJ₂⟩ := ext_kernelF hk h2.1.le h2.2
  have hwo : (wA k w R a).ordered := h2.2.rdy.1
  have hΦ : Measurable fun z : Curve × Curve => Ψ ((sgA R a).join (m z.1), m z.2) :=
    hΨ.comp ((CurveMeas.measurable_join.comp (measurable_const.prodMk (hm.comp measurable_fst))).prodMk
      (hm.comp measurable_snd))
  calc ∫⁻ z, Ψ ((a.segment T).join (z.1.map (a.zipChart T)), z.2.map (a.zipChart T))
        ∂Jw k s (mW k w a T) (mE s 0 a T)
      = ∫⁻ z, Ψ ((sgA R a).join (m z.1), m z.2) ∂Jw k s (wA k w R a) (eA s R a) := by
        refine lintegral_congr_ae ?_
        filter_upwards [jw_paths hk.1 hwo (eA s R a)] with z hz
        rw [hmc _ hz.1.1, hmc _ hz.2.1]; rfl
    _ = _ := by
        rw [jw_ext hk h41 h2.1 h2.2 hJ₂ hΦ, y_cut hk h41 h2.1.le h2.2 h3.1 h3.2 h4 hJ₂ hΦ]
        refine lintegral_congr_ae ?_
        filter_upwards [h5] with b h6
        have hy := h6.1.yPre s (eA s R a)
        have hyo : (yW k s (wA k w R a) (eA s R a) b (TA s R a b)).ordered := wdOf_ordered _ _ _
        have hG := h6.1.geo
        have haf := N7_3Fin.Emb.aff one_pos (eA s R a)
        refine lintegral_congr_ae ?_
        filter_upwards [jw_paths hk.1 hyo (yE s (eA s R a) b (TA s R a b))] with z hzz
        obtain ⟨⟨z1, -⟩, z2, z3⟩ := hzz
        have hP : ((b.segment (TA s R a b)).map (aff 1 (eA s R a))).trace ⊆ closure half :=
          img_sub hG.sub haf.cont haf.maps
        obtain ⟨g1, g2⟩ := join_img hP z2 hy.cont (maps_cl hy) hz.cont (by rw [z3]; exact yC_start h6.1)
        have g3 := hmc _ (img_sub z1 hy.cont (maps_cl hy))
        have g4 := hmc _ g1
        have e1 : m (z.1.map (yC s (eA s R a) b (TA s R a b))) = z.1.map (chA s R a b) := by
          rw [g3, N17_2Chart.map_map compactH compactH z1 hy.cont (maps_cl hy) hz.cont]; rfl
        have e2 : m (((b.segment (TA s R a b)).map (aff 1 (eA s R a))).join
            (z.2.map (yC s (eA s R a) b (TA s R a b)))) = (alA s R a b).join (z.2.map (chA s R a b)) := by
          rw [g4, g2, N17_2Chart.map_map compactH compactH hG.sub haf.cont haf.maps hz.cont]; rfl
        show Ψ ((sgA R a).join (m (z.1.map (yC s (eA s R a) b (TA s R a b)))),
          m (((b.segment (TA s R a b)).map (aff 1 (eA s R a))).join (z.2.map (yC s (eA s R a) b (TA s R a b))))) = _
        rw [e1, e2]

/-- **The pair, read from the cuts, the second line first.** -/
theorem sum_B (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hB : OkB k s w R) {J₂ : Curve → Measure Curve} (hJ : ExtF k s w 0 J₂)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ Y, ∫⁻ c, Ψ (c, Y) ∂J₂ Y ∂chordal k (oword k s w 0) =
      ∫⁻ b, ∫⁻ a, GB k s w R Ψ b a ∂stageLaw k (yW k s w 0 b (cT (farSet R) b)) ∂stageLaw k (oword k s w 0) := by
  have h0 := y_cut hk h41 (by simp) h (isClosed_farSet R) (zero_not_far hR) hB.cl₁ hJ hΨ
  simp only [aff_zero', N1_1.map_id] at h0
  rw [h0]
  refine lintegral_congr_ae ?_
  filter_upwards [hB.ok₁, hB.st₁, hB.fcl, hB.cl₂, hB.ok₂] with b h1 h2 h3 h4 h5
  have hy := h1.1.yPre s 0
  obtain ⟨m, hm, hmc⟩ := exists_mmap hy.cont
  set T := cT (farSet R) b with hT
  have hP := pair_law hk h41 h2.2.rdy h2.2.can h2.1 h2.2.out h2.2.low
  have hfin : IsFiniteMeasure (Jw k s (yW k s w 0 b T) (yE s 0 b T)) := hP.fin
  have hΦ : Measurable fun z : Curve × Curve => Ψ (m z.1, (sgA R b).join (m z.2)) :=
    hΨ.comp ((hm.comp measurable_fst).prodMk
      (CurveMeas.measurable_join.comp (measurable_const.prodMk (hm.comp measurable_snd))))
  calc ∫⁻ z, Ψ (z.1.map (yC s 0 b T), (b.segment T).join (z.2.map (yC s 0 b T)))
        ∂Jw k s (yW k s w 0 b T) (yE s 0 b T)
      = ∫⁻ z, Ψ (m z.1, (sgA R b).join (m z.2)) ∂Jw k s (yW k s w 0 b T) (yE s 0 b T) := by
        refine lintegral_congr_ae ?_
        filter_upwards [jw_paths hk.1 h2.2.rdy.1 (yE s 0 b T)] with z hz
        rw [hmc _ hz.1.1, hmc _ hz.2.1]; rfl
    _ = _ := by
        rw [m_cut hk h41 h2.1.le h2.2 h3.1 h3.2 h4 hP.fst hΦ]
        refine lintegral_congr_ae ?_
        filter_upwards [h5] with a h6
        have hz := h6.1.chart
        have hG := h6.1.geo
        have hmo : (mW k (yW k s w 0 b T) a (cT (fB s R b) a)).ordered := N5_2.word_ordered _ _ _ _
        refine lintegral_congr_ae ?_
        filter_upwards [jw_paths hk.1 hmo (mE s (yE s 0 b T) a (cT (fB s R b) a))] with z hzz
        obtain ⟨⟨z1, z3⟩, z2, -⟩ := hzz
        obtain ⟨g1, g2⟩ := join_img hG.sub z1 hz.cont (maps_cl hz) hy.cont (by rw [z3]; exact hG.tip.symm)
        have e1 := (hmc _ g1).trans g2
        have e2 : m (z.2.map (a.zipChart (cT (fB s R b) a))) =
            z.2.map (yC s 0 b T ∘ a.zipChart (cT (fB s R b) a)) := by
          rw [hmc _ (img_sub z2 hz.cont (maps_cl hz)),
            N17_2Chart.map_map compactH compactH z2 hz.cont (maps_cl hz) hy.cont]
        beta_reduce
        rw [e1, e2]; rfl

end IGBlueprint.Lib.N7_4Fin
