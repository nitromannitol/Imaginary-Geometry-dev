import IGBlueprint.Lib.N6_4FinMove
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N5_4FinTrace

/-!
# Node 6.4: the restarted laws correspond under an inclusion

* `Fine w a`: a good stage whose force points are the images of their seeds; almost every stage of a
  legal word is fine (`ae_fine`);
* **`restart_eq`**: if a stage of `wa` lands beyond the gap and a stage of `wb` has the image segment,
  then the law of the remaining path of the second is the image of the law of the remaining path of the
  first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

/-- Good stages whose force points are the images of their seeds under the driver. -/
structure Fine (w : Word) (a : Stage) : Prop where
  good : a ∈ GoodSt
  right : ∀ (j) (t : ℝ≥0), a.toDrive.right w j t = rightImg a.toDrive.realDriver (w.xR j) t
  left : ∀ (i) (t : ℝ≥0),
    a.toDrive.left w i t = -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) t

theorem eq_of_rat {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : ∀ q : ℚ, 0 ≤ (q : ℝ) → f q = g q) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  obtain ⟨u, -, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  have h0 : ∀ n, ((u n : ℚ) : ℝ) ∈ Ici (0 : ℝ) := fun n => ht.trans (hu n).le
  have hl : Tendsto (fun n => ((u n : ℚ) : ℝ)) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall h0⟩
  refine tendsto_nhds_unique ((hf t ht).tendsto.comp hl) (((hg t ht).tendsto.comp hl).congr ?_)
  exact fun n => (h (u n) (h0 n)).symm

theorem fine_of (w : Word) {a : Stage} (ha : a ∈ GoodSt) (hm : a ∈ wordM w) : Fine w a := by
  have hW := continuous_realDriver ha
  have hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      (∀ j, a.toDrive.right w j (q : ℝ).toNNReal = rightImg a.toDrive.realDriver (w.xR j) q) ∧
      ∀ i, a.toDrive.left w i (q : ℝ).toNNReal =
        -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) q := by
    intro q hq
    have h := hm q
    rw [Theorem14.GW2Bh.imgStateRead_eq _ _ ha.2.2.1.1.continuousOn] at h
    unfold imgSt Theorem14.GW2Sdg.imgState at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hL, hR⟩ := h
    have he : EqOn (frozenDrive a.W ((q : ℝ).toNNReal : ℝ)) a.toDrive.realDriver
        (Icc (0 : ℝ) ((q : ℝ).toNNReal : ℝ)) := fun r hr => frozenDrive_eq hr
    refine ⟨fun j => ?_, fun i => ?_⟩
    · rw [congrFun hR j]
      have := Sec7.Lemma71B.rightImg_congr hW (NNReal.coe_nonneg _) he (w.xR j)
      rw [this, Real.coe_toNNReal _ hq]
    · rw [congrFun hL i]
      have := Sec7.Lemma71B.rightImg_congr (w := fun s => -frozenDrive a.W ((q : ℝ).toNNReal : ℝ) s)
        hW.neg (NNReal.coe_nonneg _) (fun r hr => congrArg Neg.neg (he hr)) (-w.xL i)
      rw [this, Real.coe_toNNReal _ hq]
      rfl
  refine ⟨ha, fun j t => ?_, fun i t => ?_⟩
  · have h := eq_of_rat (f := fun s : ℝ => a.toDrive.right w j s.toNNReal)
      (g := fun s => rightImg a.toDrive.realDriver (w.xR j) s)
      (((ha.2.2.1.2 .right j.val).comp continuous_real_toNNReal).continuousOn)
      (continuousOn_rightImg hW _) (fun q hq => (hrat q hq).1 j) t.coe_nonneg
    simpa using h
  · have h := eq_of_rat (f := fun s : ℝ => a.toDrive.left w i s.toNNReal)
      (g := fun s => -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s)
      (((ha.2.2.1.2 .left i.val).comp continuous_real_toNNReal).continuousOn)
      (continuousOn_rightImg hW.neg _).neg (fun q hq => (hrat q hq).2 i) t.coe_nonneg
    simpa using h

/-- **Almost every stage of a legal word is fine.** -/
theorem ae_fine {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) : ∀ᵐ a ∂stageLaw k w, Fine w a := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N6_3.life_eq_top_of_legal hw hrun
  have hM : ∀ᵐ a ∂stageLaw k w, a ∈ goodM := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ goodM) hXm.aemeasurable measurableSet_goodM]
    filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
    exact mem_goodM ⟨h1.2, h2, ⟨h1.1.1, h1.1.2.1⟩, hp.1⟩
  have hWm : ∀ᵐ a ∂stageLaw k w, a ∈ wordM w := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ wordM w) hXm.aemeasurable
      (measurableSet_wordM w)]
    filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
    intro q
    set t : ℝ≥0 := (q : ℝ).toNNReal
    have hζ : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ Stage.toDrive ∘ X) ω := by
      show ENNReal.ofReal (t : ℝ) < (X ω).life
      rw [h2]
      exact ENNReal.ofReal_lt_top
    have hWc : ContinuousOn (X ω).W (Iic t) := h1.1.1.continuousOn
    rw [Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
    unfold imgSt Theorem14.GW2Sdg.imgState
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · exact Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hζ le_rfl i
    · exact Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hζ le_rfl j
  filter_upwards [hM, hWm] with a h1 h2
  exact fine_of w (goodM_sub h1) h2

/-! ### The word of a fine stage -/

/-- The centered image of a force point on the right. -/
def posR (W : ℝ → ℝ) (t x : ℝ) : ℝ := rightImg W x t - W t

theorem realDriver_coe (a : Stage) (t : ℝ≥0) : a.toDrive.realDriver t = a.W t := by
  simp [Drive.realDriver]

theorem reword_left {w : Word} {a : Stage} (h : Fine w a) (t : ℝ≥0) :
    (a.reword w t).left = w.left.map fun p => (posL a.toDrive.realDriver t p.1, p.2) := by
  refine List.ext_getElem (by simp [Stage.reword]) fun i h1 h2 => ?_
  have hi : i < w.left.length := by simpa using h2
  have hv : a.toDrive.left w ⟨i, hi⟩ t - a.W t = posL a.toDrive.realDriver t (w.xL ⟨i, hi⟩) := by
    rw [h.left ⟨i, hi⟩ t]
    unfold posL
    rw [realDriver_coe]
  simp only [Stage.reword, List.getElem_ofFn, List.getElem_map]
  exact Prod.ext hv rfl

theorem reword_right {w : Word} {a : Stage} (h : Fine w a) (t : ℝ≥0) :
    (a.reword w t).right = w.right.map fun p => (posR a.toDrive.realDriver t p.1, p.2) := by
  refine List.ext_getElem (by simp [Stage.reword]) fun i h1 h2 => ?_
  have hi : i < w.right.length := by simpa using h2
  have hv : a.toDrive.right w ⟨i, hi⟩ t - a.W t = posR a.toDrive.realDriver t (w.xR ⟨i, hi⟩) := by
    rw [h.right ⟨i, hi⟩ t]
    unfold posR
    rw [realDriver_coe]
  simp only [Stage.reword, List.getElem_ofFn, List.getElem_map]
  exact Prod.ext hv rfl

theorem reword_ordered {w : Word} (hw : w.ordered) {a : Stage} (h : Fine w a) (t : ℝ≥0) :
    (a.reword w t).ordered := by
  have hW := continuous_realDriver h.good
  have hN : Continuous fun s => -a.toDrive.realDriver s := hW.neg
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
  · rw [N15_1M.xL_rw, N15_1M.xL_rw, h.left, h.left]
    have := rightImg_mono_index hN t.coe_nonneg
      (neg_le_neg (h1 (show Fin.cast N15_1M.length_left_rw i ≤ Fin.cast N15_1M.length_left_rw j
        from hij)))
    linarith
  · rw [N15_1M.xL_rw, h.left]
    have := le_rightImg hN (-w.xL (Fin.cast N15_1M.length_left_rw i)) t.coe_nonneg
    rw [realDriver_coe] at this
    linarith
  · rw [N15_1M.xR_rw, N15_1M.xR_rw, h.right, h.right]
    have := rightImg_mono_index hW t.coe_nonneg 
      (h3 (show Fin.cast N15_1M.length_right_rw i ≤ Fin.cast N15_1M.length_right_rw j from hij))
    linarith
  · rw [N15_1M.xR_rw, h.right]
    have := le_rightImg hW (w.xR (Fin.cast N15_1M.length_right_rw j)) t.coe_nonneg
    rw [realDriver_coe] at this
    linarith

/-! ### The cut of a good stage -/

theorem cut_of {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    Cut a.toDrive.realDriver t (a.η '' Icc 0 t) (a.zipChart t) := by
  have hW := continuous_realDriver ha
  have hlt : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life := fun u => by rw [ha.2.1]; exact ENNReal.coe_lt_top
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  obtain ⟨h1, -, h3, -⟩ := N4_6PostPhys.zipChart_geom ha.1 ha.2.2.1.1 ha.2.2.2 ht (hlt t)
  refine ⟨hW, realDriver_zero ha, ht, isCompact_Icc.image hη, ?_, ha.1.1.2.2 t (hlt t), h1, h3, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact ha.1.2.1 u (hlt u).le
  · rintro x ⟨u, hu, hx⟩ ⟨v, hv⟩
    exact N5_4Fin.eta_ne_of_alive ha.1 ha.2.2.1.1 ha.2.2.2 (hlt u)
      ⟨v, QuantumZipper.isForwardSol_restrict hv u.coe_nonneg (NNReal.coe_le_coe.2 hu.2)⟩ hx

theorem lands_of {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : 0 < x)
    (htx : a.η t = x) (hmin : ∀ u < t, a.η u ≠ x) : Lands a.toDrive.realDriver t x := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have hT : IsLoewnerTraceLT a.toDrive.realDriver ((t : ℝ) + 1) fun s => a.η s.toNNReal := by
    refine ⟨?_, (hη.comp continuous_real_toNNReal).continuousOn, fun s hs _ => ?_⟩
    · show a.η (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact ha.1.1.1
    · have h1 := hull_eq_fillH ha s.toNNReal
      rw [Real.coe_toNNReal s hs] at h1
      rw [h1, N2_8.image_real_Icc a.η hs]
  exact ⟨hx, fun z => Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt (continuous_realDriver ha)
    (realDriver_zero ha) hT (NNReal.coe_pos.2 ht) (lt_add_one _) hx (by simpa using htx)
    (fun r hr h => hmin r.toNNReal ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2) h) z⟩

theorem finish_segment {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    (a.segment t).finish = pt (a.η t) := by
  obtain ⟨U, -, h⟩ := zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  rw [← h.2.1]
  exact (N4_6PostPhys.zipChart_geom ha.1 ha.2.2.1.1 ha.2.2.2 ht
    (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).2.2.2

/-- A stage whose segment lands for the first time on the closed far part at its end. -/
structure Stops (a : Stage) (t : ℝ≥0) (j : ℝ) : Prop where
  pos : 0 < t
  real : ∃ x : ℝ, j ≤ x ∧ a.η t = x
  first : ∀ u < t, pt (a.η u) ∉ far j

variable {F : SphereMap} {a b j j' β k : ℝ} {l : Marks}

/-- **The two stopped stages form a moved pair.** -/
theorem moved_of (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half)
    {c d : Stage} (hc : c ∈ GoodSt) (hd : d ∈ GoodSt) {t s : ℝ≥0} (h1 : Stops c t j)
    (h2 : Stops d s j') (hseg : d.segment s = (c.segment t).map F)
    (hmiss : ∀ y ∈ Icc a b, realPt y ∉ (c.segment t).trace) :
    ∃ x, Moved F a b x c.toDrive.realDriver t (c.η '' Icc 0 t) (c.zipChart t)
      d.toDrive.realDriver s (d.η '' Icc 0 s) (d.zipChart s) := by
  obtain ⟨x, hjx, hx⟩ := h1.real
  have htr := trace_segment hc h1.pos
  have hth : (c.segment t).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
    exact N4_5.pt_mem_closure_half (hc.1.2.1 u (by rw [hc.2.1]; exact le_top))
  have hmem : ∀ u ≤ t, pt (c.η u) ∈ (c.segment t).trace := fun u hu => by
    rw [htr]
    exact ⟨_, ⟨u, ⟨zero_le, hu⟩, rfl⟩, rfl⟩
  have hxb : b < x := by
    by_contra h
    refine hmiss x ⟨hj.1.le.trans hjx, not_lt.1 h⟩ ?_
    have := hmem t le_rfl
    rwa [hx] at this
  have hxi : x ∉ Icc a b := fun h => absurd h.2 (not_le.2 hxb)
  have hj0 := gap_pos I hj'
  have hfin : d.η s = (rl F x : ℝ) := by
    have h3 := finish_segment hd h2.pos
    rw [hseg, finish_map_on hth I.cont, finish_segment hc h1.pos, hx] at h3
    exact OnePoint.coe_injective (h3.symm.trans (rl_spec I hxi))
  have hgt : j' < rl F x := rl_gt I hj' hxb
  refine ⟨x, I, cut_of hc h1.pos, cut_of hd h2.pos,
    lands_of hc h1.pos (I.apos.trans (I.ab.trans hxb)) hx fun u hu h => ?_,
    lands_of hd h2.pos (hj0.trans hgt) hfin fun u hu h => ?_, hxb, ?_, fun y hy h => ?_⟩
  · refine h1.first u hu ?_
    rw [h]
    exact real_far.2 hjx
  · refine h2.first u hu ?_
    rw [h]
    exact real_far.2 hgt.le
  · rw [← trace_segment hd h2.pos, ← htr, hseg, trace_map_on cpt_half hth I.cont]
  · refine hmiss y hy ?_
    rw [htr]
    exact ⟨_, h, rfl⟩

/-- **The laws of the remaining paths correspond.** -/
theorem restart_eq (hk : 0 < k) (I : Incl F a b) (hl : LeftList l)
    (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) {c d : Stage}
    (hc : Fine (wa l β a b) c) (hd : Fine (wb F l β) d) {t s : ℝ≥0} (h1 : Stops c t j)
    (h2 : Stops d s j') (hseg : d.segment s = (c.segment t).map F)
    (hmiss : ∀ y ∈ Icc a b, realPt y ∉ (c.segment t).trace) :
    (chordal k (d.reword (wb F l β) s)).map (fun x => x.map (d.zipChart s)) =
      ((chordal k (c.reword (wa l β a b) t)).map (fun x => x.map (c.zipChart t))).map
        fun x => x.map F := by
  obtain ⟨x, M⟩ := moved_of I hj hj' hc.good hd.good h1 h2 hseg hmiss
  obtain ⟨r, hr, he⟩ := M.exists_dil
  have oa : (wa l β a b).ordered := ordered_wa hl I.apos I.ab
  have ob : (wb F l β).ordered := ordered_wb I hl
  have oa' := reword_ordered oa hc t
  have ob' := reword_ordered ob hd s
  have hlist : (d.reword (wb F l β) s).left = (N61_1.wdil r (c.reword (wa l β a b) t)).left := by
    rw [reword_left hd]
    show _ = (c.reword (wa l β a b) t).left.map fun p => (r * p.1, p.2)
    rw [reword_left hc]
    show (l.map _).map _ = (l.map _).map _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    show (_, _) = (_, _)
    rw [M.posL_eq hr he (hl.2 p hp)]
  have hR : (d.reword (wb F l β) s).right = [(0, β)] := by
    rw [reword_right hd]
    show [((posR _ _ 0 : ℝ), β)] = _
    rw [posR, (M.land'.2 0).2 M.land'.1.le, sub_self]
  have hRa : (c.reword (wa l β a b) t).right = [(0, β), (0, -β), (0, β)] := by
    rw [reword_right hc]
    show [((posR _ _ 0 : ℝ), β), ((posR _ _ a : ℝ), -β), ((posR _ _ b : ℝ), β)] = _
    rw [posR, posR, posR, (M.land.2 0).2 M.land.1.le, (M.land.2 a).2 (I.ab.trans M.beyond).le,
      (M.land.2 b).2 M.beyond.le, sub_self]
  have hlaw : chordal k (d.reword (wb F l β) s) =
      (chordal k (c.reword (wa l β a b) t)).map fun A => A.map (dilation r) := by
    rw [← N61_1.chordal_wdil' hk oa' hr]
    refine N14_1.chordal_eq_of_cum hk ob' (N61_1.ordered_wdil hr oa') fun σ ρ hρ => ?_
    rw [cum_cl, cum_cl]
    cases σ
    · show cl (d.reword (wb F l β) s).left ρ = cl (N61_1.wdil r (c.reword (wa l β a b) t)).left ρ
      rw [hlist]
    · show cl (d.reword (wb F l β) s).right ρ =
        cl ((c.reword (wa l β a b) t).right.map fun p => (r * p.1, p.2)) ρ
      rw [hR, hRa]
      simp [cl, hρ]
  have htc := N3_2.ae_trace hk oa'
  have m1 := N14_1.aemeasurable_map_chordal hk oa' (N17_2Chart.dilation_eq r ▸
    (N17_2Chart.continuous_aff hr 0).continuousOn)
  have hdm : MapsTo (dilation r) (closure half) (closure half) := by
    rw [N17_2Chart.dilation_eq]
    exact N17_2Chart.mapsTo_aff hr 0
  have m2 := N14_1.aemeasurable_map_chordal hk ob' M.two.chart
  have m3 := N14_1.aemeasurable_map_chordal hk oa' M.one.chart
  have m4 : AEMeasurable (fun x : Curve => x.map F)
      ((chordal k (c.reword (wa l β a b) t)).map fun x => x.map (c.zipChart t)) := by
    refine N17_2Chart.aemeasurable_map cpt_half I.cont ?_
    refine (ae_map_iff m3 (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [htc] with x hx
    rw [trace_map_on cpt_half hx M.one.chart]
    rintro _ ⟨p, hp, rfl⟩
    exact Moved.chart_mapsCl M.one (hx hp)
  rw [hlaw] at m2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m2 m1, AEMeasurable.map_map_of_aemeasurable m4 m3]
  refine Measure.map_congr ?_
  filter_upwards [htc] with x hx
  show (x.map (dilation r)).map (d.zipChart s) = (x.map (c.zipChart t)).map F
  rw [N17_2Chart.map_map cpt_half cpt_half hx (N17_2Chart.dilation_eq r ▸
      (N17_2Chart.continuous_aff hr 0).continuousOn) hdm M.two.chart,
    N17_2Chart.map_map cpt_half cpt_half hx M.one.chart (Moved.chart_mapsCl M.one) I.cont]
  exact N17_2Chart.map_congr hx he

end IGBlueprint.Lib.N6_4Fin
