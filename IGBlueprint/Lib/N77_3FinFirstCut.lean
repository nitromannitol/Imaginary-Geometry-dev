import IGBlueprint.Lib.N6_4FinRestart
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N13_1FinInt
import IGBlueprint.Lib.N5_3FinArms

/-!
# Node 77.3, first clause: the restart of a chord at an interior point

`tip_cum`: the word of a stage at a time when the tip is in the open half-plane has no weight at the origin.
`restart_ex`: positivity through the restart of the chord of a legal word at the first visit of a closed set, if this
visit is in the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6TipClass
open IGBlueprint.Lib.N6_4Fin (Fine ae_fine finish_segment)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid ft_mem rep_ft)
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE.Restart.FlowStopIdentLL (real_tip_of_rightImg_eq)
open InteractingSLE.Theorem14

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **No weight at the origin**, when the tip is in the open half-plane. -/
theorem tip_cum {w : Word} {a : Stage} (h : Fine w a) {t : ℝ≥0} (him : 0 < (a.η t).im) (s : Side) :
    (a.reword w t).cum s 0 = 0 := by
  have ha := h.good
  set U := a.toDrive.realDriver with hU
  have hUc : Continuous U := continuous_realDriver ha
  have hU0 : U 0 = 0 := realDriver_zero ha
  have hUt : U t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have hT : (t : ℝ) < (t : ℝ) + 1 := lt_add_one _
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have hη : IsLoewnerTraceLT U ((t : ℝ) + 1) fun s => a.η s.toNNReal := by
    refine ⟨?_, (hηc.comp continuous_real_toNNReal).continuousOn, fun s hs _ => ?_⟩
    · show a.η (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact ha.1.1.1
    · have h1 := hull_eq_fillH ha s.toNNReal
      rw [Real.coe_toNNReal s hs] at h1
      rw [h1, N2_8.image_real_Icc a.η hs]
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have hB := hη.hasBdryLimits hUc hU0 t.coe_nonneg hT
  have htip : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv U t) 0 = a.η t := by
    simpa only [Real.toNNReal_coe] using hη.extendFrom_zero hUc hU0 t.coe_nonneg hT
  have hB' := hη'.hasBdryLimits hUc.neg (by simp [hU0]) t.coe_nonneg hT
  have htip' : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (-U) t) 0 = LP.reflectC (a.η t) := by
    simpa only [Real.toNNReal_coe] using hη'.extendFrom_zero hUc.neg (by simp [hU0]) t.coe_nonneg hT
  cases s
  · rw [cum_left_open]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => ?_
    have h1 : rightImg (-U) (-w.xL i) t = (-U) t := by
      have h2 : a.toDrive.left w i t = -rightImg (-U) (-w.xL i) t := h.left i t
      show rightImg (-U) (-w.xL i) t = -U t
      rw [hUt]
      linarith
    have hh := real_tip_of_rightImg_eq hUc.neg (by simp [hU0]) t.coe_nonneg hB' htip' h1
    have h3 : (a.η t).im = 0 := by simpa [LP.reflectC] using hh.1
    exact him.ne' h3
  · rw [cum_right_open]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => ?_
    have h2 : a.toDrive.right w j t = rightImg U (w.xR j) t := h.right j t
    have hh := real_tip_of_rightImg_eq hUc hU0 t.coe_nonneg hB htip (by rw [← h2, hj, hUt])
    exact him.ne' hh.1

theorem snd_ofFn (l : List (ℝ × ℝ)) (g : Fin l.length → ℝ) :
    (List.ofFn fun i : Fin l.length => (g i, (l.get i).2)).map Prod.snd = l.map Prod.snd := by
  rw [List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

/-- The weights stay. -/
theorem reword_snd (a : Stage) (w : Word) (t : ℝ≥0) (s : Side) :
    ((a.reword w t).atSide s).map Prod.snd = (w.atSide s).map Prod.snd := by
  cases s
  · exact snd_ofFn w.left _
  · exact snd_ofFn w.right _

/-- The path up to the first visit and the rest. -/
theorem join_cut {K : Set Sph} {c : Curve} (hc : c.Simple) (h0 : 0 < c.firstTime K) (h1 : c.firstTime K < 1) :
    (c.through K).join ((setStop K).tail c) = c := by
  have e : (setStop K).tail c = c.part (c.firstTime K) 1 := N10_7Fin.after_part hc ⟨h0.le, h1.le⟩
  rw [e]
  exact (N14_1.join_prefix_tail hc h0 h1 le_rfl).trans (N1_1.part_zero_one c)

/-- **Positivity through the restart at an interior point.** -/
theorem restart_ex {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {K : Set Sph} (hK : IsClosed K)
    (h0 : pt 0 ∉ K) {G E : Set Curve}
    (hG : chordal k w {X | X.firstTime K ∈ Ioo (0 : ℝ) 1 ∧ X.run (X.firstTime K) ∈ K ∧ X.through K ∈ G} ≠ 0)
    (hE : ∀ b ∈ G, b.finish ∈ half → ∀ U f, IsComp (half \ b.trace) U → ChordChart f U b.finish pole →
      ∀ v : Word, v.legal → (∀ s, v.cum s 0 = 0) →
      (∀ s, (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd) →
      chordal k v {Z | b.join (Z.map f) ∈ E} ≠ 0)
    (hhalf : ∀ b ∈ G, b.finish ∈ half) : chordal k w E ≠ 0 := by
  intro hE0
  set μ := chordal k w with hμ
  set T := toMeasurable μ E with hT
  have hT0 : μ T = 0 := by rw [measure_toMeasurable]; exact hE0
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  set S := setStop K with hS
  have hSv : S.Valid := setStop_valid hK
  have hc0 : c0 ∉ S.hits := N6_5Fin.c0_notMem h0
  have hfine := ae_fine hk.1 hw
  have hlegal := N15_4Fin.ae_legal_all hk.1 hw (hfine.mono fun a ha => ha.good.2.1)
    (hfine.mono fun a ha => ha.good.2.2.1)
  have hword := N6_5Fin.ae_wordM_legal hk.1 hw
  have hP : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨κ, hκ, hrel⟩ := restart_live hk.1 hw.1 hSv (hfine.mono fun a ha => ha.good) hc0
    (Λ := fun y => chordal k (segWord w y))
    (by
      filter_upwards [hfine, hword] with a ha hm hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hSv hc0 ha.good) (hitE_lt_top hSv ha.good hp).ne
      show chordal k (a.reword w (hitE S a).toNNReal) = chordal k (segWord w (S.cut a.path))
      rw [reword_eq_segWord w ha.good hm hpos, segment_hitE hSv ha.good hp])
    (R := fun b f ν' => b ∈ G → ν' {Z | b.join (Z.map f) ∈ T} ≠ 0)
    (by
      filter_upwards [hfine, hword, hlegal] with a ha hm hl hp hbG
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hSv hc0 ha.good) (hitE_lt_top hSv ha.good hp).ne
      have hseg := segment_hitE hSv ha.good hp
      obtain ⟨U, hU, hch⟩ := segChart_chord ha.good hpos
      rw [hseg] at hU hch
      have e := reword_eq_segWord w ha.good hm hpos
      rw [hseg] at e
      have hfin := hhalf _ hbG
      have htip : 0 < (a.η (hitE S a).toNNReal).im := by
        rw [← hseg, finish_segment ha.good hpos] at hfin
        exact N17_2Chart.mem_half.1 hfin
      refine fun h => hE _ hbG hfin U _ hU hch (segWord w (S.cut a.path)) (e ▸ hl _) (fun s => ?_) (fun s => ?_)
        (measure_mono_null (fun Z hZ => @subset_toMeasurable _ _ μ E ((S.cut a.path).join (Z.map (segChart (S.cut a.path)))) hZ) h)
      · rw [← e]; exact tip_cum ha htip s
      · rw [← e]; exact reword_snd a w _ s)
  -- the law of the rest charges `T` for the cuts in `G`
  have hgood := N5_3Fin.legal_good hk hw
  have hlive : ∀ X : Curve, X.firstTime K ∈ Ioo (0 : ℝ) 1 → X.run (X.firstTime K) ∈ K → X.Simple → X ∈ S.live := by
    intro X h1 h2 h3
    refine ⟨⟨⟨X.firstTime K, h1.1.le, h1.2.le⟩, by rw [← N17_2Chart.run_coe]; exact h2⟩, fun he => ?_⟩
    have h4 : (X.through K).trace = X.run '' Icc 0 (X.firstTime K) := N15_1.trace_part X le_rfl h1.1.le h1.2.le
    have h5 : X.run 1 ∈ (X.through K).trace := by
      rw [show X.through K = X from he]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [h4] at h5
    obtain ⟨u, hu, e⟩ := h5
    have := h3 ⟨hu.1, hu.2.trans h1.2.le⟩ ⟨zero_le_one, le_rfl⟩ e
    linarith [hu.2, h1.2]
  have hlm : MeasurableSet S.live := measurableSet_live hSv
  have hgl : ∀ᵐ X ∂μ.restrict S.live, X ∈ S.live ∧ N5_3Fin.Good X :=
    (ae_restrict_mem hlm).and (ae_restrict_of_ae hgood)
  have e1 : ∀ᵐ X ∂μ.restrict S.live, (S.cut X).join (S.tail X) = X := by
    filter_upwards [hgl] with X hX
    obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := hX
    have h5 := ft_mem K X
    refine join_cut h3 (h5.1.lt_of_ne fun e => h0 ?_) (h5.2.lt_of_ne fun e => h2 ?_)
    · have h6 := rep_ft hK h1
      rw [← N17_2Chart.run_coe] at h6
      have h7 : X.run (X.firstTime K) ∈ K := h6
      rw [← e, show X.run 0 = pt 0 from h4] at h7
      exact h7
    · show X.part 0 (X.firstTime K) = X
      rw [e]; exact N1_1.part_zero_one X
  have hm : AEMeasurable (fun X => T.indicator (1 : Curve → ℝ≥0∞) ((S.cut X).join (S.tail X))) (μ.restrict S.live) :=
    (measurable_one.indicator hTm).aemeasurable.congr (e1.mono fun X h => (congrArg (T.indicator (1 : Curve → ℝ≥0∞)) h).symm)
  obtain ⟨g1, g2, g3⟩ := N8_1Fin.given_lint hκ (Λ := fun z => T.indicator (1 : Curve → ℝ≥0∞) (z.1.join z.2)) hm
  have h1 : ∫⁻ X, T.indicator (1 : Curve → ℝ≥0∞) ((S.cut X).join (S.tail X)) ∂μ.restrict S.live = 0 := by
    rw [lintegral_congr_ae (g := T.indicator 1) (e1.mono fun X h => by rw [h]), lintegral_indicator_one hTm]
    exact measure_mono_null (le_refl _) (nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hT0.le))
  simp only at g3
  rw [h1, lintegral_eq_zero_iff' g2] at g3
  have key : ∀ᵐ X ∂μ.restrict S.live, S.cut X ∉ G := by
    filter_upwards [g1, g3, ae_of_ae_map hκ.1 hrel] with X a1 a2 a3 hXG
    obtain ⟨U, f, ν', -, -, a4, a5, a6⟩ := a3
    have a7 : κ (S.cut X) {y | (S.cut X).join y ∈ T} = 0 := by
      have a8 := (lintegral_eq_zero_iff' a1).1 a2
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 a8)
      show ¬ (T.indicator (1 : Curve → ℝ≥0∞) ((S.cut X).join y) = 0)
      rw [indicator_of_mem (show (S.cut X).join y ∈ T from hy)]
      simp
    refine a4 hXG (nonpos_iff_eq_zero.1 ?_)
    rw [← a7, ← a6]
    exact Measure.le_map_apply a5 {y | (S.cut X).join y ∈ T}
  refine hG (measure_mono_null (t := (S.live ∩ {X | S.cut X ∈ G}) ∪ {X | ¬ N5_3Fin.Good X}) ?_
    (measure_union_null ?_ (ae_iff.1 hgood)))
  · rintro X ⟨h2, h3, h4⟩
    by_cases hX : N5_3Fin.Good X
    · exact .inl ⟨hlive X h2 h3 hX.1, h4⟩
    · exact .inr hX
  · have h2 := ae_iff.1 key
    simp only [not_not] at h2
    rw [Measure.restrict_apply₀' hlm.nullMeasurableSet, inter_comm] at h2
    exact h2

end IGBlueprint.Lib.N77_3Fin.Sup
