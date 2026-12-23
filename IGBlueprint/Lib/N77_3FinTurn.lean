import IGBlueprint.Lib.N77_3FinStrip
import IGBlueprint.Lib.N77_3FinFirstRev
import IGBlueprint.Lib.N77_3FinFirstCut
import IGBlueprint.Lib.N51_2FinRwd

/-!
# Node 77.3: null events under reversal and under a restart

`rev_iff`: the reversed chord of a word with one mark off the origin on each side has the null events of the chord of the
complementary word. `bare_rev`: the same for the chord without weights. `restart_ae`: a measurable property of the path up
to a stop and the rest holds almost surely if and only if it holds almost surely after the restart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N6_4Fin (Fine ae_fine finish_segment)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

theorem turn_iff {μ : Measure Curve} {P : Curve → Prop} :
    (∀ᵐ c ∂μ.map changeEnds, P c) ↔ ∀ᵐ c ∂μ, P (changeEnds c) := by
  have hx := N17_2Rev.measurable_changeEnds
  refine ⟨fun h => ae_of_ae_map hx.aemeasurable h, fun h => ?_⟩
  have h1 : ∀ᵐ c ∂μ.map changeEnds, changeEnds c ∈ (toMeasurable μ {c | ¬ P (changeEnds c)})ᶜ := by
    refine (ae_map_iff hx.aemeasurable (hx (measurableSet_toMeasurable _ _).compl)).2 ?_
    simp only [N6_5Fin.changeEnds_invol]
    show ∀ᵐ c ∂μ, _
    rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact (measure_toMeasurable _).trans (ae_iff.1 h)
  filter_upwards [h1] with c h2
  by_contra h3
  refine h2 (subset_toMeasurable _ _ ?_)
  show ¬ P (changeEnds (changeEnds c))
  rwa [N6_5Fin.changeEnds_invol]

/-- **Null events under reversal.** -/
theorem rev_iff (hk4 : flowing k) (hw : w.legal) (h : w.atMostOne) {P : Curve → Prop} :
    (∀ᵐ c ∂chordal k w, P (changeEnds c)) ↔ ∀ᵐ c ∂chordal k w.check, P c := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  obtain ⟨hi, -, -, htilt⟩ := N6_5Fin.Closed.n6_5 k w hk4 hw h
  have hv := N7_1K.legal_check hw
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have hPw := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  rw [← turn_iff]
  have hfin : weight (chordal k w.check) (powers k w) univ ≠ ⊤ := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (Integrable.lintegral_lt_top hi).ne
  have e : (chordal k w).map changeEnds = (weight (chordal k w.check) (powers k w) univ)⁻¹ •
      weight (chordal k w.check) (powers k w) := htilt
  have h1 : (chordal k w).map changeEnds ≪ chordal k w.check := by
    rw [e]
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  have h2 : chordal k w.check ≪ (chordal k w).map changeEnds := by
    rw [e]
    refine (withDensity_absolutelyContinuous' (f := fun x => ENNReal.ofReal (powers k w x))
      hi.1.aemeasurable.ennreal_ofReal ?_).trans (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin))
    filter_upwards [tilt_pos hk hv w.right, tilt_pos hk hv w.left] with c c1 c2
    exact (ENNReal.ofReal_pos.2 (mul_pos c1 c2)).ne'
  exact ⟨fun h3 => h2.ae_le h3, fun h3 => h1.ae_le h3⟩

theorem check_bare : (Word.bare.check : Word) = ⟨[(0, 0)], [(0, 0)]⟩ := by
  have h : ∀ s, Word.bare.checkSide s = [(0, 0)] := fun s => by
    have e : Word.bare.total s = 0 := by rw [total_list]; cases s <;> rfl
    unfold Word.checkSide
    rw [e]
    cases s <;> rfl
  unfold Word.check
  rw [h, h]

/-- **The reversed chord without weights.** -/
theorem bare_rev (hk4 : flowing k) {P : Curve → Prop} :
    (∀ᵐ c ∂chordal k .bare, P (changeEnds c)) ↔ ∀ᵐ c ∂chordal k .bare, P c := by
  have h1 : Word.bare.atMostOne := fun s x hx => absurd hx.1 (by
    rintro ⟨m, hm⟩
    cases s <;> exact absurd (show (x, m) ∈ ([] : Marks) from hm) (by simp))
  rw [rev_iff hk4 bare_ok h1]
  have e : chordal k Word.bare.check = chordal k .bare := by
    refine N14_1.chordal_eq_of_cum hk4.1 (N7_1K.legal_check bare_ok).1 bare_ok.1 fun s r hr => ?_
    rw [N13_2Fin.cum_bare, N14_1.cum_list', check_bare]
    cases s
    · show (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) [(0, 0)]).sum = 0; simp
    · show (List.map (fun p : ℝ × ℝ => if |p.1| ≤ r then p.2 else 0) [(0, 0)]).sum = 0; simp
  rw [e]

/-- What is known of the path up to a stop. -/
structure Cut (w : Word) (b : Curve) : Prop where
  chart : ∃ U, IsComp (half \ b.trace) U ∧ ChordChart (segChart b) U b.finish pole
  simple : b.Simple
  pole : pole ∉ b.trace
  start : b.start = pt 0
  word : b.finish ∈ half → (segWord w b).legal ∧ (∀ s, (segWord w b).cum s 0 = 0) ∧
    ∀ s, ((segWord w b).atSide s).map Prod.snd = (w.atSide s).map Prod.snd

/-- The rest of a good path. -/
theorem live_cut {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) {X : Curve} (hX : N5_3Fin.Good X) (hl : X ∈ S.live) :
    ∃ t ∈ Ioo (0 : ℝ) 1, S.cut X = X.part 0 t ∧ S.tail X = X.part t 1 := by
  obtain ⟨⟨t, ht, e⟩, h1⟩ := hS.2.2 X hl.1
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hl.2 (by rw [← e]; exact N1_1.part_zero_one X)
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h2 : (S.cut X).Prefix c0 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [← e]
      refine N5_2.ofFun_congr fun s _ => ?_
      simp only [zero_add, sub_zero, zero_mul]
      show c0.run 0 = X.run 0
      rw [show X.run 0 = pt 0 from hX.2.1]
      exact N42_1Fin.const_run (pt 0) 0 ⟨le_rfl, zero_le_one⟩
    exact h0 (h1 _ h2).1
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, e.symm, ?_⟩
  show X.after (S.cut X) = _
  rw [← e]
  exact N10_7Fin.after_part hX.1 ht

/-- **The restart**, with the chart and the word. -/
theorem restart_core (hk : ordinary k) (hw : w.legal) {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits) :
    ∃ κ : Curve → Measure Curve, Given ((chordal k w).restrict S.live) S.cut S.tail κ ∧
      ∀ᵐ X ∂(chordal k w).restrict S.live, Cut w (S.cut X) ∧
        AEMeasurable (fun Z : Curve => Z.map (segChart (S.cut X))) (chordal k (segWord w (S.cut X))) ∧
        κ (S.cut X) = (chordal k (segWord w (S.cut X))).map fun Z => Z.map (segChart (S.cut X)) := by
  have hfine := ae_fine hk.1 hw
  have hlegal := N15_4Fin.ae_legal_all hk.1 hw (hfine.mono fun a ha => ha.good.2.1)
    (hfine.mono fun a ha => ha.good.2.2.1)
  have hword := N6_5Fin.ae_wordM_legal hk.1 hw
  have hgood := N5_3Fin.legal_good hk hw
  obtain ⟨κ, hκ, hrel⟩ := N51_2Fin.restart_legal hk.1 hw hS hc0
    (R := fun b f ν' => f = segChart b ∧ ν' = chordal k (segWord w b) ∧ (b.finish ∈ half → (segWord w b).legal ∧
      (∀ s, (segWord w b).cum s 0 = 0) ∧ ∀ s, ((segWord w b).atSide s).map Prod.snd = (w.atSide s).map Prod.snd))
    (by
      filter_upwards [hfine, hword, hlegal] with a ha hm hl hp
      have hpos : 0 < (hitE S a).toNNReal :=
        ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha.good) (hitE_lt_top hS ha.good hp).ne
      have hseg := segment_hitE hS ha.good hp
      have e := reword_eq_segWord w ha.good hm hpos
      rw [hseg] at e
      refine ⟨rfl, rfl, fun hfin => ?_⟩
      have htip : 0 < (a.η (hitE S a).toNNReal).im := by
        rw [← hseg, finish_segment ha.good hpos] at hfin
        exact N17_2Chart.mem_half.1 hfin
      exact ⟨e ▸ hl _, fun s => by rw [← e]; exact tip_cum ha htip s, fun s => by rw [← e]; exact reword_snd a w _ s⟩)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [ae_of_ae_map hκ.1 hrel, ae_restrict_mem (measurableSet_live hS), ae_restrict_of_ae hgood] with X h1 h2 h3
  obtain ⟨U, f, ν', a1, a2, ⟨rfl, rfl, a3⟩, a4, a5⟩ := h1
  obtain ⟨t, ht, e, -⟩ := live_cut hS hc0 h3 h2
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  refine ⟨⟨⟨U, a1, a2⟩, ?_, ?_, ?_, a3⟩, a4, a5.symm⟩
  · rw [e]; exact N4_5B.simple_part h3.1 le_rfl ht.1 ht.2.le
  · rw [e, N15_1.trace_part X le_rfl ht.1.le ht.2.le]
    rintro ⟨s, hs, e'⟩
    have := h3.1 ⟨hs.1, hs.2.trans ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e'.trans (show pole = X.run 1 from h3.2.2.1.symm))
    linarith [hs.2, ht.2]
  · rw [e, N1_1J.part_start]; exact h3.2.1

/-- What holds almost surely holds after the restart. -/
theorem restart_fwd (hk : ordinary k) (hw : w.legal) {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits)
    {Q : Curve → Curve → Prop} (h : ∀ᵐ X ∂chordal k w, X ∈ S.live → Q (S.cut X) (S.tail X)) :
    ∀ᵐ X ∂chordal k w, X ∈ S.live → Cut w (S.cut X) ∧
      ∀ᵐ Z ∂chordal k (segWord w (S.cut X)), Q (S.cut X) (Z.map (segChart (S.cut X))) := by
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨κ, hκ, h1⟩ := restart_core hk hw hS hc0
  have hl := measurableSet_live hS
  have h2 := N8_1Fin.given_ae hκ (p := fun z => Q z.1 z.2) ((ae_restrict_iff' hl).2 h)
  refine (ae_restrict_iff' hl).1 ?_
  filter_upwards [h1, h2] with X a1 a2
  obtain ⟨b1, b2, b3⟩ := a1
  rw [b3] at a2
  exact ⟨b1, ae_of_ae_map b2 a2⟩

/-- **Null events through a restart.** -/
theorem restart_ae (hk : ordinary k) (hw : w.legal) {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits)
    {Q : Set (Curve × Curve)} (hQ : MeasurableSet Q) :
    (∀ᵐ X ∂chordal k w, X ∈ S.live → (S.cut X, S.tail X) ∈ Q) ↔
      ∀ᵐ X ∂chordal k w, X ∈ S.live →
        ∀ᵐ Z ∂chordal k (segWord w (S.cut X)), (S.cut X, Z.map (segChart (S.cut X))) ∈ Q := by
  refine ⟨fun h => (restart_fwd hk hw hS hc0 (Q := fun b t => (b, t) ∈ Q) h).mono fun X h1 h2 => (h1 h2).2, fun h => ?_⟩
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨κ, hκ, h1⟩ := restart_core hk hw hS hc0
  have hl := measurableSet_live hS
  rw [← ae_restrict_iff' hl] at h ⊢
  have hm : AEMeasurable (fun X => Qᶜ.indicator (1 : Curve × Curve → ℝ≥0∞) (S.cut X, S.tail X))
      ((chordal k w).restrict S.live) :=
    (measurable_one.indicator hQ.compl).comp_aemeasurable (hκ.1.prodMk hκ.2.1)
  obtain ⟨-, -, g3⟩ := N8_1Fin.given_lint hκ (Λ := Qᶜ.indicator 1) hm
  have h2 : ∫⁻ X, ∫⁻ y, Qᶜ.indicator (1 : Curve × Curve → ℝ≥0∞) (S.cut X, y) ∂κ (S.cut X) ∂(chordal k w).restrict S.live = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h, h1] with X a1 a2
    obtain ⟨-, b2, b3⟩ := a2
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hs : MeasurableSet {y : Curve | (S.cut X, y) ∈ Q} := measurable_prodMk_left hQ
    have h3 : ∀ᵐ y ∂κ (S.cut X), (S.cut X, y) ∈ Q := by
      rw [b3]
      exact (ae_map_iff b2 hs).2 a1
    filter_upwards [h3] with y hy
    exact indicator_of_notMem (not_not.2 hy) _
  rw [h2] at g3
  have h4 := (lintegral_eq_zero_iff' hm).1 g3.symm
  filter_upwards [h4] with X hX
  by_contra h5
  rw [indicator_of_mem (show (S.cut X, S.tail X) ∈ Qᶜ from h5)] at hX
  exact one_ne_zero hX

end IGBlueprint.Lib.N77_3Fin.Sup
