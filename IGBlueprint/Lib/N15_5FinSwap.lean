import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Lib.N5_2Fin
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N5_2L

/-!
# Node 15.5: from infinitely many contacts to a visit, for another left weight

**`swap_hit`**: if a chord of weights `(l;m)`, `-2 < m < 0`, has infinitely many contacts with a compact
set `E` of positive reals with positive probability, then a chord of weights `(l';m)` visits `E` with
positive probability, for every `l' > -2`. The flow line of the same field from a rational point near
a limit of contacts joins the chord and follows it to a contact (node 5.2). Its law near its root has the
weights `(-2-m;m)`, and node 15.4 moves its visit to the chord of weights `(l';m)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_3Fin

/-- The two flow lines of one field as boundary lines, and their laws. -/
theorem exists_two {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (y : ℝ) :
    BoundaryLine k b 0 0 (paired k (b.word k 0 0)) Prod.snd (fun ω : Curve × HField => ω.1) ∧
    BoundaryLine k b y 0 (paired k (b.word k 0 0)) Prod.snd
      (fun ω : Curve × HField => rootLine k b y ω.2) := by
  have := isProb_paired hk.1 b 0 0
  have hG := paired_gff hk.1 hb
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := 0) hG
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := y) (θ := 0) hG
  obtain ⟨g₁, hT₁, -, hP₁⟩ := flow_path hk.1 h₁ (Eventually.of_forall fun _ => rfl)
  obtain ⟨g₂, hT₂, -, hP₂⟩ := flow_path hk.1 h₂ (Eventually.of_forall fun _ => rfl)
  have hgl := N15_6.hasLawOn_graphPath hk.1 (N5_2.word_ordered b k y 0)
  have hsm : AEMeasurable (fun ω : Curve × HField => graphPath k (b.word k y 0) (shiftField y ω.2))
      (paired k (b.word k 0 0)) := by
    refine AEMeasurable.comp_aemeasurable ?_
      ((measurable_shiftField y).comp measurable_snd).aemeasurable
    show AEMeasurable _ (Measure.map (fun ω : Curve × HField => shiftField y ω.2) _)
    rw [shift_law hk.1 hb hG y]
    exact hgl.1
  refine ⟨⟨measurable_fst.aemeasurable, η₁, ζ₁, h₁, ?_⟩,
    ⟨(N61_1.measurable_cmap (N5_2.continuous_translate (y : ℂ))).comp_aemeasurable hsm,
      η₂, ζ₂, h₂, ?_⟩⟩
  · filter_upwards [ae_graph hk.1 (N5_2.word_ordered b k 0 0) hP₁,
      (N15_6.fieldGraph_graphPath hk.1 (N5_2.word_ordered b k 0 0)).2] with ω a5 a7
    have hself := translate_self ω.2 ω.2 (QuantumZipper.chiC k) rfl
    have e1 : g₁ ω = ω.2 :=
      (eq_shiftField hself (hT₁ ω)).trans (eq_shiftField hself hself).symm
    rw [← a7, ← e1, a5]
    exact N7_1L.map_translate_zero _
  · filter_upwards [ae_graph hk.1 (N5_2.word_ordered b k y 0) hP₂] with ω a6
    have hself := translate_self ω.2 ω.2 (QuantumZipper.chiC k) rfl
    have e2 : g₂ ω = shiftField y ω.2 := by
      have := eq_shiftField hself (hT₂ ω)
      rwa [sub_zero] at this
    show (graphPath k (b.word k y 0) (shiftField y ω.2)).map (translate y) = _
    rw [← e2, a6]
    exact map_translate_back _ y

theorem line_hasLaw {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (y : ℝ) :
    HasLawOn (paired k (b.word k 0 0))
      (fun ω : Curve × HField => graphPath k (b.word k y 0) (shiftField y ω.2))
      (chordal k (b.word k y 0)) := by
  have := isProb_paired hk.1 b 0 0
  have hG := paired_gff hk.1 hb
  have hgl := N15_6.hasLawOn_graphPath hk.1 (N5_2.word_ordered b k y 0)
  have hs := shift_law hk.1 hb hG y
  have hm : Measurable (fun ω : Curve × HField => shiftField y ω.2) :=
    (measurable_shiftField y).comp measurable_snd
  have h1 : AEMeasurable (graphPath k (b.word k y 0))
      ((paired k (b.word k 0 0)).map fun ω : Curve × HField => shiftField y ω.2) := by
    rw [hs]; exact hgl.1
  refine ⟨h1.comp_aemeasurable hm.aemeasurable, ?_⟩
  have := AEMeasurable.map_map_of_aemeasurable h1 hm.aemeasurable
  rw [hs, hgl.2] at this
  exact this.symm

/-- The image of a good chord under a real translation. -/
theorem good_translate {d : Curve} (hd : N4_5I.Good d) (y : ℝ) :
    (d.map (translate (y : ℂ))).Simple ∧ (d.map (translate (y : ℂ))).run 0 = realPt y ∧
      (d.map (translate (y : ℂ))).run 1 = pole ∧
      (d.map (translate (y : ℂ))).trace ⊆ closure half := by
  have hc := N5_2.continuous_translate (y : ℂ)
  have hinj : Function.Injective (translate (y : ℂ)) :=
    Function.LeftInverse.injective (g := translate (-(y : ℂ))) fun q =>
      congrFun (N15_4Fin.translate_back (y : ℂ)) q
  refine ⟨N6_4Fin.simple_map_on hd.1 hd.2.2.2.1 hc.continuousOn hinj.injOn, ?_, ?_, ?_⟩
  · refine (map_start_of hc d).trans ((congrArg (translate (y : ℂ)) hd.2.1).trans ?_)
    show pt ((0 : ℂ) + (y : ℂ)) = pt (y : ℂ)
    rw [zero_add]
  · exact (map_finish_of hc d).trans (congrArg (translate (y : ℂ)) hd.2.2.1)
  · rw [map_trace_of hc]
    rintro _ ⟨q, hq, rfl⟩
    exact IGBlueprint.Lib.N5_2L.translate_closure (Complex.ofReal_im y) (hd.2.2.2.1 hq)

/-- The chord of weights `(l;m)` and its line from a rational root give a visit of the line. -/
theorem swap_hit {k l l' m : ℝ} (hk : flowing k) (hl : -2 < l) (hl' : -2 < l')
    (hm : m ∈ Ioo (-2 : ℝ) 0) {E : Set ℝ} (hE : IsCompact E) (hE0 : ∀ x ∈ E, 0 < x)
    {M : Set Curve} (hM : MeasurableSet M)
    (hME : ∀ᵐ y ∂adjLaw k l m, y ∈ M → {x : ℝ | x ∈ E ∧ realPt x ∈ y.trace}.Infinite) (h : 0 < adjLaw k l m M) :
    0 < adjLaw k l' m {c | ∃ t ∈ unitInterval, c.run t ∈ realPt '' E} := by
  set w := Word.adjacent l m with hw
  have hwl : w.legal := N7_1.legal_adj hl hm.1
  set b := N7_1H.stepsOf k w with hbdef
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have hn := N7_1N.norm_word hk.1 hwl.1
  have hW0 : (b.word k 0 0).legal :=
    ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by
      rw [show (b.word k 0 0).cum s r = w.cum s r from hn.2.1 s r]; exact hwl.2 s r hr⟩
  set P := paired k (b.word k 0 0) with hP
  have hPp : IsProbabilityMeasure P := isProb_paired hk.1 b 0 0
  have hfst : P.map Prod.fst = adjLaw k l m :=
    (N15_6.paired_fst hk.1 (N5_2.word_ordered b k 0 0)).trans hn.2.2
  have hPM : 0 < P (Prod.fst ⁻¹' M) := by
    rwa [← Measure.map_apply measurable_fst hM, hfst]
  -- the almost sure facts
  have hgood : ∀ᵐ ω ∂P, Good ω.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [hfst]
    exact legal_good ⟨hk.1, hk.2.le⟩ hwl
  have hpolar : ∀ᵐ ω ∂P, ∀ x : ℚ, (x : ℝ) ≠ 0 → realPt x ∉ ω.1.trace := by
    refine ae_all_iff.2 fun x => ?_
    by_cases hx : (x : ℝ) = 0
    · exact ae_of_all _ fun _ h => absurd hx h
    have h1 := N23_1.ae_chordal_real_point_polar hk hwl hx
    change ∀ᵐ c ∂adjLaw k l m, _ at h1
    rw [← hfst] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun ω h _ h' => h h'
  have hline : ∀ᵐ ω ∂P, ∀ x : ℚ, 0 < (x : ℝ) →
      N4_5I.Good (graphPath k (b.word k x 0) (shiftField x ω.2)) ∧
      (NoMeeting ω.1 (rootLine k b x ω.2) ∨ FirstJoin ω.1 (rootLine k b x ω.2)) := by
    refine ae_all_iff.2 fun x => ?_
    by_cases hx : 0 < (x : ℝ)
    swap
    · exact ae_of_all _ fun _ h => absurd h hx
    have hx0 : (b.word k x 0).legal := line_legal hk.1 hx hl hm
    obtain ⟨hA, hB⟩ := exists_two hk hb (x : ℝ)
    have h1 := (n5_2_of N4_1Final.n4_1 P hPp k 0 x 0 hk hx.ne b hb Prod.snd
      (paired_gff hk.1 hb) _ _ hA hB).1 hW0 hx0
    have h2 := line_hasLaw hk hb (x : ℝ)
    have h3 := N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hx0) hx0
    rw [← h2.2] at h3
    filter_upwards [h1, ae_of_ae_map h2.1 h3] with ω a1 a2 _ using ⟨a2, a1⟩
  -- one choice of the root, the radius and the margin has positive probability
  have hcov : ∃ (x r : ℚ) (n : ℕ), 0 < (r : ℝ) ∧ 6 * (r : ℝ) ≤ x ∧
      0 < P {ω | hitsWithin (E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1)) ((x : ℝ) + r - 1 / ((n : ℝ) + 1)))
        (closedBall ((x : ℝ) : ℂ) r) (rootLine k b x ω.2)} := by
    by_contra hno
    push Not at hno
    refine hPM.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    have hz : ∀ᵐ ω ∂P, ∀ (x r : ℚ) (n : ℕ), 0 < (r : ℝ) → 6 * (r : ℝ) ≤ x →
        ¬hitsWithin (E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1)) ((x : ℝ) + r - 1 / ((n : ℝ) + 1)))
        (closedBall ((x : ℝ) : ℂ) r) (rootLine k b x ω.2) := by
      refine ae_all_iff.2 fun x => ae_all_iff.2 fun r => ae_all_iff.2 fun n => ?_
      by_cases h1 : 0 < (r : ℝ)
      swap
      · exact ae_of_all _ fun _ h => absurd h h1
      by_cases h2 : 6 * (r : ℝ) ≤ x
      swap
      · exact ae_of_all _ fun _ _ h => absurd h h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (hno x r n h1 h2))]
        with ω hω _ _ using hω
    rw [← hfst] at hME
    filter_upwards [hgood, hpolar, hline, hz, ae_of_ae_map measurable_fst.aemeasurable hME]
      with ω a1 a2 a3 a4 a6 a5
    obtain ⟨x, r, n, hr, hrx, hB⟩ := exists_follow a1 hE hE0 (a6 a5)
    have hx : 0 < (x : ℝ) := by linarith
    obtain ⟨b1, b2⟩ := a3 x hx
    obtain ⟨c1, c2, c3, c4⟩ := good_translate b1 (x : ℝ)
    exact a4 x r n hr hrx (hB (a2 x hx.ne') _ c1 c2 c3 c4 b2)
  obtain ⟨x, r, n, hr, hrx, hpos⟩ := hcov
  have hx : 0 < (x : ℝ) := by linarith
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 := line_hasLaw hk hb (x : ℝ)
  refine (chord_hits hk hl hl' hm hr hrx (E := E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1))
    ((x : ℝ) + r - 1 / ((n : ℝ) + 1))) (hE.inter_right isClosed_Icc) (fun e he => ?_) ?_).trans_le
    (measure_mono fun c ⟨t, ht, h⟩ => ⟨t, ht, image_mono inter_subset_left h⟩)
  · exact ⟨by linarith [he.2.1], by linarith [he.2.2]⟩
  · rw [show N7_1H.stepsOf k (Word.adjacent l m) = b from rfl, ← h2.2]
    exact hpos.trans_le (Measure.le_map_apply h2.1
      {d | hitsWithin (E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1)) ((x : ℝ) + r - 1 / ((n : ℝ) + 1)))
        (closedBall ((x : ℝ) : ℂ) r) (d.map (translate ((x : ℝ) : ℂ)))})

end IGBlueprint.Lib.N15_5Fin
