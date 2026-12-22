import IGBlueprint.Lib.N6_3FinHit
import IGBlueprint.Lib.N6_3FinTrans
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N7_1

/-!
# Node 6.3, final assembly: terminal null events of the far front

`w` is a legal word with marks inside `(-M, M)`, `b = front k w y t` its far front, `P` the pair of
the chord from `0` for `b` and its field.

* `shift_law`: the field read from the root `y` has the law of the word from `y`;
* `ae_root`: if the second line misses the strip over `[-M, t]` it ends at the pole and its reversal
  is not in a given null terminal germ set;
* `ae_no_contact`: then the first curve cannot meet it after the strip unless its reversal is also
  outside the germ set;
* **`ae_front`**: almost every chord from `0` with a pocket over `y` whose holder has a time after
  the segment `[-M, y]` has its reversal outside the germ set (IG.tex 2404-2411).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N6_3

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

local notation "I" => unitInterval

/-- **The law of the field read from the root `y`.** -/
theorem shift_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid)
    (hG : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (y : ℝ) :
    P.map (fun ω => shiftField y (h ω)) = (b.word k y 0).field k := by
  have h1 := InteractingSLE.Exist.isGFFWithBoundaryData_flowField hk hb y 0 hG
  have e : (fun ω => InteractingSLE.Exist.flowField y (0 * QuantumZipper.chiC k) (h ω)) =
      fun ω => shiftField y (h ω) := by
    funext ω
    rw [zero_mul, flow_eq_shift]
  rw [e] at h1
  refine N14_1.map_eq_word_field_of_boundary h1 k (b.word k y 0) ?_ fun z _ => heights_flow _ _ _ _ _
  intro z hz
  have h2 : z ∈ insert (0 : ℝ) (range (b.word k y 0).xL ∪ range (b.word k y 0).xR) := hz
  show z ∈ insert (0 : ℝ) (range _ ∪ range _)
  rcases h2 with h2 | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl h2
  · refine Or.inr (Or.inl ⟨Fin.cast (N5_2.word_left_length _ _ _ _) i, ?_⟩)
    rw [← hi]
    exact (congrFun (N5_2.word_xL b k y 0) i).symm
  · refine Or.inr (Or.inr ⟨Fin.cast (N5_2.word_right_length _ _ _ _) i, ?_⟩)
    rw [← hi]
    exact (congrFun (N5_2.word_xR b k y 0) i).symm

theorem map_start_of {f : SphereMap} (hf : Continuous f) (c : Curve) :
    (c.map f).start = f c.start := by
  have hF : ContinuousOn (f ∘ c.run) I := hf.comp_continuousOn (continuousOn_run c)
  obtain ⟨s, hs, -, hr⟩ := (fol_run hF).1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨r', hr', h⟩ := hr 0 ⟨le_rfl, hs.1⟩
  have e : r' = 0 := le_antisymm hr'.2 hr'.1
  rw [e] at h
  exact h

theorem map_finish_of {f : SphereMap} (hf : Continuous f) (c : Curve) :
    (c.map f).finish = f c.finish := by
  rw [N61_1.map_eq_ofRaw hf, N4_3Rep.finish_ofRaw]
  have h : c.finish = c.rep 1 := (N17_2Chart.run_coe c 1)
  rw [h]
  rfl

theorem map_trace_of {f : SphereMap} (hf : Continuous f) (c : Curve) :
    (c.map f).trace = f '' c.trace := by
  have hF : ContinuousOn (f ∘ c.run) I := hf.comp_continuousOn (continuousOn_run c)
  rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl, N5_2.trace_ofFun hF, image_comp]
  rfl

section Front

variable {k : ℝ} (hk : flowing k) (h41 : Local41 k) {w : Word} (hw : w.legal) {M : ℝ}
  (hM : Within w M) {y t : ℝ} (hty : t < y) (hMt : -M ≤ t)

include hk h41 hw hM hty hMt in
/-- **The second line off the strip.** -/
theorem ae_root {G : Set Curve} (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂paired k ((front k w y t).word k 0 0),
      Disjoint (rootLine k (front k w y t) y ω.2).trace (strip (-M - η) (t + η) η) →
        (rootLine k (front k w y t) y ω.2).finish = pole ∧
          (rootLine k (front k w y t) y ω.2).rev ∉ G := by
  set b := front k w y t with hb
  have hbv : b.valid := front_valid k w y t
  have := isProb_paired hk.1 b 0 0
  have hlaw := shift_law hk.1 hbv (paired_gff hk.1 hbv) y
  have hwo := N5_2.word_ordered b k y 0
  have hgl := N15_6.hasLawOn_graphPath hk.1 hwo
  have hl := total_gt hw .left
  have hr := total_gt hw .right
  have hadj := N7_1.legal_adj hl hr
  -- the two null sets for the adjacent chord
  have hE1m : MeasurableSet {c : Curve | c.finish ≠ pole} :=
    (N1_1.measurable_run 1 (measurableSet_singleton pole)).compl
  have hE1 : adjLaw k (w.total .left) (w.total .right) {c | c.finish ≠ pole} = 0 := by
    have h1 := N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ (N37_3.adjacent_ready hl hr) hadj
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with c hc h
    exact h hc.2.2.1
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hcm : Measurable fun c : Curve => (c.map (translate (y : ℂ))).rev :=
    N17_2Rev.continuous_rev.measurable.comp
      (N61_1.measurable_cmap (N5_2.continuous_translate (y : ℂ)))
  have hE2 := rev_translate_null h41 hk hl hr y hG h0
  have h1 := dom_root hk.1 hw hM hη hty hMt hE1m hE1
  have h2 := dom_root hk.1 hw hM hη hty hMt (hcm hGm) hE2
  have h3 : ∀ᵐ c ∂chordal k (b.word k y 0), c ∈ Miss (strip (-M - η - y) (t + η - y) η) →
      c.finish = pole ∧ (c.map (translate (y : ℂ))).rev ∉ G := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
      with c h1 h2 hc
    exact ⟨not_not.1 fun h => h1 ⟨h, hc⟩, fun h => h2 ⟨h, hc⟩⟩
  rw [← hgl.2] at h3
  have h4 := ae_of_ae_map hgl.1 h3
  rw [← hlaw] at h4
  have h5 := ae_of_ae_map ((measurable_shiftField y).comp measurable_snd).aemeasurable h4
  filter_upwards [h5] with ω hω hd
  have hc := N5_2.continuous_translate (y : ℂ)
  obtain ⟨h6, h7⟩ := hω (by
    refine disjoint_left.2 fun q hq hqs => ?_
    obtain ⟨z, ⟨z1, z2, z3, z4⟩, rfl⟩ := hqs
    refine disjoint_left.1 hd (show translate (y : ℂ) (pt z) ∈ _ from ?_) ⟨z + (y : ℂ), ?_, rfl⟩
    · show _ ∈ (Curve.map _ _).trace
      rw [map_trace_of hc]
      exact mem_image_of_mem _ hq
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith)
  refine ⟨?_, h7⟩
  show (Curve.map _ _).finish = pole
  rw [map_finish_of hc]
  exact congrArg (translate (y : ℂ)) h6

include hk h41 hw hM hty hMt in
/-- **No contact with a chord in the germ set.** -/
theorem ae_no_contact {G : Set Curve} (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂paired k ((front k w y t).word k 0 0), ω.1.start = pt 0 → ω.1.finish = pole →
      ω.1.rev ∈ G → ∀ σ ∈ I, ∀ τ ∈ I, ω.1.run σ = (rootLine k (front k w y t) y ω.2).run τ →
        ω.1.run σ ≠ pole → ω.1.run σ ≠ pt 0 → ω.1.run σ ≠ realPt y →
        (∀ s ∈ Icc σ 1, ω.1.run s ∉ strip (-M - η) (t + η) η) →
        (∀ s ∈ Icc 0 τ, (rootLine k (front k w y t) y ω.2).run s ∉ strip (-M - η) (t + η) η) →
        False := by
  set b := front k w y t with hb
  have hbv : b.valid := front_valid k w y t
  have := isProb_paired hk.1 b 0 0
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hl⟩ := exists_lines hk hbv y
  have hwo := N5_2.word_ordered b k y 0
  have hstart : ∀ᵐ ω ∂paired k (b.word k 0 0), (rootLine k b y ω.2).start = realPt y := by
    have h1 := IGBlueprint.Lib.N5_2Fin.ae_graph hk.1 hwo (N4_1.ae_paired_geom hk.1 hwo)
    rw [← shift_law hk.1 hbv (paired_gff hk.1 hbv) y] at h1
    have h5 := ae_of_ae_map ((measurable_shiftField y).comp measurable_snd).aemeasurable h1
    filter_upwards [h5] with ω hω
    show (Curve.map _ _).start = _
    rw [map_start_of (N5_2.continuous_translate _)]
    refine (congrArg (translate (y : ℂ)) hω.1).trans ?_
    show pt ((0 : ℂ) + (y : ℂ)) = pt (y : ℂ)
    rw [zero_add]
  filter_upwards [hl, hstart, ae_root hk h41 hw hM hty hMt hG h0 hη]
    with ω ⟨a1, a2, a3, a4, a5⟩ a6 a7 b1 b2 b3 σ hσ τ hτ he c1 c2 c3 c4 c5
  have h1 : completedTrace (η₁ ω) (ζ₁ ω) = ω.1 := a3.symm
  have h2 : completedTrace (η₂ ω) (ζ₂ ω) = rootLine k b y ω.2 := a4.symm
  obtain ⟨d1, d2⟩ := tail_of_contact a1 a2 a5 (by rw [h1]; exact b2) hσ hτ (by rw [h1, h2]; exact he)
    (by rw [h1]; exact c1) (by rw [h1, b1]; exact c2)
    (by rw [h2, a6, ← he]; exact c3) (S := strip (-M - η) (t + η) η) (by rw [h1]; exact c4)
    (by rw [h2]; exact c5)
  rw [h2] at d1
  obtain ⟨e1, e2⟩ := a7 d1
  have := d2 (by rw [h2]; exact e1) G hG
  rw [h1, h2] at this
  exact e2 (this.1 b3)

/-- The condition on a chord: a pocket over `y` whose holder has a time after `[-M, y]`. -/
def Over (M y : ℝ) (c : Curve) : Prop :=
  ∃ p : Pocket, p.ofChord c ∧ p.side = .right ∧ realPt y ∈ p.base ∧
    ∃ s₀ ∈ Ioo p.first p.last, ∀ s ∈ Icc s₀ 1, ∀ x ∈ Icc (-M) y, c.run s ≠ realPt x

include hk hw in
theorem front_cum0 (hty : t < y) (s : Side) : -2 < ((front k w y t).word k y 0).cum s 0 := by
  cases s with
  | left => rw [front_cum_left_zero hk.1 hty]; exact total_gt hw .left
  | right => rw [front_cum_right hk.1 0 le_rfl hty]; exact total_gt hw .right

include hk hw in
/-- The far front read from `0` is ready. -/
theorem front_ready0 (ht0 : 0 < t) : ((front k w y t).word k 0 0).ready := by
  have hnorm := N7_1N.norm_word hk.1 hw.1
  have hfw : N7_1N.fw k w = (N7_1H.stepsOf k w).word k 0 0 := rfl
  have hv := N7_1H.stepsOf_valid k w
  refine IGBlueprint.Lib.N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) fun s => ?_
  have h1 := cum_out hk.1 (front_valid k w y t) 0 0 s le_rfl
  have h2 := cum_out hk.1 hv 0 0 s le_rfl
  have hev : ∀ᶠ z in 𝓝 (s.sign * 0 + 0), (front k w y t).value z = (N7_1H.stepsOf k w).value z := by
    rw [mul_zero, add_zero]
    filter_upwards [gt_mem_nhds ht0] with z hz
    exact ite_eq_left hz
  have h3 : outL (front k w y t).value s (s.sign * 0 + 0) =
      outL (N7_1H.stepsOf k w).value s (s.sign * 0 + 0) := by
    have hL : limL (front k w y t).value (s.sign * 0 + 0) =
        limL (N7_1H.stepsOf k w).value (s.sign * 0 + 0) := limL_eq (by
      filter_upwards [nhdsWithin_le_nhds hev, eventually_limL hv (s.sign * 0 + 0)] with z h1 h2
      rw [h1, h2.2])
    have hR : limR (front k w y t).value (s.sign * 0 + 0) =
        limR (N7_1H.stepsOf k w).value (s.sign * 0 + 0) := limR_eq (by
      filter_upwards [nhdsWithin_le_nhds hev, eventually_limR hv (s.sign * 0 + 0)] with z h1 h2
      rw [h1, h2.2])
    unfold outL
    rw [hL, hR]
  rw [h3, ← h2] at h1
  have h4 : s.sign * lam k ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (N4_3.lam_pos hk.1).ne'
    have := sign_sq' s
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have h5 : ((front k w y t).word k 0 0).cum s 0 = ((N7_1H.stepsOf k w).word k 0 0).cum s 0 := by
    linarith [mul_left_cancel₀ h4 h1]
  rw [h5, ← hfw, hnorm.2.1 s 0]
  exact hw.2 s 0 le_rfl

open InteractingSLE.Certify2426 in
/-- Almost sure properties of a chord and its field, given the chord. -/
theorem ae_condKernel {P : Measure (Curve × HField)} [IsFiniteMeasure P]
    {Q : Curve × HField → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ c ∂P.map Prod.fst, ∀ᵐ g ∂P.condKernel c, Q (c, g) := by
  have h1 : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  rw [← h1] at h
  exact Measure.ae_ae_of_ae_compProd h

include hk h41 hw hM hty in
open InteractingSLE.Certify2426 in
/-- **Almost every chord of the far front with a pocket over `y`.** -/
theorem ae_front (h54 : Land54 k) (ht0 : 0 < t) {G : Set Curve} (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) :
    ∀ᵐ c ∂chordal k ((front k w y t).word k 0 0), N4_5I.Good c → Over M y c → c.rev ∉ G := by
  set b := front k w y t with hb
  have hbv : b.valid := front_valid k w y t
  have hprob := isProb_paired hk.1 b 0 0
  have hMt : -M ≤ t := by linarith [hM.pos]
  have hr := front_cum0 hk hw hty
  have hwo := N5_2.word_ordered b k y 0
  obtain ⟨Φ⟩ := nonempty_fam h41
    (IGBlueprint.Lib.N5_2Fin.ready_of_cum hwo hr)
  have hgood : ∀ᵐ ω ∂paired k (b.word k 0 0), Φ.good (shiftField y ω.2) := by
    have h1 := Φ.ae_good hk.1 hwo
    rw [← shift_law hk.1 hbv (paired_gff hk.1 hbv) y] at h1
    exact ae_of_ae_map ((measurable_shiftField y).comp measurable_snd).aemeasurable h1
  have hno := fun n : ℕ => ae_condKernel (ae_no_contact hk h41 hw hM hty hMt hG h0
    (η := 1 / ((n : ℝ) + 1)) (by positivity))
  have hpock := completed_pocket ⟨hk.1, hk.2.le⟩ (front_ready0 hk hw ht0 (y := y))
  rw [← N15_6.paired_fst hk.1 (N5_2.word_ordered b k 0 0)]
  filter_upwards [hpock, ae_condKernel hgood, ae_all_iff.2 hno] with c h1 h2 h3 hc hover hcG
  obtain ⟨p, hp, hside, hbase, s₀, hs₀, hoff⟩ := hover
  have hf0 := hp.1
  have hl1 := hp.2.2.1
  have hs₀0 : 0 < s₀ := hf0.trans_lt hs₀.1
  have hs₀1 : s₀ < 1 := hs₀.2.trans_le hl1
  obtain ⟨η₀, hη₀, hhit⟩ := pocket_hit hk h41 h54 hbv (M := M) hty hr Φ hc.1 hp hside hbase hs₀
    hoff (h1 hc.2.2.1 p hp) h2
  have hK : IsClosed (c.run '' Icc s₀ 1) :=
    (isCompact_Icc.image_of_continuousOn ((continuousOn_run c).mono fun u hu =>
      ⟨hs₀0.le.trans hu.1, hu.2⟩)).isClosed
  obtain ⟨η₁, hη₁, hstrip⟩ := strip_small hK (a := -M) (b := t) (by
    rintro x hx ⟨s, hs, he⟩
    exact hoff s hs x ⟨hx.1, by linarith [hx.2]⟩ he)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hη₀ hη₁)
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨h, hA, τ, hτ, σ, hσ, he, hbef⟩ := hhit (1 / ((n : ℝ) + 1)) hn0
    (hn.le.trans (min_le_left _ _)) _ (h3 n)
  have hσ0 : 0 < σ := hs₀0.trans hσ.1
  have hσ1 : σ < 1 := hσ.2.trans_le hl1
  have ht := tame_of_good hc
  refine hA hc.2.1 hc.2.2.1 hcG σ ⟨hσ0.le, hσ1.le⟩ τ hτ he (ht.2.2.1 σ ⟨hσ0.le, hσ1⟩)
    (ht.2.2.2.1 σ ⟨hσ0, hσ1⟩) (hoff σ ⟨hσ.1.le, hσ1.le⟩ y ⟨by linarith, le_rfl⟩)
    (fun s hs hsS => ?_) hbef
  exact disjoint_left.1 (hstrip _ (hn.le.trans (min_le_right _ _)))
    ⟨s, ⟨hσ.1.le.trans hs.1, hs.2⟩, rfl⟩ hsS

end Front

end IGBlueprint.Lib.N6_3Fin
