import IGBlueprint.Lib.N9_3FinWalks
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N9_3FinSide

/-!
# Node 9.3: the redrawn middle path, and the assembly

`redraw_bound`: a middle path redrawn between two shields is unlikely to come close to a real point
which one of the shields avoids. `tight_of`: the conclusion of node 9.3 from the facts of node 7.3 on the
two passes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk given_lint given_ae)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The closed set of points close to `x`. -/
def nearSet (x v : ℝ) : Set Sph := pt '' closedBall (x : ℂ) v

theorem measurableSet_hit (x v : ℝ) : MeasurableSet {d : Curve | ¬ Disjoint d.trace (nearSet x v)} :=
  (N4_1.measurableSet_disjoint_trace (isCompact_near x v)).compl

theorem avoid_low {k : ℝ} (hk : ordinary k) : -2 < avoid k := by
  unfold avoid; linarith [hk.1]

theorem avoid_nonpos {k : ℝ} (hk : ordinary k) : avoid k ≤ 0 := by
  unfold avoid; linarith [hk.2]

/-- The image of the shore of a side under a chart whose bank there is a shield. -/
theorem rim_shield {f : SphereMap} (hf : Emb f) (h0 : f (pt 0) = pt 0) {s : Side} {A : Curve}
    (hA : halfChord A) (hb : bank f s = A.openTrace) {p : Sph} (hp : p ∈ Rim s) : f p ∈ A.trace := by
  rcases hp with rfl | rfl | hp
  · rw [h0, ← hA.1]
    exact start_mem _
  · rw [hf.inf, ← hA.2.1]
    exact finish_mem _
  · have h1 : f p ∈ A.openTrace := hb ▸ mem_image_of_mem f hp
    exact image_mono Ioo_subset_Icc_self h1

/-- **The redrawn path near an outside point.** -/
theorem redraw_bound {k : ℝ} (hk : ordinary k) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {M L R : Curve} {s : Side} {x r : ℝ}, Middle M → Shield .left M L →
      Shield .right M R → 0 < r → Disjoint (s.select L R).trace (nearSet x r) →
      betweenLaw L R (adjLaw k (avoid k) (avoid k)) {d | ¬ Disjoint d.trace (nearSet x (η * r))} ≤
        ENNReal.ofReal ε := by
  obtain ⟨η, h1, h2, hP⟩ := piece_bound hk (B := 0) le_rfl hε
  refine ⟨η, h1, h2, fun {M L R s x r} hM hL hR hr hd => ?_⟩
  have hgood := N3_2.good_adjacent (a := avoid k) (b := avoid k) hk (avoid_low hk) (avoid_low hk)
  have htr : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), c.trace ⊆ closure half :=
    hgood.mono fun c hc => hc.2.2.2
  obtain ⟨f, hf, h0, hl, hr', he⟩ := betweenLaw_shields hk hM hL hR (avoid k) (avoid k) htr
  have hcum : ∀ (s : Side) (z : ℝ), 0 ≤ z → (Word.adjacent (avoid k) (avoid k)).cum s z = avoid k := by
    intro s z hz
    rw [N3_2.cum_adjacent_side _ _ _ hz]
    cases s <;> rfl
  have hready : (Word.adjacent (avoid k) (avoid k)).ready :=
    N5_2.ready_of_legal ⟨N3_2.ordered_adj _ _, fun s z hz => by rw [hcum s z hz]; exact avoid_low hk⟩
  have hrim : ∀ p ∈ Rim s, f p ∉ pt '' ball (x : ℂ) r := by
    intro p hp hp'
    refine disjoint_left.1 hd ?_ (image_mono ball_subset_closedBall hp')
    cases s
    · exact rim_shield hf h0 hL.chord hl hp
    · exact rim_shield hf h0 hR.chord hr' hp
  have hb := hP (w := Word.adjacent (avoid k) (avoid k)) (s := s) (Φ := f) (x := x) (r := r) hready
    (fun z hz => by rw [hcum s z hz]; exact avoid_nonpos hk) (fun z hz => (hcum s.opp z hz).ge) hf.cht hr
    (fun p _ hp => hrim p hp)
  rw [he]
  have hff : EqOn (fillChart (bk f)) f (closure half) := fill_bk hf.cont
  have hm : Measurable fun c : Curve => img (bk f, c) :=
    measurable_img.comp (measurable_const.prodMk measurable_id)
  have hcc : (fun c : Curve => c.map f) =ᵐ[adjLaw k (avoid k) (avoid k)] fun c => img (bk f, c) := by
    filter_upwards [htr] with c hc
    unfold img
    rw [ite_eq_left hc]
    exact (N17_2Chart.map_congr hc hff).symm
  unfold inChart
  rw [Measure.map_congr hcc, Measure.map_apply hm (measurableSet_hit _ _)]
  refine le_trans (measure_mono_ae ?_) hb
  filter_upwards [htr] with c hc h3
  change ¬ Disjoint (img (bk f, c)).trace _ at h3
  rw [img_trace hc, not_disjoint_iff] at h3
  obtain ⟨_, ⟨p, hp, rfl⟩, h4⟩ := h3
  rw [hff (hc hp)] at h4
  exact ⟨p, hp, h4⟩

/-- A path of a two-walled profile is a middle path. -/
theorem middle_of {p : Profile} (hp : p.one = none) {c : Curve} (h : p.isMiddle c) : Middle c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun q hq => ?_⟩
  rw [openTrace_simple h2] at hq
  have hq' := h1.2.2 hq.1
  by_contra hn
  have h4 : ∃ s : Side, q ∈ Rim s := by
    induction q using OnePoint.rec with
    | infty => exact ⟨.left, Or.inr (Or.inl rfl)⟩
    | coe z =>
      have h5 := N1_1.mem_closure_half hq'
      have h6 : z.im = 0 := by
        by_contra h7
        exact hn ⟨z, lt_of_le_of_ne h5 (Ne.symm h7), rfl⟩
      have h7 : (z : Sph) = realPt z.re := by
        show pt z = pt (z.re : ℂ)
        congr 1
        exact Complex.ext rfl (by simpa using h6)
      rcases le_total z.re 0 with h8 | h8
      · exact ⟨.left, by rw [h7]; exact rim_real (by simpa [Side.sign] using h8)⟩
      · exact ⟨.right, by rw [h7]; exact rim_real (by simpa [Side.sign] using h8)⟩
  obtain ⟨s, h5 | h5 | h5⟩ := h4
  · exact hq.2 (by rw [h5, ← h1.1]; simp)
  · exact hq.2 (by rw [h5, ← h1.2.1]; simp)
  · exact disjoint_left.1 (h3.2 s (Or.inl hp)) hq.1 h5

/-- A safe pair of walks gives a shield. -/
theorem shield_of {s : Side} {M : Curve} {W : WalkPair} (h : SafeWalks s M W) :
    Shield s M (shield W) where
  chord := h.2.1
  simple := N14_1.simple_rev h.2.2.2.1
  disj := by
    show Disjoint W.2.rev.trace _
    rw [N14_1.trace_rev_eq]
    exact h.2.2.2.2.1.mono_left subset_union_right
  sub := by
    show W.2.rev.trace ⊆ _
    rw [N14_1.trace_rev_eq]
    exact h.2.2.2.2.2.2

/-- **Node 9.3 from the facts on the two passes.** -/
theorem tight_of {k : ℝ} (hk : ordinary k) {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε)
    (H : ∀ (s : Side) (u : Wall), u.valid → Two k s u)
    (HS : ∀ (s : Side) (u : Wall) (M : Curve), u.valid → Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧ ∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → (∀ᵐ c ∂μ, p.isMiddle c) ∧ ∀ x : ℝ, x ≠ 0 →
        μ {d | ¬ Disjoint d.trace (nearSet x (η * |x|))} ≤ ENNReal.ofReal ε := by
  obtain ⟨η₁, h1, -, hS⟩ := shield_bound hk hB n (half_pos hε)
  obtain ⟨η₂, h2, -, hR⟩ := redraw_bound hk (half_pos hε)
  refine ⟨η₂ * η₁, by positivity, fun p hv hone hb μ hμ => ?_⟩
  obtain ⟨J, ⟨hJ, hold, hmid, hG1, hG2⟩, hnew⟩ := hμ
  refine ⟨hmid, fun x hx => ?_⟩
  have hreq : ∀ s, p.required s := fun s => Or.inl hone
  have hmid' : ∀ᵐ u ∂J, Middle u.old := by
    rw [← hold] at hmid
    exact (ae_of_ae_map hG1.1 hmid).mono fun u hu => middle_of hone hu
  have hK : ∀ M, p.K k M = (bufferedWalks k .left (p.wall .left) M).prod
      (bufferedWalks k .right (p.wall .right) M) := by
    intro M
    unfold Profile.K Profile.sideKernel
    rw [ite_eq_left (hreq _), ite_eq_left (hreq _)]
  have hD : ∀ S, p.redraw k S = betweenLaw S.1 S.2 (adjLaw k (avoid k) (avoid k)) := by
    intro S
    unfold Profile.redraw Profile.redrawWeight
    rw [ite_eq_left (hreq _), ite_eq_left (hreq _)]
  -- the outer side
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.opp.ray := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨.right, show 0 < (-1 : ℝ) * x by linarith⟩
    · exact ⟨.left, show 0 < (1 : ℝ) * x by linarith⟩
  have hx0 : 0 < |x| := abs_pos.2 hx
  set E : Set Curve := {d | ¬ Disjoint d.trace (nearSet x (η₂ * η₁ * |x|))} with hE
  have hEm : MeasurableSet E := measurableSet_hit _ _
  set Bad : Set Walks := {w | ¬ Disjoint (shield (s.select w.1 w.2)).trace (nearSet x (η₁ * |x|))} with hBad
  have hBm : MeasurableSet Bad := by
    have h3 : Measurable fun w : Walks => shield (s.select w.1 w.2) := by
      have h4 : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
      cases s
      · exact h4.comp measurable_fst
      · exact h4.comp measurable_snd
    exact h3 (measurableSet_hit _ _)
  -- the walks are safe and rarely bad
  have hsafe : ∀ᵐ u ∂J, IsProbabilityMeasure (p.K k u.old) ∧
      (∀ᵐ w ∂p.K k u.old, SafeWalks .left u.old w.1 ∧ SafeWalks .right u.old w.2) ∧
      p.K k u.old Bad ≤ ENNReal.ofReal (ε / 2) := by
    filter_upwards [hmid'] with u hu
    obtain ⟨p1, q1⟩ := HS .left (p.wall .left) u.old (hv.1 _) hu
    obtain ⟨p2, q2⟩ := HS .right (p.wall .right) u.old (hv.1 _) hu
    rw [hK]
    refine ⟨inferInstance, ?_, ?_⟩
    · have a1 := Measure.quasiMeasurePreserving_fst (μ := bufferedWalks k .left (p.wall .left) u.old)
        (ν := bufferedWalks k .right (p.wall .right) u.old) |>.ae q1
      have a2 := Measure.quasiMeasurePreserving_snd (μ := bufferedWalks k .left (p.wall .left) u.old)
        (ν := bufferedWalks k .right (p.wall .right) u.old) |>.ae q2
      filter_upwards [a1, a2] with w b1 b2 using ⟨b1, b2⟩
    · have hsh : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
      have key := hS (s := s) (u := p.wall s) (M := u.old) (x := x) (hv.1 s) (hb s) hu hs
        (H s _ (inSide_facts hu (hv.1 s) (hb s)).1)
      unfold shieldLaw at key
      change (Measure.map shield _) {d | ¬ Disjoint d.trace (nearSet x (η₁ * |x|))} ≤ _ at key
      rw [Measure.map_apply hsh (measurableSet_hit _ _)] at key
      have hm' := hsh (measurableSet_hit x (η₁ * |x|))
      cases s
      · have : Bad = (shield ⁻¹' {d | ¬ Disjoint d.trace (nearSet x (η₁ * |x|))}) ×ˢ univ := by
          ext w; simp [hBad, Side.select]
        rw [this, Measure.prod_prod, measure_univ, mul_one]
        exact key
      · have : Bad = univ ×ˢ (shield ⁻¹' {d | ¬ Disjoint d.trace (nearSet x (η₁ * |x|))}) := by
          ext w; simp [hBad, Side.select]
        rw [this, Measure.prod_prod, measure_univ, one_mul]
        exact key
  have hdm : AEMeasurable Update.draws J := hG1.2.1
  have hnm : AEMeasurable Update.new J := hG2.2.1
  have hJ1 : J {u | u.draws ∈ Bad} ≤ ENNReal.ofReal (ε / 2) := by
    have h3 := hG1.2.2.2.2 univ Bad MeasurableSet.univ hBm
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h3
    rw [h3]
    calc ∫⁻ u, p.K k u.old Bad ∂J ≤ ∫⁻ _, ENNReal.ofReal (ε / 2) ∂J :=
          lintegral_mono_ae (hsafe.mono fun u hu => hu.2.2)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hJ2 : J {u | u.draws ∉ Bad ∧ u.new ∈ E} ≤ ENNReal.ofReal (ε / 2) := by
    have h3 := hG2.2.2.2.2 {z | z.2 ∉ Bad} E (measurable_snd hBm.compl) hEm
    change J {u | u.draws ∉ Bad ∧ u.new ∈ E} = _ at h3
    rw [h3]
    let Λ : Curve × Walks → ℝ≥0∞ := fun z =>
      ({w | w ∉ Bad} : Set Walks).indicator (fun w => p.redraw k (shields w) E) z.2
    have hΛ0 : AEMeasurable (fun u : Update => p.redraw k (shields u.draws) E) J :=
      (Measure.measurable_coe hEm).comp_aemeasurable (hG2.2.2.1.comp_aemeasurable hG2.1)
    have hN : NullMeasurableSet {u : Update | u.draws ∉ Bad} J :=
      hdm.nullMeasurableSet_preimage hBm.compl
    have hΛ : AEMeasurable (fun u : Update => Λ (u.old, u.draws)) J := by
      have h4 : (fun u : Update => Λ (u.old, u.draws)) =
          ({u : Update | u.draws ∉ Bad}).indicator fun u => p.redraw k (shields u.draws) E := rfl
      rw [h4]
      exact hΛ0.indicator₀ hN
    have h5 : ∫⁻ u in (fun u : Update => (u.old, u.draws)) ⁻¹' {z | z.2 ∉ Bad},
        p.redraw k (shields u.draws) E ∂J = ∫⁻ u, Λ (u.old, u.draws) ∂J :=
      (lintegral_indicator₀ hN _).symm
    rw [h5, ← (given_lint hG1 hΛ).2.2]
    calc ∫⁻ u, ∫⁻ w, Λ (u.old, w) ∂p.K k u.old ∂J ≤ ∫⁻ _, ENNReal.ofReal (ε / 2) ∂J := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsafe, hmid'] with u ⟨a1, a2, _⟩ hu
          calc ∫⁻ w, Λ (u.old, w) ∂p.K k u.old ≤ ∫⁻ _, ENNReal.ofReal (ε / 2) ∂p.K k u.old := by
                refine lintegral_mono_ae ?_
                filter_upwards [a2] with w hw
                show Set.indicator _ _ w ≤ _
                by_cases hw' : w ∈ ({w | w ∉ Bad} : Set Walks)
                swap
                · rw [indicator_of_notMem hw']
                  exact bot_le
                rw [indicator_of_mem hw']
                rw [hD, hE, mul_assoc]
                refine hR (s := s) hu (shield_of hw.1) (shield_of hw.2) (by positivity) ?_
                have := not_not.1 (show ¬¬ _ from hw')
                cases s
                · exact this
                · exact this
            _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [← hnew, Measure.map_apply_of_aemeasurable hnm hEm]
  calc J (Update.new ⁻¹' E) ≤ J ({u | u.draws ∈ Bad} ∪ {u | u.draws ∉ Bad ∧ u.new ∈ E}) :=
        measure_mono fun u hu => by
          by_cases h : u.draws ∈ Bad
          · exact Or.inl h
          · exact Or.inr ⟨h, hu⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hJ1 hJ2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end IGBlueprint.Lib.N9_3Fin
