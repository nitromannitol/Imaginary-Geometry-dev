import IGBlueprint.Lib.N77_3FinFirstStg

/-!
# Node 77.3, first clause: domination on either side

`side_low`: `stage_low` for a missing interval on the side `s.opp`, with the condition on the words given by their
partial sums. `gap_word`: for a legal word `v` with total weight zero on the side `s.opp`, all of whose marks on that
side lie in the missing interval, there is a word with one mark on that side whose chord is dominated in this way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N8_1Fin (reO reO_apply mvM)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_sq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {s : Side} {F : SphereMap} {a b k : ℝ}

theorem side_nonneg {v : Word} (hv : v.ordered) {e : Side} {m : ℝ × ℝ} (hm : m ∈ v.atSide e) :
    0 ≤ e.sign * m.1 := by
  cases e
  · have h1 := N14_1.left_nonpos hv (show m ∈ v.left from hm)
    simp only [Side.sign]
    linarith
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show m ∈ v.right from hm)
    have h1 : 0 ≤ v.xR i := hv.2.2.2 i
    have h2 : v.xR i = m.1 := congrArg Prod.fst hi
    simp only [Side.sign]
    linarith

theorem abs_side {e : Side} {x : ℝ} (h : 0 ≤ e.sign * x) : |x| = e.sign * x := by
  cases e
  · simp only [Side.sign, neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)
  · simp only [Side.sign, one_mul] at h ⊢
    exact abs_of_nonneg h

/-- The heights off the marks, by partial sums. -/
theorem heights_cum {w : Word} (hw : w.ordered) {e : Side} {x : ℝ} (hx : x ∈ e.ray) (hm : x ∉ w.marks) :
    w.heights k x = e.sign * lam k * (1 + w.cum e |x|) := by
  have hx' : 0 < e.sign * x := hx
  have hn : ∀ m ∈ w.atSide e, m.1 ≠ x := fun m h1 h2 => hm ((N7_1H.mem_marks w x).2 (by
    cases e
    · exact .inr (.inl ⟨m, h1, h2⟩)
    · exact .inr (.inr ⟨m, h1, h2⟩)))
  rw [N7_3Fin.heights_side e w hx' hn, N14_1.cum_list']
  congr 3
  refine List.map_congr_left fun m hm' => ?_
  rw [abs_side (side_nonneg hw hm'), abs_side hx'.le]

theorem mem_marks_sw (w : Word) (s : Side) (x : ℝ) : x ∈ (sw s w).marks ↔ s.opp.sign * x ∈ w.marks := by
  cases s
  · simp [sw, Side.opp, Side.sign]
  · rw [N7_1H.mem_marks, N7_1H.mem_marks]
    simp only [sw, Word.swap, Side.opp, Side.sign, List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨m, hm, rfl⟩, h⟩ | ⟨_, ⟨m, hm, rfl⟩, h⟩)
      · exact .inl (by rw [h]; simp)
      · exact .inr (.inr ⟨m, hm, by simp only at h; linarith⟩)
      · exact .inr (.inl ⟨m, hm, by simp only at h; linarith⟩)
    · rintro (h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩)
      · exact .inl (by linarith)
      · exact .inr (.inr ⟨_, ⟨m, hm, rfl⟩, by simp only; linarith⟩)
      · exact .inr (.inl ⟨_, ⟨m, hm, rfl⟩, by simp only; linarith⟩)

theorem cum_sw (w : Word) (s e : Side) (r : ℝ) :
    (sw s w).cum e r = w.cum (match s with | .left => e | .right => e.opp) r := by
  cases s
  · rfl
  · exact N5_4.cum_swap w e r

/-- The path read through a reflection. -/
theorem trace_fl {c : Curve} (hc : c.trace ⊆ closure half) (s : Side) : (c.map (fl s)).trace = fl s '' c.trace :=
  trace_map_on cpt_half hc (fl_cont s).continuousOn

/-- **Domination, for a gap on the side opposite to `s`.** -/
theorem side_low (hk : ordinary k) {T : ℝ ≃o ℝ} (hF : Inc s F T a b) {w v : Word} (hw : w.legal) (hv : v.legal)
    (h : ∀ y ∉ Gap s a b, y ≠ 0 → (y ∈ w.marks ↔ T y ∈ v.marks) ∧ ∀ e : Side, y ∈ e.ray →
      w.cum e |y| = v.cum e |T y|)
    (hoff : ∀ᵐ c ∂chordal k w, ∀ y, a ≤ s.opp.sign * y → realPt y ∉ c.trace) :
    (chordal k w).map (fun c => c.map F) ≪ chordal k v := by
  have hσ : s.opp.sign * s.opp.sign = 1 := sign_sq _
  have hgood := N5_3Fin.legal_good hk hw
  have hT : ∀ y : ℝ, ∀ e : Side, y ∈ e.ray → T y ∈ e.ray := by
    intro y e hy
    have hy' : 0 < e.sign * y := hy
    show 0 < e.sign * T y
    cases e
    · simp only [Side.sign, neg_one_mul] at hy' ⊢
      have := T.strictMono (show y < 0 by linarith)
      rw [hF.zero] at this; linarith
    · simp only [Side.sign, one_mul] at hy' ⊢
      have := T.strictMono hy'
      rwa [hF.zero] at this
  have key := stage_low hk hF.incl (w := sw s w) (v := sw s v) (sw_legal hw s) (sw_legal hv s) (fun x hx => by
    set y := s.opp.sign * x with hy
    have hxy : x = s.opp.sign * y := by rw [hy, ← mul_assoc, hσ, one_mul]
    have hyG : y ∉ Gap s a b := by
      show s.opp.sign * y ∉ Icc a b
      rwa [← hxy]
    have e1 : rl (fl s ∘ F ∘ fl s) x = s.opp.sign * T y := by
      have h1 : (fl s ∘ F ∘ fl s) (realPt x) = realPt (s.opp.sign * T y) := by
        simp only [Function.comp_apply]
        rw [fl_realO, ← hy, hF.real y hyG, fl_realO]
      unfold rl
      rw [h1]; rfl
    rw [e1, mem_marks_sw, mem_marks_sw, ← mul_assoc, hσ, one_mul, ← hy]
    by_cases hy0 : y = 0
    · have h2 : (0 : ℝ) ∈ w.marks := (N7_1H.mem_marks w 0).2 (.inl rfl)
      have h3 : (0 : ℝ) ∈ v.marks := (N7_1H.mem_marks v 0).2 (.inl rfl)
      rw [hy0, hF.zero]
      exact ⟨⟨fun _ => h3, fun _ => h2⟩, fun h4 => (h4 h2).elim⟩
    · obtain ⟨h1, h2⟩ := h y hyG hy0
      refine ⟨h1, fun h3 => ?_⟩
      obtain ⟨e, he⟩ : ∃ e : Side, y ∈ e.ray := by
        rcases lt_or_gt_of_ne hy0 with h4 | h4
        · exact ⟨.left, by show 0 < Side.left.sign * y; simp [Side.sign, h4]⟩
        · exact ⟨.right, by show 0 < Side.right.sign * y; simpa [Side.sign] using h4⟩
      have h5 := h2 e he
      have hT' := hT y e he
      have m1 : x ∉ (sw s w).marks := by rw [mem_marks_sw, ← hy]; exact h3
      have m2 : s.opp.sign * T y ∉ (sw s v).marks := by
        rw [mem_marks_sw, ← mul_assoc, hσ, one_mul]; exact fun h6 => h3 (h1.2 h6)
      have a1 : |x| = |y| := by rw [hy, abs_mul]; cases s <;> simp [Side.opp, Side.sign]
      have a2 : |s.opp.sign * T y| = |T y| := by rw [abs_mul]; cases s <;> simp [Side.opp, Side.sign]
      cases s
      · rw [heights_cum (sw_ordered hw.1 _) (e := e) (by rw [hxy]; simpa [Side.opp, Side.sign] using he) m1,
          heights_cum (sw_ordered hv.1 _) (e := e) (by simpa [Side.opp, Side.sign] using hT') m2, a1, a2, cum_sw,
          cum_sw, h5]
      · have hr : ∀ {z : ℝ}, z ∈ e.ray → Side.right.opp.sign * z ∈ e.opp.ray := fun {z} hz => by
          have hz' : 0 < e.sign * z := hz
          show 0 < e.opp.sign * (Side.right.opp.sign * z)
          rw [sign_opp e]
          have e3 : -e.sign * (Side.right.opp.sign * z) = e.sign * z := by simp only [Side.opp, Side.sign]; ring
          rw [e3]; exact hz'
        rw [heights_cum (sw_ordered hw.1 _) (e := e.opp) (by rw [hxy]; exact hr he) m1,
          heights_cum (sw_ordered hv.1 _) (e := e.opp) (hr hT') m2, a1, a2, cum_sw, cum_sw]
        simp only
        rw [show e.opp.opp = e by cases e <;> rfl, h5]) (by
    rw [chordal_sw hk.1 hw.1 s]
    have hm : Measurable fun c : Curve => c.map (fl s) :=
      (N17_2Chart.continuous_mapCurve (fl_cont s)).measurable
    have hms : MeasurableSet {c : Curve | ∀ x, a ≤ x → realPt x ∉ c.trace} := by
      have e : {c : Curve | ∀ x, a ≤ x → realPt x ∉ c.trace} =
          ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' Icc a n)} := by
        ext c
        simp only [mem_ofPred, mem_iInter]
        constructor
        · rintro h n
          refine disjoint_left.2 ?_
          rintro _ hy ⟨x, hx, rfl⟩
          exact h x hx.1 hy
        · intro h x hx hx'
          obtain ⟨n, hn⟩ := exists_nat_ge x
          exact disjoint_left.1 (h n) hx' ⟨x, ⟨hx, hn⟩, rfl⟩
      rw [e]
      exact MeasurableSet.iInter fun n => N6_3Fin.measurableSet_miss
        (N15_4Fin.isClosed_realPt isCompact_Icc)
    refine (ae_map_iff hm.aemeasurable hms).2 ?_
    filter_upwards [hgood, hoff] with c h1 h2 x hx hx'
    rw [trace_fl h1.2.2.2] at hx'
    obtain ⟨p, hp, he⟩ := hx'
    have hp' : p = realPt (s.opp.sign * x) := by rw [← fl_realO, ← he, fl_fl]
    exact h2 _ (by rw [← mul_assoc, hσ, one_mul]; exact hx) (hp' ▸ hp))
  -- undo the reflection
  have hm : Measurable fun c : Curve => c.map (fl s) :=
    (N17_2Chart.continuous_mapCurve (fl_cont s)).measurable
  have hF' : ContinuousOn (fl s ∘ F ∘ fl s) (closure half) := hF.incl.cont
  have e : (chordal k w).map (fun c => c.map F) =
      ((chordal k (sw s w)).map fun c => c.map (fl s ∘ F ∘ fl s)).map fun c => c.map (fl s) := by
    have h1 : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half := hgood.mono fun c h => h.2.2.2
    have hsub : ∀ {c : Curve}, c.trace ⊆ closure half → (c.map (fl s)).trace ⊆ closure half := by
      intro c hc
      rw [trace_fl hc]
      rintro _ ⟨x, hx, rfl⟩
      exact fl_closed s (hc hx)
    have h7 : ∀ᵐ c ∂(chordal k w).map (fun c => c.map (fl s)), c.trace ⊆ closure half :=
      (ae_map_iff hm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
        (h1.mono fun c hc => hsub hc)
    have hm2 := N17_2Chart.aemeasurable_map cpt_half hF' h7
    rw [chordal_sw hk.1 hw.1 s, AEMeasurable.map_map_of_aemeasurable hm2 hm.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hm2.comp_aemeasurable hm.aemeasurable)]
    refine Measure.map_congr ?_
    filter_upwards [h1] with c hc
    simp only [Function.comp_apply]
    rw [N17_2Chart.map_map cpt_half cpt_half hc (fl_cont s).continuousOn (fl_closed s) hF',
      N17_2Chart.map_map cpt_half isCompact_univ hc (hF'.comp (fl_cont s).continuousOn (fl_closed s))
        (mapsTo_univ _ _) (fl_cont s).continuousOn, unconj]
  rw [e]
  have h8 := key.map hm
  rw [chordal_sw hk.1 hv.1 s, Measure.map_map hm hm] at h8
  have h9 : (fun c : Curve => c.map (fl s)) ∘ (fun c : Curve => c.map (fl s)) = id := by
    funext c
    show (c.map (fl s)).map (fl s) = c
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (fl_cont s).continuousOn
      (mapsTo_univ _ _) (fl_cont s).continuousOn]
    have : fl s ∘ fl s = id := funext (fl_fl s)
    rw [this, N1_1.map_id]
  rwa [h9, Measure.map_id] at h8

end IGBlueprint.Lib.N77_3Fin.Sup
