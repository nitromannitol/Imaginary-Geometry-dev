import IGBlueprint.Lib.N19_3FinCut
import IGBlueprint.Lib.N19_2Geo

/-!
# Node 19.3: the refinement step

`small_couple`: all couplings are good in a small chamber. `move_of`: the step `MoveStep` from the coupling at the cut
point `-1`; a scaling and a reflection take a cut point far from both ends to `-1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.CoupledOn (CoupledOn)
open IGBlueprint.Lib.N17_2Raw (E32)
open IGBlueprint.Lib.N19_1Rep (ccl wph chord_wph cum_wph fill_wph nonneg_wph ae_inChart inChart_comp mirror_maps)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K ε : ℝ} {m : ℕ} {g : SphereMap} {w v : Word}

/-- **A small chamber.** -/
theorem small_couple {μ₁ μ₂ : Measure Curve} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (t1 : ∀ᵐ c ∂μ₁, c.trace ⊆ cl) (t2 : ∀ᵐ c ∂μ₂, c.trace ⊆ cl) (hg : ContinuousOn g cl) {T : Set Sph}
    (hT : IsClosed T) (hm : MapsTo g cl T) (hs : sDiam T < ε) (m : ℕ) :
    CoupledOn (E32 ε m) (inChart g μ₁) (inChart g μ₂) := by
  have i1 : IsProbabilityMeasure (inChart g μ₁) :=
    (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map ccl hg t1)).2 inferInstance
  have i2 : IsProbabilityMeasure (inChart g μ₂) :=
    (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map ccl hg t2)).2 inferInstance
  have n1 : inChart g μ₁ {c | ¬c.trace ⊆ T} = 0 := ae_iff.1 (N17_2Big.ae_trace_in hg hT hm t1)
  have n2 : inChart g μ₂ {c | ¬c.trace ⊆ T} = 0 := ae_iff.1 (N17_2Big.ae_trace_in hg hT hm t2)
  refine ⟨(inChart g μ₁).prod (inChart g μ₂), ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
  refine measure_mono_null (t := {c : Curve | ¬c.trace ⊆ T} ×ˢ univ ∪ univ ×ˢ {c : Curve | ¬c.trace ⊆ T}) ?_
    (measure_union_null ?_ ?_)
  · intro p hp
    by_contra hq
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_ofPred_eq, not_or, not_not] at hq
    exact hp (Or.inr ((N17_2Glue.fd_le_sDiam hq.1 hq.2 (N17_2Far.bdd_sdist _)).trans hs.le))
  · rw [Measure.prod_prod, n1, zero_mul]
  · rw [Measure.prod_prod, n2, mul_zero]

/-! ### The cut point -/

/-- The scaling with a reflection which takes the marked point to the cut point. -/
def shift (s : Side) (a : ℝ) : SphereMap := s.select id mirror ∘ dilation a

theorem shift_cont (s : Side) {a : ℝ} (ha : 0 < a) : Continuous (shift s a) := by
  have h := N61_1.continuous_dilation ha.ne'
  cases s
  · exact h
  · exact N3_2.continuous_mirror.comp h

theorem shift_maps (s : Side) {a : ℝ} (ha : 0 < a) : MapsTo (shift s a) cl cl := by
  have h := (N16_1Fin.mob_dilation ha).closed
  cases s
  · exact h
  · exact mirror_maps.comp h

/-- The reflection in the unit circle through the exchange. -/
theorem anti_ex (z : Sph) : antiExchange z = exchange (mirror z) := N17_3Fin.anti_comm z

theorem anti_dil {a : ℝ} (ha : 0 < a) (z : Sph) : antiExchange (dilation a⁻¹ z) = dilation a (antiExchange z) := by
  induction z using OnePoint.rec with
  | infty =>
    show antiExchange pole = dilation a (antiExchange pole)
    rw [N3_2.anti_pole]
    show pt 0 = pt ((a : ℂ) * 0)
    rw [mul_zero]
  | coe z =>
    rw [anti_ex, anti_ex]
    have h1 : mirror (dilation a⁻¹ (z : Sph)) = dilation a⁻¹ (mirror (z : Sph)) := by
      show pt (-(star (((a⁻¹ : ℝ) : ℂ) * z))) = pt (((a⁻¹ : ℝ) : ℂ) * -(star z))
      congr 1
      simp
    rw [h1, ← N17_2Rev.dilation_exchange ha]

theorem anti_mirror (z : Sph) : antiExchange (mirror z) = mirror (antiExchange z) := by
  rw [anti_ex, anti_ex, N16_2.exchange_mirror]

theorem anti_shift (s : Side) {a : ℝ} (ha : 0 < a) (z : Sph) :
    antiExchange (shift s a⁻¹ z) = shift s a (antiExchange z) := by
  cases s
  · exact anti_dil ha z
  · show antiExchange (mirror (dilation a⁻¹ z)) = mirror (dilation a (antiExchange z))
    rw [anti_mirror, anti_dil ha]

theorem chord_shift (s : Side) {a : ℝ} (ha : 0 < a) (hK : 0 < K) (hw : w.ordered) :
    chordal K w = inChart (shift s a) (chordal K (wph s a w)) := by
  have h1 := N3_2.ae_trace hK (N19_1Rep.ordered_wph (s := s) ha hw)
  have hm := N16_1Fin.mob_dilation ha
  rw [chord_wph (s := s) ha hK hw]
  refine inChart_comp h1 hm.cont.continuousOn hm.closed ?_
  cases s
  · exact continuousOn_id
  · exact N3_2.continuous_mirror.continuousOn

theorem star_trace {μ : Measure Curve} (h : ∀ᵐ c ∂μ, c.trace ⊆ cl) : ∀ᵐ c ∂μ.map starPath, c.trace ⊆ cl := by
  refine (ae_map_iff N3_2.measurable_starPath.aemeasurable
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 (h.mono fun c hc => ?_)
  show (c.rev.map antiExchange).trace ⊆ cl
  rw [N6_3Fin.map_trace_of N3_2.continuous_antiExchange]
  rintro _ ⟨z, hz, rfl⟩
  exact N3_2.mapsTo_antiExchange (N17_2Raw.trace_rev_subset isClosed_closure hc hz)

/-- The reversal of the scaled path. -/
theorem star_shift (s : Side) {a : ℝ} (ha : 0 < a) {μ : Measure Curve} (h : ∀ᵐ c ∂μ, c.trace ⊆ cl) :
    (inChart (shift s a⁻¹) μ).map starPath = inChart (shift s a) (μ.map starPath) := by
  have c1 := shift_cont s ha
  have c2 := shift_cont s (inv_pos.2 ha)
  have m1 : Measurable fun c : Curve => c.map (shift s a) := N61_1.measurable_cmap c1
  have m2 : Measurable fun c : Curve => c.map (shift s a⁻¹) := N61_1.measurable_cmap c2
  unfold inChart
  rw [Measure.map_map N3_2.measurable_starPath m2, Measure.map_map m1 N3_2.measurable_starPath]
  refine Measure.map_congr (h.mono fun c hc => ?_)
  show (c.map (shift s a⁻¹)).rev.map antiExchange = (c.rev.map antiExchange).map (shift s a)
  rw [N3_2.rev_map ccl hc c2.continuousOn, N15_8Fin.map_comp c2 N3_2.continuous_antiExchange,
    N15_8Fin.map_comp N3_2.continuous_antiExchange c1]
  exact congrArg _ (funext fun z => anti_shift s ha z)

theorem mate_shift (s : Side) {a : ℝ} (ha : 0 < a) (h : Mate K w v) : Mate K (wph s a⁻¹ w) (wph s a v) := by
  have hb := inv_pos.2 ha
  obtain ⟨J, hJ, hr⟩ := h.read
  refine ⟨fill_wph hb h.fillL, nonneg_wph hb h.posL, fill_wph ha h.fillR, nonneg_wph ha h.posR, {r | a * r ∈ J},
    hJ.preimage (mul_right_injective₀ ha.ne').injOn, fun t r h0 hn => ?_⟩
  rw [cum_wph ha, cum_wph hb, hr _ _ (mul_pos ha h0) hn, mul_inv]

theorem nice_shift (s : Side) {a : ℝ} (ha : 0 < a) (hg : Nice g) : Nice (g ∘ shift s a) := by
  have h := N17_3Fin.mob_strip (N16_1Fin.mob_dilation ha)
  cases s
  · exact nice_comp hg h Subset.rfl
  · have h1 : Nice ((g ∘ mirror) ∘ dilation a) := nice_comp (nice_mirror hg) h Subset.rfl
    exact h1

/-- **The step at an arbitrary cut point.** -/
theorem cut_at (cut : CutStep) (hK : 8 ≤ K) (hε : 0 < ε) (hC : Close K ε m) (hM : Mate K w v) (hg : Nice g) {t : ℝ}
    (ht : t ≠ 0) (f1 : ε / 32 ≤ sdist (g (realPt t)) (g (pt 0))) (f2 : ε / 32 ≤ sdist (g (realPt t)) (g pole)) :
    CoupledOn (E32 ε (m + 1)) (inChart g ((chordal K w).map starPath)) (inChart g (chordal K v)) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨s, a, ha, e1⟩ : ∃ s : Side, ∃ a : ℝ, 0 < a ∧ shift s a (realPt (-1)) = realPt t := by
    rcases ht.lt_or_gt with h | h
    · refine ⟨.left, -t, neg_pos.2 h, ?_⟩
      show dilation (-t) (realPt (-1)) = _
      rw [N61_1.dilation_realPt]; congr 1; ring
    · refine ⟨.right, t, h, ?_⟩
      show mirror (dilation t (realPt (-1))) = _
      rw [N61_1.dilation_realPt, N5_4.mirror_realPt]; congr 1; ring
  have e2 : shift s a (pt 0) = pt 0 := by
    have h : dilation a (pt 0) = pt 0 := by show pt ((a : ℂ) * 0) = _; rw [mul_zero]
    cases s
    · exact h
    · show mirror (dilation a (pt 0)) = _
      rw [h, N5_4.mirror_pt_zero]
  have e3 : shift s a pole = pole := by cases s <;> rfl
  have hM' := mate_shift s ha hM
  have hgc := nice_cont hg
  have c1 := (shift_cont s ha).continuousOn (s := cl)
  have m1 := shift_maps s ha
  have t1 := N3_2.ae_trace hK0 hM'.fillL.1.1
  have t2 := N3_2.ae_trace hK0 hM'.fillR.1.1
  have h := cut K hK ε hε m hC _ _ hM' _ (nice_shift s ha hg) (by
      show ε / 32 ≤ sdist (g (shift s a _)) (g (shift s a _)); rw [e1, e2]; exact f1) (by
      show ε / 32 ≤ sdist (g (shift s a _)) (g (shift s a _)); rw [e1, e3]; exact f2)
  rw [← inChart_comp (star_trace t1) c1 m1 hgc, ← inChart_comp t2 c1 m1 hgc, ← star_shift s ha t1,
    ← chord_shift s ha hK0 hM.fillR.1.1, ← chord_shift s (inv_pos.2 ha) hK0 hM.fillL.1.1] at h
  exact h

/-- A far cut point, in the chart or in its mirror image. -/
theorem far_point {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) (hU : U ⊆ half) (hε : 0 < ε)
    (hd : ε ≤ sDiam (closure U)) :
    ∃ t : ℝ, t ≠ 0 ∧ ε / 32 ≤ sdist (f (realPt t)) (f (pt 0)) ∧ ε / 32 ≤ sdist (f (realPt t)) (f pole) := by
  obtain ⟨t, h0, -, h1, h2⟩ := N19_2.exists_far_real (r := ε / 28) (r' := ε / 32) hf hU (by linarith) (by linarith)
    (by linarith) hd finite_empty
  exact ⟨t, h0, by rw [hf.1.2.1]; exact h1, by rw [hf.1.2.2]; exact h2⟩

/-- **The refinement step.** -/
theorem move_of (cut : CutStep) : MoveStep := by
  intro K hK ε hε m hC w v hM g hg
  have hK0 : 0 < K := by linarith
  have hgc := nice_cont hg
  have t1 := N3_2.ae_trace hK0 hM.fillL.1.1
  have t2 := N3_2.ae_trace hK0 hM.fillR.1.1
  have i1 : IsProbabilityMeasure (chordal K w) := StageLaw.isProbabilityMeasure_chordal hK0 hM.fillL.1.1
  have i2 : IsProbabilityMeasure (chordal K v) := StageLaw.isProbabilityMeasure_chordal hK0 hM.fillR.1.1
  have i3 : IsProbabilityMeasure ((chordal K w).map starPath) :=
    (Measure.isProbabilityMeasure_map_iff N3_2.measurable_starPath.aemeasurable).2 inferInstance
  have hgm : ∀ z, (g ∘ mirror) (mirror z) = g z := fun z => congrArg g (N1_1.mirror_mirror z)
  have hcl : ∀ {f : SphereMap} {U : Region} {x y : Sph}, StripChart f U x y → MapsTo f cl (closure U) :=
    fun {f U x y} hf => by
      have h := (hf.1.1.1.2.2.1.mapsTo.mono_right subset_closure).closure_of_continuousOn hf.1.1.2
      rwa [closure_closure] at h
  obtain ⟨U, x, y, hU, h | h⟩ := id hg
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · exact small_couple (star_trace t1) t2 hgc isClosed_closure (hcl h) hs _
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      exact cut_at cut hK hε hC hM hg h0 f1 f2
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · refine small_couple (star_trace t1) t2 hgc isClosed_closure (fun z hz => ?_) hs _
      rw [← hgm z]; exact hcl h (mirror_maps hz)
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      refine cut_at cut hK hε hC hM hg (t := -t) (neg_ne_zero.2 h0) ?_ ?_
      · rw [← N5_4.mirror_realPt]
        have e : g (pt 0) = (g ∘ mirror) (pt 0) := (congrArg g N5_4.mirror_pt_zero).symm
        rw [e]; exact f1
      · rw [← N5_4.mirror_realPt]; exact f2

end IGBlueprint.Lib.N19_3Fin
