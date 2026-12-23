import IGBlueprint.Lib.N43_4FinJfr
import IGBlueprint.Lib.N43_4FinPrT

/-!
# Node 43.4: a contact of the second arc, read in the slit

`slit_crit`: the cumulatives of the outgoing word exceed `crit k`. `chart_zero`, `chart_real_inj`: the chart on the real points.
`cover_onto`: a curve which is covered by the image of a simple curve and has its ends is the whole image. `Acc`: a contact at which the
earlier contacts accumulate, in rational times, and `measurableSet_acc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Cho
open IGBlueprint.Lib.N43_3Fin.Rst (pre_M)
open IGBlueprint.Lib.N43_3Fin.Joi (preC preC_real chart_pt)

local notation "𝕀" => unitInterval

variable {a : ArmInput} {l : ArmSlit}

/-- **The cumulatives of the outgoing word** exceed the critical value. -/
theorem slit_crit (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (h : Arc a) (hl : l.valid a) (hs : (l.steps a).valid) (e : Side) (x : ℝ) :
    crit a.k < (l.word a).cum e |x| := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hk0 : 0 < a.k := (dual_flowing hK).1.1
  have hk2 : a.k ≤ 2 := (dual_flowing hK).2
  have hkK : a.k * a.K = 16 := div_mul_cancel₀ _ (by linarith : a.K ≠ 0)
  have hM1 := seed_pos P
  have hM2 := seed_lt P
  have hM3 := other_lt P
  have hrd : ∀ e x, 0 < a.k * (2 + a.w.cum e |x|) ∧ a.k * (2 + a.w.cum e |x|) < 8 := fun e x => by
    have h1 := hw.1.2 e |x| (abs_nonneg x)
    have h2 := hw.2 e |x| (abs_nonneg x)
    unfold avoid at h2
    exact ⟨mul_pos hk0 (by linarith), by nlinarith⟩
  have hr : 0 ≤ |x| := abs_nonneg x
  unfold crit
  cases e
  · obtain ⟨t, h1, h2⟩ := ((word_left hk0 hs hr).and self_mem_nhdsWithin).exists
    have h2' : t < -|x| := h2
    have := hrd .right (l.realAt t)
    rw [h1, cum1 P (by linarith)]; linarith
  · rcases lt_or_ge |x| (l.M l.seed) with h0 | h0
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hs hr).and (Ioo_mem_nhdsGT h0)).exists
      rw [h1, cum2 (hr.trans_lt h2.1) h2.2]; linarith
    rcases lt_or_ge |x| (l.M l.other) with h3 | h3
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hs hr).and (Ioo_mem_nhdsGT h3)).exists
      rw [h1, cum3 P (h0.trans_lt h2.1) h2.2]; linarith
    rcases lt_or_ge |x| l.q with h4 | h4
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hs hr).and (Ioo_mem_nhdsGT h4)).exists
      have := hrd .right (l.realAt t)
      rw [h1, cum4 P (h3.trans_lt h2.1) h2.2]; linarith
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hs hr).and self_mem_nhdsWithin).exists
      have := hrd .left (l.realAt t)
      rw [h1, cum5 P (h4.trans_lt h2)]; linarith

/-- The start of the stage goes to the landing point. -/
theorem chart_zero (h : Arc a) (hl : l.valid a) : l.chart (realPt 0) = realPt a.x := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hq := q_pos P
  have e : pre l 0 = 0 := by unfold pre ArmSlit.q; rw [sub_zero, ← inv_neg, inv_inv]; ring
  have h1 := chart_pt hf (ofReal_Hbar 0) (by exact_mod_cast hq.ne : ((0 : ℝ) : ℂ) ≠ l.q)
  rw [preC_real, e, P.at0] at h1
  exact h1

/-- A real point of the boundary, or infinity. -/
theorem frontier_real {q : Sph} (hq : q ∈ frontier half) : q = pole ∨ ∃ r : ℝ, q = realPt r := by
  induction q using OnePoint.rec with
  | infty => exact .inl rfl
  | coe y =>
    right
    have hy0 : 0 ≤ y.im := N9_4Fin.mem_shut.1 (frontier_subset_closure hq)
    have hy : y.im = 0 := by
      by_contra hn
      exact frontier_not hq ⟨y, lt_of_le_of_ne hy0 (Ne.symm hn), rfl⟩
    exact ⟨y.re, congrArg pt (Complex.ext (by simp) (by simpa using hy))⟩

theorem chart_q (h : Arc a) (hl : l.valid a) : l.chart (realPt l.q) = pole := by
  show l.f (translate l.opening (exchange (pt ((l.q : ℂ) + -(l.q : ℂ))))) = _
  rw [add_neg_cancel, N6_3.exchange_zero]
  exact hl.2.1

theorem chart_pole (hl : l.valid a) : l.chart pole = pt 0 := by
  show l.f (translate l.opening (exchange (translate (-(l.q : ℂ)) pole))) = _
  rw [show translate (-(l.q : ℂ)) pole = pole from rfl, N6_3.exchange_pole]
  show l.f (pt (0 + (l.opening : ℂ))) = _
  rw [zero_add]; exact hl.2.2.2.2.2.2.2.2.1

/-- **The chart is injective on the real points** apart from the landing point. -/
theorem chart_real_inj (h : Arc a) (hl : l.valid a) {q : Sph} (hq : q ∈ frontier half) {c y : ℝ} (hy : y ≠ a.x) (hy0 : y ≠ 0)
    (hc : l.chart (realPt c) = realPt y) (e : l.chart q = realPt y) : q = realPt c := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hval : ∀ r : ℝ, l.chart (realPt r) = realPt y → Φ (pre l r) = y := fun r hr => by
    have hrq : (r : ℂ) ≠ l.q := fun e' => by
      have e2 : r = l.q := by exact_mod_cast e'
      rw [e2, chart_q h hl] at hr
      exact OnePoint.coe_ne_infty _ hr.symm
    have h1 := chart_pt hf (ofReal_Hbar r) hrq
    rw [preC_real] at h1
    exact OnePoint.coe_injective (h1.symm.trans hr)
  rcases frontier_real hq with rfl | ⟨r, rfl⟩
  · rw [chart_pole hl] at e
    have h3 : (0 : ℂ) = (y : ℂ) := OnePoint.coe_injective e
    exact absurd (by exact_mod_cast h3.symm) hy0
  · have h1 := P.injO y (by simp) (by exact_mod_cast hy) _ _ (hval r e) (hval c hc)
    rw [← M_pre (l := l) (t := r), h1, M_pre]

/-- **A curve covered by the image of a simple curve** which has both ends of the image is the image. -/
theorem cover_onto {f : SphereMap} (hf : ContinuousOn f (closure half)) {C R : Curve} (hC : C.Simple) (hCs : C.trace ⊆ closure half)
    (hi : InjOn f C.trace) (hR : R.trace ⊆ f '' C.trace) (h0 : f C.start ∈ R.trace) (h1 : f C.finish ∈ R.trace) :
    f '' C.trace ⊆ R.trace := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hsub : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → C.run '' Icc u v ⊆ C.trace := fun u v hu hv => image_mono (Icc_subset_Icc hu hv)
  have hcl : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → IsClosed (f '' (C.run '' Icc u v)) := fun u v hu hv =>
    ((isCompact_Icc.image (cont C)).image_of_continuousOn (hf.mono ((hsub u v hu hv).trans hCs))).isClosed
  have hpre : IsPreconnected R.trace := isPreconnected_Icc.image _ (cont R).continuousOn
  obtain ⟨y, hy, ⟨_, ⟨s, hs, rfl⟩, e1⟩, _, ⟨s', hs', rfl⟩, e2⟩ := isPreconnected_closed_iff.1 hpre _ _ (hcl 0 t le_rfl ht.2) (hcl t 1 ht.1 le_rfl)
    (by
      rw [← image_union, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]; exact hR)
    ⟨_, h0, _, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩, rfl⟩ ⟨_, h1, _, ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩, rfl⟩
  have ms : s ∈ 𝕀 := ⟨hs.1, hs.2.trans ht.2⟩
  have ms' : s' ∈ 𝕀 := ⟨ht.1.trans hs'.1, hs'.2⟩
  have h3 := hC ms ms' (hi ⟨s, ms, rfl⟩ ⟨s', ms', rfl⟩ (e1.trans e2.symm))
  have h4 : s = t := le_antisymm hs.2 (h3 ▸ hs'.1)
  rw [← h4, e1]; exact hy

/-! ### An accumulating contact in rational times -/

/-- `R` ends at a contact of `T`, not one of the ends, and the earlier contacts accumulate there. -/
def Acc (T R : Curve) : Prop :=
  R.finish ∈ T.trace ∧ R.finish ≠ T.finish ∧ R.finish ≠ realPt 0 ∧ R.finish ≠ pole ∧
    ∀ r : ℚ, (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 → R.finish ∉ (T.part 0 r).trace →
      ∃ p q : ℚ, ((r : ℝ) < p ∧ (p : ℝ) < q ∧ (q : ℝ) < 1) ∧ R.finish ∉ (T.part 0 q).trace ∧ ¬ T.run '' Icc (p : ℝ) q ⊆ half

/-- The claim on the two curves: at such a contact they have met. -/
def Mtc (v : ℂ) (T R : Curve) : Prop := Acc T R → pt v ∈ T.trace ∨ ¬ Disjoint R.openTrace T.trace

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM in
theorem measurableSet_acc : MeasurableSet {p : Curve × Curve | Acc p.1 p.2} := by
  have hf : Measurable fun p : Curve × Curve => p.2.finish := N43_3Fin.measurable_finish.comp measurable_snd
  have h1 : ∀ r : ℝ, MeasurableSet {p : Curve × Curve | p.2.finish ∈ (p.1.part 0 r).trace} := fun r =>
    measurableSet_mem_trace.preimage (hf.prodMk ((measurable_partAt 0 r).comp measurable_fst))
  have h2 : MeasurableSet {p : Curve × Curve | p.2.finish ∈ p.1.trace} := measurableSet_mem_trace.preimage (hf.prodMk measurable_fst)
  have h3 : MeasurableSet {p : Curve × Curve | p.2.finish ≠ p.1.finish} :=
    (measurableSet_eq_fun hf (N43_3Fin.measurable_finish.comp measurable_fst)).compl
  have h4 : ∀ x : Sph, MeasurableSet {p : Curve × Curve | p.2.finish ≠ x} := fun x =>
    (measurableSet_eq_fun hf measurable_const).compl
  refine h2.inter (h3.inter ((h4 _).inter ((h4 _).inter ?_)))
  have e : {p : Curve × Curve | ∀ r : ℚ, (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 → p.2.finish ∉ (p.1.part 0 r).trace →
      ∃ x q : ℚ, ((r : ℝ) < x ∧ (x : ℝ) < q ∧ (q : ℝ) < 1) ∧ p.2.finish ∉ (p.1.part 0 q).trace ∧ ¬ p.1.run '' Icc (x : ℝ) q ⊆ half} =
      ⋂ r : ℚ, {p | (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 → p.2.finish ∉ (p.1.part 0 r).trace → p ∈ ⋃ x : ℚ, ⋃ q : ℚ,
        {p : Curve × Curve | ((0 : ℝ) ≤ r ∧ (r : ℝ) < x ∧ (x : ℝ) < q ∧ (q : ℝ) < 1) ∧ p.2.finish ∉ (p.1.part 0 q).trace ∧
          ¬ p.1.run '' Icc (x : ℝ) q ⊆ half}} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    refine forall_congr' fun r => forall_congr' fun h5 => forall_congr' fun _ => exists_congr fun x => exists_congr fun q => ?_
    exact ⟨fun h => ⟨⟨h5.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  change MeasurableSet {p : Curve × Curve | ∀ r : ℚ, _}
  rw [e]
  refine MeasurableSet.iInter fun r => ?_
  have h5 : MeasurableSet (⋃ x : ℚ, ⋃ q : ℚ,
        {p : Curve × Curve | ((0 : ℝ) ≤ r ∧ (r : ℝ) < x ∧ (x : ℝ) < q ∧ (q : ℝ) < 1) ∧ p.2.finish ∉ (p.1.part 0 q).trace ∧
          ¬ p.1.run '' Icc (x : ℝ) q ⊆ half}) := by
    refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun q => ?_
    by_cases hh : (0 : ℝ) ≤ r ∧ (r : ℝ) < x ∧ (x : ℝ) < q ∧ (q : ℝ) < 1
    · exact (MeasurableSet.const _).inter ((h1 q).compl.inter
        (measurable_fst (measurable_in_half x q (hh.1.trans hh.2.1.le) hh.2.2.1.le hh.2.2.2.le)).compl)
    · convert MeasurableSet.empty
      exact eq_empty_of_forall_notMem fun p hp => hh hp.1
  exact (MeasurableSet.const _).imp ((h1 r).compl.imp h5)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM in
theorem measurableSet_mtc (v : ℂ) : MeasurableSet {p : Curve × Curve | Mtc v p.1 p.2} :=
  measurableSet_acc.imp ((measurableSet_mem_trace.preimage (measurable_const.prodMk measurable_fst)).union
    (N14_1.measurableSet_disjoint_openTrace.preimage (measurable_snd.prodMk measurable_fst)).compl)

end IGBlueprint.Lib.N43_4Fin
