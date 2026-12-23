import IGBlueprint.Lib.N62_5FinMen
import IGBlueprint.Lib.N62_1FinMrk

/-!
# Node 62.5: the landing index and the seam are read from the field

On the two banks of the slit the unzipped field has two different boundary values, which are fixed by the landing index. `rec_meas`: hence
the index and the seam are measurable functions of the field and of the corners.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib

/-- A test over an interval of the line, with total mass one. -/
theorem exists_test {a b : ℝ} (hab : a < b) : ∃ Φ : PlaneTest, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ H ∧ Complex.re '' K ⊆ Ioo a b ∧
    tsupport Φ ⊆ K ∧ (∫ w, Φ w) = 1 := by
  set c : ℂ := (((a + b) / 2 : ℝ) : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I with hc
  have hre : c.re = (a + b) / 2 := by simp [hc]
  have him : c.im = b - a := by simp [hc]
  let f : ContDiffBump c := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hts : tsupport (f.normed volume) = closedBall c ((b - a) / 4) := f.tsupport_normed_eq
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, subset_univ _⟩, closedBall c ((b - a) / 4),
    isCompact_closedBall _ _, fun w hw => ?_, ?_, ?_, f.integral_normed⟩
  · have h1 := (Complex.abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [Complex.sub_im, him] at h1
    show 0 < w.im
    linarith [(abs_le.1 h1).1]
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := (Complex.abs_re_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [Complex.sub_re, hre] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor <;> linarith
  · exact hts.le

/-- The test over the interval between two rational points. -/
def tst (i : ℚ × ℚ) : PlaneTest := if h : (i.1 : ℝ) < i.2 then (exists_test h).choose else 0

/-- The averages of a field over the interval `i` tend to `v`. -/
def Avg (i : ℚ × ℚ) (v : ℝ) : Set HField := {f | Tendsto (fun n => f (asTest hWin (thinTest (tst i) n))) atTop (𝓝 v)}

theorem meas_avg (i : ℚ × ℚ) (v : ℝ) : MeasurableSet (Avg i v) :=
  measurableSet_tendsto (𝓝 v) fun _ => LQGMetric.measurable_distOn_apply _

theorem avg_unique {i : ℚ × ℚ} {v v' : ℝ} {f : HField} (h : f ∈ Avg i v) (h' : f ∈ Avg i v') : v = v' := tendsto_nhds_unique h h'

/-- A boundary value is the limit of the averages. -/
theorem avg_of {f : HField} {I : Set ℝ} {v : ℝ} (h : boundaryValue f I v) {i : ℚ × ℚ} (hi : (i.1 : ℝ) < i.2) (hI : Ioo (i.1 : ℝ) i.2 ⊆ I) :
    f ∈ Avg i v := by
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := (exists_test hi).choose_spec
  have e : tst i = (exists_test hi).choose := dite_eq_left hi
  rw [← e] at h4 h5
  have h6 := (h K h1 h2 (h3.trans hI) (fun _ => tst i) (fun _ => h4) ⟨_, fun _ => le_rfl⟩).2
  rw [h5, mul_one] at h6
  have := h6.add_const v
  simp only [sub_add_cancel, zero_add] at this
  exact this

section Rec

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Ω → HField} {l r s : Ω → ℝ} {j : Ω → ℤ}

/-- **The index and the seam are measurable.** -/
theorem rec_meas (hP : period k ≠ 0) (hne : 2 * lam k ≠ period k) (hU : AEMeasurable U P) (hl : AEMeasurable l P) (hr : AEMeasurable r P)
    (h : ∀ᵐ ω ∂P, l ω < s ω ∧ s ω < r ω ∧ boundaryValue (U ω) (Ioo (l ω) (s ω)) (arriveHeight k (j ω) .left) ∧
      boundaryValue (U ω) (Ioo (s ω) (r ω)) (arriveHeight k (j ω) .right)) : AEMeasurable j P ∧ AEMeasurable s P := by
  obtain ⟨U', hU', eU⟩ := hU
  obtain ⟨l', hl', el⟩ := hl
  obtain ⟨r', hr', er⟩ := hr
  have hinj : ∀ m m' : ℤ, arriveHeight k m .right = arriveHeight k m' .right → m = m' := fun m m' h => by
    have h1 : -lam k + (m : ℝ) * period k = -lam k + (m' : ℝ) * period k := h
    exact_mod_cast mul_right_cancel₀ hP (add_left_cancel h1)
  have hneq : ∀ m : ℤ, arriveHeight k m .left ≠ arriveHeight k m .right := fun m h => hne (by
    have h1 : lam k - period k + (m : ℝ) * period k = -lam k + (m : ℝ) * period k := h
    linarith)
  -- the event of the index
  let B : ℤ → ℚ → Set Ω := fun m q => {ω | (q : ℝ) < r' ω} ∩ ⋂ i : ℚ × ℚ, {ω | (q : ℝ) < i.1 → (i.1 : ℝ) < i.2 → (i.2 : ℝ) < r' ω →
    U' ω ∈ Avg i (arriveHeight k m .right)}
  have hC : ∀ (m : ℤ) (i : ℚ × ℚ) (p : Prop) (g : Ω → Prop), MeasurableSet {ω | g ω} → MeasurableSet {ω | g ω → (i.1 : ℝ) < i.2 → (i.2 : ℝ) < r' ω →
      U' ω ∈ Avg i (arriveHeight k m .right)} := fun m i p g hg =>
    hg.imp ((MeasurableSet.const _).imp ((measurableSet_lt measurable_const hr').imp (hU' (meas_avg i _))))
  have hB : ∀ m q, MeasurableSet (B m q) := fun m q =>
    (measurableSet_lt measurable_const hr').inter (MeasurableSet.iInter fun i => hC m i True _ (MeasurableSet.const _))
  have hj : ∀ m : ℤ, (j ⁻¹' {m} : Set Ω) =ᵐ[P] ⋃ q, B m q := fun m => by
    filter_upwards [h, eU, er] with ω ⟨h1, h2, h3, h4⟩ e1 e3
    refine propext ⟨fun hm => ?_, fun hm => ?_⟩
    · have hm' : j ω = m := hm
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h2
      refine mem_iUnion.2 ⟨q, by show (q : ℝ) < r' ω; rwa [← e3], mem_iInter.2 fun i a1 a2 a3 => ?_⟩
      rw [← e1, ← hm']
      exact avg_of h4 a2 (Ioo_subset_Ioo (hq.trans a1).le (by rw [e3]; exact a3.le))
    · obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 hm
      have hq1 : (q : ℝ) < r ω := by rw [e3]; exact hq
      obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (max_lt hq1 h2)
      obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
      have a1 := mem_iInter.1 hq' (u, v) ((le_max_left _ _).trans_lt hu) hv (by rw [← e3]; exact hv')
      have a2 := avg_of (i := (u, v)) h4 hv (Ioo_subset_Ioo ((le_max_right _ _).trans hu.le) hv'.le)
      rw [← e1] at a1
      exact hinj _ _ (avg_unique a2 a1)
  have hjm : AEMeasurable j P := by
    refine NullMeasurable.aemeasurable fun S _ => ?_
    have : j ⁻¹' S = ⋃ m ∈ S, j ⁻¹' {m} := by ext ω; simp
    rw [this]
    exact NullMeasurableSet.biUnion (to_countable S) fun m _ =>
      (MeasurableSet.iUnion fun q => hB m q).nullMeasurableSet.congr (hj m).symm
  refine ⟨hjm, NullMeasurable.aemeasurable ?_⟩
  -- the event of the seam
  let C : ℤ → ℝ → Set Ω := fun m q => ⋂ i : ℚ × ℚ, {ω | max q (l' ω) < i.1 → (i.1 : ℝ) < i.2 → (i.2 : ℝ) < r' ω →
    U' ω ∈ Avg i (arriveHeight k m .right)}
  have hCm : ∀ m q, MeasurableSet (C m q) := fun m q => MeasurableSet.iInter fun i =>
    hC m i True _ (measurableSet_lt (measurable_const.max hl') measurable_const)
  have hs : ∀ q : ℝ, NullMeasurableSet (s ⁻¹' Iic q) P := fun q => by
    have h5 : (s ⁻¹' Iic q : Set Ω) =ᵐ[P] ⋃ m : ℤ, (j ⁻¹' {m} ∩ C m q) := by
      filter_upwards [h, eU, el, er] with ω ⟨h1, h2, h3, h4⟩ e1 e2 e3
      refine propext ⟨fun hq => ?_, fun hq => ?_⟩
      · have hq' : s ω ≤ q := hq
        refine mem_iUnion.2 ⟨j ω, rfl, mem_iInter.2 fun i a1 a2 a3 => ?_⟩
        rw [← e1]
        exact avg_of h4 a2 (Ioo_subset_Ioo (hq'.trans ((le_max_left _ _).trans a1.le)) (by rw [e3]; exact a3.le))
      · obtain ⟨m, hm, hq'⟩ := mem_iUnion.1 hq
        have hm' : j ω = m := hm
        by_contra hcon
        have hqs : q < s ω := not_le.1 hcon
        obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (max_lt hqs h1)
        obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
        have a1 := mem_iInter.1 hq' (u, v) (by rw [← e2]; exact hu) hv (by rw [← e3]; exact hv'.trans h2)
        have a2 := avg_of (i := (u, v)) h3 hv (Ioo_subset_Ioo ((le_max_right _ _).trans hu.le) hv'.le)
        rw [← e1, ← hm'] at a1
        exact hneq _ (avg_unique a2 a1)
    refine NullMeasurableSet.congr ?_ h5.symm
    exact NullMeasurableSet.iUnion fun m => (hjm.nullMeasurableSet_preimage (measurableSet_singleton m)).inter (hCm m q).nullMeasurableSet
  have : @Measurable (NullMeasurableSpace Ω P) ℝ _ _ s := measurable_of_Iic hs
  exact this

end Rec

end IGBlueprint.Lib.N62_5Fin
