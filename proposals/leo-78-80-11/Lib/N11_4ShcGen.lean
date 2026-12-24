import IGBlueprint.Lib.N12_2FinLau
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N7_3FinArc

/-!
# Node 11.4, `BedStep`: walls, injective functions, and the Borel condition

`val_nhds`: a wall is constant near a point which is not a mark. `Goes s u y`: the curve `y` stays on the bank `s` as long as the values of the
wall `u` are negative; `meas_goes`: this is a Borel condition on `y`.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Shc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A wall is constant near a point which is not a mark. -/
theorem val_nhds (u : Wall) {x : ℝ} (hx : ∀ m ∈ u.steps, m.1 ≠ x) : ∀ᶠ z in 𝓝 x, u.val z = u.val x := by
  have h : ∀ l : Marks, (∀ m ∈ l, m.1 ≠ x) → ∀ᶠ z in 𝓝 x, (l.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (l.map fun m => if m.1 ≤ x then m.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro hl
      have h1 : ∀ᶠ z in 𝓝 x, (if m.1 ≤ z then m.2 else 0) = if m.1 ≤ x then m.2 else 0 := by
        rcases lt_or_gt_of_ne (hl m (List.mem_cons_self ..)) with h2 | h2
        · filter_upwards [lt_mem_nhds h2] with z hz
          rw [ite_eq_left hz.le, ite_eq_left h2.le]
        · filter_upwards [gt_mem_nhds h2] with z hz
          rw [ite_eq_right (not_le.2 hz), ite_eq_right (not_le.2 h2)]
      filter_upwards [h1, ih fun m' hm' => hl m' (List.mem_cons_of_mem _ hm')] with z a1 a2
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, a1, a2]
  filter_upwards [h u.steps hx] with z hz
  rw [val_eq, val_eq, hz]

/-- An injective continuous function takes values just above its value at `r`. -/
theorem inj_right {f : ℝ → ℝ} {r ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hf : ContinuousOn f (Icc (r - ε) (r + ε)))
    (hi : InjOn f (Icc (r - ε) (r + ε))) : ∃ t ∈ Ioo (r - ε) (r + ε), f t ∈ Ioo (f r) (f r + δ) := by
  have hr : r ∈ Icc (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
  have hc : ContinuousAt f r := hf.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (gt_mem_nhds (show f r < f r + δ by linarith)))
  set ζ := min (η / 2) (ε / 2) with hζ
  have z0 : 0 < ζ := lt_min (by linarith) (by linarith)
  have z1 : ζ ≤ η / 2 := min_le_left _ _
  have z2 : ζ ≤ ε / 2 := min_le_right _ _
  rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hi with h2 | h2
  · refine ⟨r + ζ, ⟨by linarith, by linarith⟩, h2 hr ⟨by linarith, by linarith⟩ (by linarith), h1 _ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  · refine ⟨r - ζ, ⟨by linarith, by linarith⟩, h2 ⟨by linarith, by linarith⟩ hr (by linarith), h1 _ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The image of an interval contains an interval. -/
theorem inj_img {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ f '' Ioo a b := by
  have h0 : f a ≠ f b := fun h => hab.ne (hi ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨_, _, h, intermediate_value_Ioo hab.le hf⟩
  · exact ⟨_, _, h, intermediate_value_Ioo' hab.le hf⟩

/-- **The curve stays on the bank as long as the values of the wall are negative.** -/
def Goes (s : Side) (u : Wall) (y : Curve) : Prop := ∀ r r' : ℝ, 0 < r → r ≤ r' → (∀ q ∈ Icc r r', u.val q < 0) →
  bp s r ∈ y.trace → bp s r' ∈ y.trace

/-- The rational points and the marks. -/
def pts (u : Wall) : Set ℝ := range ((↑) : ℚ → ℝ) ∪ (fun m : ℝ × ℝ => m.1) '' {m | m ∈ u.steps}

theorem pts_count (u : Wall) : (pts u).Countable := (countable_range _).union ((List.finite_toSet u.steps).image _).countable

theorem goes_iff {s : Side} {u : Wall} {y : Curve} : Goes s u y ↔ ∀ p ∈ pts u, ∀ q : ℚ,
    (0 < p ∧ p ≤ q ∧ ∀ z ∈ Icc p (q : ℝ), u.val z < 0) → ¬Disjoint y.trace (bp s '' Icc p (q : ℝ)) → bp s q ∈ y.trace := by
  constructor
  · rintro h p - q ⟨h0, h1, h2⟩ h3
    obtain ⟨-, h4, z, hz, rfl⟩ := not_disjoint_iff.1 h3
    exact h z q (h0.trans_le hz.1) hz.2 (fun w hw => h2 w ⟨hz.1.trans hw.1, hw.2⟩) h4
  · intro h r r' h0 h1 h2 h3
    have hc : IsClosed {z | bp s z ∈ y.trace} := (N9_8.isClosed_trace y).preimage (bp_cont _)
    obtain ⟨p, p1, p2, p3, p4⟩ : ∃ p ∈ pts u, 0 < p ∧ p ≤ r ∧ ∀ z ∈ Icc p r, u.val z < 0 := by
      by_cases hm : ∃ m ∈ u.steps, m.1 = r
      · obtain ⟨m, hm, e⟩ := hm
        refine ⟨r, Or.inr ⟨m, hm, e⟩, h0, le_rfl, fun z hz => ?_⟩
        rw [le_antisymm hz.2 hz.1]; exact h2 r ⟨le_rfl, h1⟩
      · push Not at hm
        obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((val_nhds u hm).and (lt_mem_nhds h0))
        obtain ⟨p, a1, a2⟩ := exists_rat_btwn (show r - ε < r by linarith)
        have h5 : ∀ z ∈ Icc (p : ℝ) r, z ∈ Metric.ball r ε := fun z hz => by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
        refine ⟨p, Or.inl ⟨p, rfl⟩, (h4 _ (h5 p ⟨le_rfl, a2.le⟩)).2, a2.le, fun z hz => ?_⟩
        rw [(h4 z (h5 z hz)).1]; exact h2 r ⟨le_rfl, h1⟩
    obtain ⟨c, hc1, hc2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right u r')
    have hc1 : r' < c := hc1
    have key : ∀ d, r' < d → ∃ q : ℝ, r' < q ∧ q < d ∧ bp s q ∈ y.trace := fun d hd => by
      obtain ⟨q, b1, b2⟩ := exists_rat_btwn (lt_min hc1 hd)
      refine ⟨q, b1, b2.trans_le (min_le_right _ _), h p p1 q ⟨p2, by linarith, fun z hz => ?_⟩
        (not_disjoint_iff.2 ⟨_, h3, r, ⟨p3, by linarith⟩, rfl⟩)⟩
      rcases le_or_gt z r with h6 | h6
      · exact p4 z ⟨hz.1, h6⟩
      rcases le_or_gt z r' with h7 | h7
      · exact h2 z ⟨h6.le, h7⟩
      · rw [show u.val z = u.val r' from hc2 ⟨h7, (hz.2.trans_lt b2).trans_le (min_le_left _ _)⟩]
        exact h2 r' ⟨h1, le_rfl⟩
    have : r' ∈ closure {z | bp s z ∈ y.trace} := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨q, c1, c2, c3⟩ := key (r' + ε) (by linarith)
      exact ⟨q, c3, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    rwa [hc.closure_eq] at this

/-- **This is a Borel condition.** -/
theorem meas_goes (s : Side) (u : Wall) : MeasurableSet {y : Curve | Goes s u y} := by
  have e : {y : Curve | Goes s u y} = ⋂ p ∈ pts u, ⋂ q : ℚ, {y : Curve | (0 < p ∧ p ≤ q ∧ ∀ z ∈ Icc p (q : ℝ), u.val z < 0) →
      ¬Disjoint y.trace (bp s '' Icc p (q : ℝ)) → bp s q ∈ y.trace} := by
    ext y; simp only [mem_iInter]; exact goes_iff
  rw [e]
  refine MeasurableSet.biInter (pts_count u) fun p _ => MeasurableSet.iInter fun q => ?_
  by_cases h : 0 < p ∧ p ≤ q ∧ ∀ z ∈ Icc p (q : ℝ), u.val z < 0
  · have h1 : MeasurableSet {y : Curve | Disjoint y.trace (bp s '' Icc p (q : ℝ))} :=
      N4_1.measurableSet_disjoint_trace (isCompact_Icc.image (bp_cont s))
    have h2 := N15_3.measurableSet_mem_trace' (bp s q)
    convert h1.union h2 using 1
    ext y
    simp only [mem_ofPred_eq, mem_union, h]
    tauto
  · convert MeasurableSet.univ using 1
    ext y; simp only [mem_ofPred_eq, h, false_implies, mem_univ]

end IGBlueprint.Lib.N11_4Shc

end
