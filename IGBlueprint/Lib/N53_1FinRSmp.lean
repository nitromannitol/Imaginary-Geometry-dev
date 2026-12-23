import IGBlueprint.Lib.N53_1FinArm

/-!
# Node 53.1, `ReadStep`: the trace of an arm is read from its samples

`size_mid`: the size along a path is the clock of a longer path. `exists_sample`: there are samples after every time.
`shadow`: the points of the punctured plane under the samples of a mark. `Arm.shadow_eq`: for the mark of an arm this is the range of the arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N27_3Fin (arcRaw)
open IGBlueprint.Lib.N46_2Fin (Arcy size_eq size_lt sample_iff clock_comp_le lifted_eq)

/-- The clock at `t` is at most the clock of a path which runs through the piece up to `t`. -/
theorem clock_piece_le {p q : RawCurve} {m : unitInterval → unitInterval} (hm : Monotone m) (h0 : m 0 = 0) {t : unitInterval}
    (h : ∀ y ≤ t, p y = q (m y)) : Curve.clock p t ≤ Curve.clock q (m t) := by
  rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq]
  refine Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (ratio_le (tv_nonneg p t (dn_pos n)) ?_) (dn_pos n).le)
    (summable_term _ _) (summable_term _ _)
  show Curve.truncatedVariation p t (dn n) ≤ Curve.truncatedVariation q (m t) (dn n)
  rw [tv_eq, tv_eq]
  refine csSup_le (tvSet_nonempty p t _) ?_
  rintro _ ⟨k, u, hu, h1, hk, rfl⟩
  refine le_csSup (tvSet_bdd q (m t) (dn_pos n)) ⟨k, fun i => m (u i), hm.comp hu, ?_, ?_, ?_⟩
  · dsimp only; rw [h1, h0]
  · dsimp only; rw [hk]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    dsimp only
    rw [h _ (hk ▸ hu hi'.le), h _ (hk ▸ hu (Nat.succ_le_of_lt hi'))]

theorem arcRaw_val {a : OffRay} (ha : Continuous a.u) {r : ℝ} (hr : 0 ≤ r) (x : unitInterval) :
    arcRaw a.u 0 r hr ha.continuousOn x = pt (a.u (r * x)) := by
  show pt (a.u (0 + (r - 0) * x)) = _
  rw [zero_add, sub_zero]

/-- **The size at an inner time is the clock of the longer path.** -/
theorem size_mid {a : OffRay} (ha : Continuous a.u) {S : ℝ} (hS : 0 < S) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    a.size (S * x) = Curve.clock (arcRaw a.u 0 S hS.le ha.continuousOn) x := by
  have h0 : 0 ≤ S * x := mul_nonneg hS.le hx.le
  rw [size_eq ha h0]
  refine le_antisymm ?_ ?_
  · have h1 := clock_comp_le (p := arcRaw a.u 0 (S * x) h0 ha.continuousOn) (q := arcRaw a.u 0 S hS.le ha.continuousOn)
      (m := fun y => x * y) (fun y z hyz => mul_le_mul_right hyz _) (mul_zero _) (fun y => by
        rw [arcRaw_val ha, arcRaw_val ha]
        show pt (a.u (S * x * y)) = pt (a.u (S * (x * y)))
        rw [mul_assoc])
    rwa [show x * 1 = x from mul_one x] at h1
  · let m : unitInterval → unitInterval := fun y => ⟨min ((y:ℝ) / x) 1, le_min (div_nonneg y.2.1 hx.le) zero_le_one, min_le_right _ _⟩
    have hx1 : m x = 1 := Subtype.ext (by show min ((x:ℝ) / x) 1 = 1; rw [div_self hx.ne', min_self])
    have h1 := clock_piece_le (p := arcRaw a.u 0 S hS.le ha.continuousOn) (q := arcRaw a.u 0 (S * x) h0 ha.continuousOn)
      (m := m) (t := x) (fun y z hyz => Subtype.coe_le_coe.1 (min_le_min_right 1 (div_le_div_of_nonneg_right hyz hx.le)))
      (Subtype.ext (by show min (((0 : unitInterval) : ℝ) / x) 1 = 0; simp)) (fun y hy => by
        rw [arcRaw_val ha, arcRaw_val ha]
        show _ = pt (a.u (S * x * min ((y:ℝ) / x) 1))
        rw [min_eq_left ((div_le_one hx).2 hy)]
        congr 2; field_simp)
    rwa [hx1] at h1

/-- **There are samples after every time.** -/
theorem exists_sample {a : OffRay} (ha : Arcy a) {s : ℝ} (hs : 0 < s) : ∃ t ≥ s, ∃ q : ℚ, a.sample q = some (a.liftedPart t) := by
  have hS : 0 < s + 1 := by linarith
  have hx : s / (s + 1) ∈ unitInterval := ⟨by positivity, (div_le_one hS).2 (by linarith)⟩
  have hx0 : 0 < s / (s + 1) := by positivity
  have h1 : a.size s < a.size (s + 1) := size_lt ha hs.le (by linarith)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn h1
  have e1 := size_mid ha.1 hS (x := ⟨_, hx⟩) hx0
  have e2 := size_mid ha.1 hS (x := 1) one_pos
  rw [show (s + 1) * (((⟨_, hx⟩ : unitInterval)) : ℝ) = s by show (s + 1) * (s / (s + 1)) = s; field_simp] at e1
  rw [show (s + 1) * ((1 : unitInterval) : ℝ) = s + 1 from mul_one _] at e2
  obtain ⟨x, hx', hq⟩ := intermediate_value_Icc (show (⟨_, hx⟩ : unitInterval) ≤ 1 from hx.2)
    (continuous_clock (arcRaw a.u 0 (s + 1) hS.le ha.1.continuousOn)).continuousOn ⟨(e1 ▸ q1).le, (e2 ▸ q2).le⟩
  have h2 : s / (s + 1) ≤ (x : ℝ) := hx'.1
  have h3 : s ≤ (s + 1) * x := by rw [div_le_iff₀ hS] at h2; linarith
  exact ⟨_, h3, q, (sample_iff ha).2 ⟨_, hs.le.trans h3, (size_mid ha.1 hS (hx0.trans_le h2)).trans hq, rfl⟩⟩

theorem lifted_trace {a : OffRay} (ha : Continuous a.u) (t : ℝ) : (a.liftedPart t).trace = (fun v => pt (a.u (t * v))) '' Icc 0 1 :=
  N5_2.trace_ofFun ((OnePoint.continuous_coe.comp (ha.comp (continuous_const.mul continuous_id))).continuousOn)

/-- The points under the samples of a mark. -/
def shadow (m : RegularMark) : Set ℂ := {w | ∃ q c, m.1 q = some c ∧ ∃ x, pt x ∈ c.trace ∧ Complex.exp x = w}

/-- **The range of an arm is read from its mark.** -/
theorem Arm.shadow_eq {a : OffRay} {u : ℂ} (h : Arm a u) (p : Seed) (g : PlaneField) : shadow (a.mark p g) = range a.pos := by
  ext w
  constructor
  · rintro ⟨q, c, h1, x, hx, rfl⟩
    obtain ⟨t, -, -, rfl⟩ := (sample_iff h.arcy).1 (show a.sample q = some c from h1)
    rw [lifted_trace h.arcy.1] at hx
    obtain ⟨v, -, e⟩ := hx
    exact ⟨t * v, by show Complex.exp (a.u (t * v)) = _; rw [OnePoint.coe_injective e]⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht, q, hq⟩ := exists_sample h.arcy (lt_max_of_lt_right one_pos : 0 < max s 1)
    have ht0 : 0 < t := (lt_max_of_lt_right one_pos).trans_le ht
    refine ⟨q, _, hq, a.u s, ?_, rfl⟩
    rw [lifted_trace h.arcy.1]
    rcases le_total s 0 with hs | hs
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp only; rw [mul_zero, h.base 0 le_rfl, h.base s hs]⟩
    · refine ⟨s / t, ⟨by positivity, (div_le_one ht0).2 ((le_max_left _ _).trans ht)⟩, ?_⟩
      dsimp only; rw [mul_div_cancel₀ _ ht0.ne']

end IGBlueprint.Lib.N53_1Fin
