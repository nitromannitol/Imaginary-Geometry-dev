import IGBlueprint.Lib.N69_3FinJsf

/-!
# Node 69.3, `JunctStep`: the probes

`prb s y C`: the point `t` with `C (s t) = s y`, as a measurable function of the chart. **`prb_eq`**: it is this point when `y` is beyond the hull.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Geo)

/-- The value of the chart at `s τ`, seen from the side `s`, is at least `y`. -/
def Byd (s : Side) (y τ : ℝ) (C : SphereMap) : Prop := C (realPt (s.sign * τ)) ≠ pole ∧ y ≤ s.sign * (value (C (realPt (s.sign * τ)))).re

/-- The preimage of `s y` on the side `s`. -/
def prb (s : Side) (y : ℝ) (C : SphereMap) : ℝ := (⨅ τ : {τ : ℚ // 0 < τ}, if Byd s y τ C then ENNReal.ofReal τ else ⊤).toReal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem meas_prb (s : Side) (y : ℝ) : Measurable (prb s y) := by
  refine ENNReal.measurable_toReal.comp (Measurable.iInf fun τ => Measurable.ite ?_ measurable_const measurable_const)
  have h1 : Measurable fun C : SphereMap => C (realPt (s.sign * τ)) := measurable_pi_apply _
  exact (h1 (measurableSet_singleton pole).compl).inter
    (measurableSet_le measurable_const ((Complex.measurable_re.comp (N1_1.measurable_value.comp h1)).const_mul _))

/-- **The probe is the preimage.** -/
theorem prb_eq {C : SphereMap} {q : Curve} (hG : Geo C q) {s : Side} {y v B : ℝ} (hB : ∀ z : ℂ, B < ‖z‖ → pt z ∉ q.trace) (hy : B < y) (hy0 : 0 < y) (hv : 0 < v)
    (h : C (realPt (s.sign * v)) = realPt (s.sign * y)) {C' : SphereMap} (hC : ∀ x : ℝ, C' (realPt x) = C (realPt x)) : prb s y C' = v := by
  have hs := sg_sq s
  have ha : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have hray : ∀ τ : ℝ, 0 < τ → s.sign * τ ∈ s.ray := fun τ h => by show 0 < s.sign * (s.sign * τ); rw [← mul_assoc, hs, one_mul]; exact h
  have hoff : ∀ x : ℝ, B < s.sign * x → realPt x ∉ q.trace := fun x hx => hB _ (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans_le ((le_abs_self _).trans_eq (by rw [abs_mul, ha, one_mul])))
  have hyo : realPt (s.sign * y) ∉ q.trace := hoff _ (by rw [← mul_assoc, hs, one_mul]; exact hy)
  have key : ∀ τ : ℝ, 0 < τ → (Byd s y τ C' ↔ v ≤ τ) := fun τ hτ => by
    unfold Byd
    rw [hC]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      rw [not_le] at h3
      -- a value of the chart
      rcases hG.bd s _ (hray τ hτ) with h4 | ⟨x, hx, h4⟩
      · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
        have h5 : value (C (realPt (s.sign * τ))) = z := by rw [← hz]; rfl
        rw [h5] at h2
        refine hB z ?_ (by rw [show pt z = C (realPt (s.sign * τ)) from hz]; exact h4)
        have h6 : s.sign * z.re ≤ ‖z‖ := (le_abs_self _).trans (by rw [abs_mul, ha, one_mul]; exact Complex.abs_re_le_norm z)
        linarith
      · rw [h4] at h2
        have h2 : y ≤ s.sign * x := h2
        obtain ⟨y', h5, -, h6⟩ := hG.mono s _ (hray τ hτ) (s.sign * v) (by rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul]; exact h3) x h4 (hoff x (hy.trans_le h2))
        have h7 := N7_3Fin.realPt_inj (h.symm.trans h5)
        rw [← h7, ← mul_assoc, hs, one_mul] at h6
        exact absurd h2 (not_le.2 h6)
    · intro h1
      rcases h1.eq_or_lt with rfl | h1
      · rw [h]
        refine ⟨N42_1Fin.realPt_ne_pole _, ?_⟩
        show y ≤ s.sign * (s.sign * y)
        rw [← mul_assoc, hs, one_mul]
      · obtain ⟨y', h5, -, h6⟩ := hG.mono s _ (hray v hv) (s.sign * τ) (by rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul]; exact h1) _ h hyo
        rw [h5]
        refine ⟨N42_1Fin.realPt_ne_pole _, ?_⟩
        rw [← mul_assoc, hs, one_mul] at h6
        exact h6.le
  have h1 : (⨅ τ : {τ : ℚ // 0 < τ}, if Byd s y τ C' then ENNReal.ofReal τ else ⊤) = ENNReal.ofReal v := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun τ => ?_)
    · obtain ⟨p, hp, h3, h4⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
      have hp0 : v < p := by
        by_contra h5
        exact absurd h3 (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h5)))
      have hp1 : (0:ℚ) < p := by exact_mod_cast hv.trans hp0
      refine (iInf_le _ ⟨p, hp1⟩).trans_lt ?_
      rw [ite_eq_left ((key p (hv.trans hp0)).2 hp0.le)]
      exact h4
    · have hτ : (0:ℝ) < (τ : ℚ) := by exact_mod_cast τ.2
      split_ifs with h2
      · exact ENNReal.ofReal_le_ofReal ((key _ hτ).1 h2)
      · exact le_top
  unfold prb
  rw [h1, ENNReal.toReal_ofReal hv.le]

end IGBlueprint.Lib.N69_3Fin
