import IGBlueprint.Story
import IGBlueprint.Lib.N11_4Discs

/-!
# Node 11.4: pushing arcs off the wall

The map `‖z‖ e^{iθ} ↦ ‖z‖ e^{i(η + (1 - 2η/π)θ)}` keeps levels, fixes the two ends, commutes with
dilations and with the exchange of the ends, sends the closed half plane minus the ends injectively into
the half plane, and moves its points by at most `2η`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Pu
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- The argument, without sign. -/
def theta (z : ℂ) : ℝ := Real.arccos (z.re / ‖z‖)

def angle (η : ℝ) (z : ℂ) : ℝ := η + (1 - 2 * η / Real.pi) * theta z

def pushC (η : ℝ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * Complex.exp ((angle η z : ℂ) * Complex.I)

def push (η : ℝ) : SphereMap := OnePoint.map (pushC η)

theorem push_pt (η : ℝ) (z : ℂ) : push η (pt z) = pt (pushC η z) := rfl

theorem push_pole (η : ℝ) : push η pole = pole := rfl

theorem norm_pushC (η : ℝ) (z : ℂ) : ‖pushC η z‖ = ‖z‖ := by
  rw [pushC, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

theorem push_zero (η : ℝ) : push η (pt 0) = pt 0 := by
  rw [push_pt]
  simp [pushC]

theorem continuous_pushC (η : ℝ) : Continuous (pushC η) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : pushC η 0 = 0 := by simp [pushC]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_pushC]
    simpa using (continuous_norm.tendsto (0 : ℂ))
  · have h1 : ContinuousAt theta z :=
      Real.continuous_arccos.continuousAt.comp
        (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
          (norm_ne_zero_iff.2 hz))
    have h2 : ContinuousAt (angle η) z := continuousAt_const.add (continuousAt_const.mul h1)
    exact (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).mul
      (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const))

theorem continuous_push (η : ℝ) : Continuous (push η) := by
  refine OnePoint.continuous_map (continuous_pushC η) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_pushC]
  exact tendsto_norm_cobounded_atTop

theorem value_push (η : ℝ) (x : Sph) : ‖value (push η x)‖ = ‖value x‖ := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact norm_pushC η z

theorem push_eq_pole (η : ℝ) (x : Sph) : push η x = pole ↔ x = pole := by
  induction x using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

theorem push_eq_zero (η : ℝ) (x : Sph) : push η x = pt 0 ↔ x = pt 0 := by
  induction x using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe z =>
    change (pt (pushC η z) = pt 0) ↔ (pt z = pt 0)
    simp only [pt, OnePoint.coe_eq_coe]
    rw [← norm_eq_zero, norm_pushC, norm_eq_zero]

theorem level_push (η : ℝ) (x : Sph) : level (push η x) = level x := by
  unfold level
  rw [value_push]

theorem high_push (η h : ℝ) (x : Sph) : high h (push η x) ↔ high h x := by
  unfold high
  rw [push_eq_pole, level_push, Ne, push_eq_zero]

theorem low_push (η h : ℝ) (x : Sph) : low h (push η x) ↔ low h x := by
  unfold low
  rw [push_eq_zero, level_push, Ne, push_eq_pole]

/-- The closed half plane in coordinates. -/
theorem mem_closure_half {x : Sph} (hx : x ∈ closure half) :
    x = pole ∨ ∃ z : ℂ, x = pt z ∧ 0 ≤ z.im := by
  have hc : IsClosed {x : Sph | ∀ z : ℂ, x = pt z → 0 ≤ z.im} := by
    refine (OnePoint.isClosed_iff_of_mem (s := {x : Sph | ∀ z : ℂ, x = pt z → 0 ≤ z.im})
      fun z h => (OnePoint.infty_ne_coe z h).elim).2 ?_
    have e : OnePoint.some ⁻¹' {x : Sph | ∀ z : ℂ, x = pt z → 0 ≤ z.im} = {z : ℂ | 0 ≤ z.im} := by
      ext w
      exact ⟨fun h => h w rfl, fun h z hz => (OnePoint.coe_injective hz : w = z) ▸ h⟩
    rw [e]
    exact isClosed_le continuous_const Complex.continuous_im
  have hsub : half ⊆ {x : Sph | ∀ z : ℂ, x = pt z → 0 ≤ z.im} := by
    rintro _ ⟨w, hw, rfl⟩ z hz
    have : w = z := OnePoint.coe_injective hz
    exact this ▸ le_of_lt hw
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, rfl, closure_minimal hsub hc hx z rfl⟩

theorem theta_nonneg (z : ℂ) : 0 ≤ theta z := Real.arccos_nonneg _

theorem theta_le (z : ℂ) : theta z ≤ Real.pi := Real.arccos_le_pi _

/-- In the closed upper half plane, `theta` is the argument. -/
theorem polar {z : ℂ} (hz : 0 ≤ z.im) :
    z = (‖z‖ : ℂ) * Complex.exp ((theta z : ℂ) * Complex.I) := by
  by_cases h0 : z = 0
  · simp [h0]
  have harg : theta z = z.arg := by
    unfold theta
    rw [← Complex.cos_arg h0, Real.arccos_cos (Complex.arg_nonneg_iff.2 hz) (Complex.arg_le_pi z)]
  rw [harg, Complex.norm_mul_exp_arg_mul_I]

theorem push_half {η : ℝ} (h0 : 0 < η) (h1 : η < Real.pi / 2) {x : Sph} (hx : x ∈ closure half)
    (hx0 : x ≠ pt 0) (hxp : x ≠ pole) : push η x ∈ half := by
  rcases mem_closure_half hx with h | ⟨z, rfl, -⟩
  · exact (hxp h).elim
  have hz : z ≠ 0 := fun h => hx0 (by rw [h])
  have hπ := Real.pi_pos
  have hc : 0 ≤ 1 - 2 * η / Real.pi := by
    rw [sub_nonneg, div_le_one hπ]; linarith
  have ha1 : 0 < angle η z := by
    have := mul_nonneg hc (theta_nonneg z)
    unfold angle
    linarith
  have ha2 : angle η z < Real.pi := by
    have h2 := mul_le_mul_of_nonneg_left (theta_le z) hc
    have h3 : (1 - 2 * η / Real.pi) * Real.pi = Real.pi - 2 * η := by
      field_simp
    unfold angle
    linarith
  refine ⟨pushC η z, ?_, rfl⟩
  show 0 < (pushC η z).im
  rw [pushC, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos (norm_pos_iff.2 hz) (Real.sin_pos_of_pos_of_lt_pi ha1 ha2)

theorem push_injOn {η : ℝ} (h0 : 0 ≤ η) (h1 : η < Real.pi / 2) : InjOn (push η) (closure half) := by
  intro x hx y hy h
  have hπ := Real.pi_pos
  have hc : 0 < 1 - 2 * η / Real.pi := by
    rw [sub_pos, div_lt_one hπ]; linarith
  rcases mem_closure_half hx with rfl | ⟨z, rfl, hz⟩
  · exact ((push_eq_pole η y).1 (h.symm.trans (push_pole η))).symm
  rcases mem_closure_half hy with rfl | ⟨w, rfl, hw⟩
  · exact (push_eq_pole η _).1 (h.trans (push_pole η))
  have h' : pushC η z = pushC η w := OnePoint.coe_injective h
  have hn : ‖z‖ = ‖w‖ := by rw [← norm_pushC η z, h', norm_pushC]
  by_cases h0 : z = 0
  · have : w = 0 := by
      rw [← norm_eq_zero, ← hn, h0, norm_zero]
    rw [h0, this]
  have hn0 : (‖w‖ : ℂ) ≠ 0 := by
    rw [← hn]; exact_mod_cast norm_ne_zero_iff.2 h0
  have he : Complex.exp ((angle η z : ℂ) * Complex.I) =
      Complex.exp ((angle η w : ℂ) * Complex.I) := by
    refine mul_left_cancel₀ hn0 ?_
    have := h'
    unfold pushC at this
    rwa [hn] at this
  have h3 : (1 - 2 * η / Real.pi) * Real.pi = Real.pi - 2 * η := by field_simp
  have ha : angle η z = angle η w := by
    have hz1 := mul_nonneg hc.le (theta_nonneg z)
    have hw1 := mul_nonneg hc.le (theta_nonneg w)
    have hz2 := mul_le_mul_of_nonneg_left (theta_le z) hc.le
    have hw2 := mul_le_mul_of_nonneg_left (theta_le w) hc.le
    have hd : |angle η z - angle η w| < 2 * Real.pi := by
      rw [abs_lt]
      unfold angle
      constructor <;> linarith
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h4 : angle η z = angle η w + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn'
      simpa [Complex.mul_im] using this
    have h5 : |(n : ℝ)| < 1 := by
      rw [h4, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        at hd
      nlinarith
    have h6 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 this
    rw [h4, h6]
    simp
  have ht : theta z = theta w := by
    unfold angle at ha
    exact mul_left_cancel₀ hc.ne' (by linarith)
  rw [polar hz, polar hw, hn, ht]

theorem sdist_push_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {x : Sph} (hx : x ∈ closure half) :
    sdist x (push η x) ≤ 2 * η := by
  have hπ := Real.pi_pos
  rcases mem_closure_half hx with rfl | ⟨z, rfl, hz⟩
  · rw [push_pole, CurveBorel.sdist_self]
    linarith
  set w := pushC η z with hw
  have hn : ‖w‖ = ‖z‖ := norm_pushC η z
  have hd : ‖z - w‖ ≤ ‖z‖ * η := by
    have e : z - w = (‖z‖ : ℂ) * (Complex.exp ((theta z : ℂ) * Complex.I) *
        (1 - Complex.exp (((angle η z - theta z : ℝ) : ℂ) * Complex.I))) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, mul_sub]
      congr 1
      · exact polar hz
      · rw [hw, pushC]
        congr 2
        push_cast
        ring
    have hang : |angle η z - theta z| ≤ η := by
      have e2 : angle η z - theta z = η * (1 - 2 * theta z / Real.pi) := by
        unfold angle
        ring
      rw [e2, abs_mul, abs_of_nonneg h0]
      refine mul_le_of_le_one_right h0 (abs_le.2 ⟨?_, ?_⟩)
      · have : 2 * theta z / Real.pi ≤ 2 := by
          rw [div_le_iff₀ hπ]; linarith [theta_le z]
        linarith
      · have : 0 ≤ 2 * theta z / Real.pi := div_nonneg (by linarith [theta_nonneg z]) hπ.le
        linarith
    rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      norm_norm, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_comm]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans hang
  have hg : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  set a := ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) with ha
  have ha' : a = ‖z - w‖ / (1 + ‖z‖ ^ 2) := by
    rw [ha, hn, Real.mul_self_sqrt hg.le]
  have ha0 : 0 ≤ a := by rw [ha']; positivity
  have haη : a ≤ η / 2 := by
    rw [ha', div_le_iff₀ hg]
    nlinarith [mul_nonneg h0 (sq_nonneg (‖z‖ - 1))]
  have hsin : Real.arcsin a ≤ Real.pi / 2 * a := by
    have h2 := Real.mul_le_sin (Real.arcsin_nonneg.2 ha0) (Real.arcsin_le_pi_div_two a)
    rw [Real.sin_arcsin (by linarith) (by linarith)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi / 2)
    have e : Real.pi / 2 * (2 / Real.pi * Real.arcsin a) = Real.arcsin a := by field_simp
    rwa [e] at h3
  have hval : sdist (pt z) (push η (pt z)) = 2 * Real.arcsin a := by
    rw [push_pt]
    unfold sdist
    rfl
  rw [hval]
  have h4 := Real.pi_le_four
  nlinarith [mul_le_mul h4 haη ha0 (by norm_num : (0 : ℝ) ≤ 4)]

theorem pushC_mul {a : ℝ} (ha : 0 < a) (η : ℝ) (z : ℂ) : pushC η (a * z) = a * pushC η z := by
  have hn : ‖(a : ℂ) * z‖ = a * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have ht : theta (a * z) = theta z := by
    unfold theta
    rw [hn, Complex.re_ofReal_mul, mul_div_mul_left _ _ ha.ne']
  unfold pushC angle
  rw [hn, ht, Complex.ofReal_mul, mul_assoc]

theorem push_dilation {a : ℝ} (ha : 0 < a) (η : ℝ) (x : Sph) :
    push η (dilation a x) = dilation a (push η x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (pushC η (a * z)) = pt (a * pushC η z)
    rw [pushC_mul ha]

/-- A simple curve of the closed half plane stays simple when pushed, and runs through the pushed points
on a clock of its own. -/
theorem push_clock {η : ℝ} (h0 : 0 ≤ η) (h1 : η < Real.pi / 2) {c : Curve} (hc : c.Simple)
    (hh : c.trace ⊆ closure half) :
    (c.map (push η)).Simple ∧ ∃ φ : ℝ → ℝ, Monotone φ ∧ Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ x ∈ I, (c.map (push η)).run (φ x) = push η (c.run x) := by
  have hrc : ContinuousOn (push η ∘ c.run) I :=
    (continuous_push η).comp_continuousOn (N11_3Fin.run_cont c)
  have hinj : InjOn (push η ∘ c.run) I := by
    intro a ha b hb h
    exact hc ha hb (push_injOn h0 h1 (hh ⟨a, ha, rfl⟩) (hh ⟨b, hb, rfl⟩) h)
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj hrc hinj
  change N43_4Fin.Clock (c.map (push η)) (push η ∘ c.run) φ at hφ
  have hsurj : ∀ s ∈ I, ∃ u ∈ I, φ u = s := by
    intro s hs
    exact intermediate_value_Icc (zero_le_one' ℝ) hφ.cont.continuousOn
      (show s ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact hs)
  refine ⟨?_, φ, hφ.mono, hφ.cont, hφ.zero, hφ.one, hφ.run⟩
  intro a ha b hb h
  obtain ⟨u, hu, rfl⟩ := hsurj a ha
  obtain ⟨v, hv, rfl⟩ := hsurj b hb
  rw [hφ.run u hu, hφ.run v hv] at h
  rw [hinj hu hv h]

end IGBlueprint.Lib.N11_4Pu
