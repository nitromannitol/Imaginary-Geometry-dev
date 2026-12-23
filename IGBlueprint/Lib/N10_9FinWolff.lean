import IGBlueprint.Lib.N10_4Fin
import IGBlueprint.Lib.N5_3FinDisk
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 10.9: a short circle around every point of a bank

`wolff`: for every chart of a part of the half-plane and every real point `x ≠ 0` there is a circle around
`x`, of radius comparable to `|x|`, whose image has small diameter in the round disk. The bounds do not
depend on the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin

/-- The map of the half-plane onto the round disk. -/
abbrev cay : ℂ → ℂ := QuantumZipper.CA.cayley

/-- The points of the closed half-plane at distance `r` from the real point `x`. -/
def circ (x r : ℝ) : Set Sph := pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z - x‖ = r}

theorem mem_circ {x r : ℝ} {z : ℂ} : pt z ∈ circ x r ↔ 0 ≤ z.im ∧ ‖z - x‖ = r := by
  constructor
  · rintro ⟨w, hw, e⟩
    rwa [← OnePoint.coe_injective e]
  · exact fun h => ⟨z, h, rfl⟩

theorem cayley_diff : DifferentiableOn ℂ cay H := fun z hz =>
  (QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show 0 < z.im from hz).le)).differentiableWithinAt

theorem locMaps {Φ : SphereMap} (hΦ : Zp Φ) : MapsTo (localCoord Φ) H H := fun z hz => by
  have h2 := hΦ.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [hΦ.pt_eq hz] at h2
  exact N17_2Chart.mem_half.1 h2

/-- **A short circle around a real point.** -/
theorem wolff {ω : ℝ} (hω : 0 < ω) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {Φ : SphereMap}, Zp Φ → ∀ {x : ℝ}, x ≠ 0 →
    ∃ r ∈ Ioo (ρ ^ 2) ρ, ∀ p ∈ circ x (r * |x|), ∀ q ∈ circ x (r * |x|),
      ‖toRound (Φ p) - toRound (Φ q)‖ ≤ ω := by
  -- the choice of the scale
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      2 * π ^ 2 * (1 : ℝ) ^ 2 / Real.log (1 / ρ) ≤ (ω / 2) ^ 2 := by
    refine ⟨Real.exp (-(2 * π ^ 2 / (ω / 2) ^ 2)), Real.exp_pos _, ?_, ?_⟩
    · rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
    · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, one_pow, mul_one, div_div_cancel₀ (by positivity)]
  refine ⟨ρ, hρ0, hρ1, fun {Φ} hΦ {x} hx => ?_⟩
  have hx0 : 0 < |x| := abs_pos.2 hx
  set A : ℂ → ℂ := fun z => (x : ℂ) + (|x| : ℝ) * z with hA
  have hAH : MapsTo A H H := fun z hz => by
    show 0 < (A z).im
    simp only [hA, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hx0 hz
  have hAi : Function.Injective A := fun z w h => by
    simp only [hA] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx0.ne') (add_left_cancel h)
  set g : ℂ → ℂ := fun z => cay (localCoord Φ (A z)) with hg
  have hgd : DifferentiableOn ℂ g H :=
    cayley_diff.comp (hΦ.diff.comp (by fun_prop : Differentiable ℂ A).differentiableOn hAH)
      fun z hz => locMaps hΦ (hAH hz)
  have hgi : InjOn g H := fun z hz w hw e => hAi (hΦ.injH (hAH hz) (hAH hw) (OnePoint.coe_injective
    (injOn_toRound (subset_closure ⟨_, locMaps hΦ (hAH hz), rfl⟩) (subset_closure ⟨_, locMaps hΦ (hAH hw), rfl⟩) e)))
  have hgb : g '' H ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact QuantumZipper.CA.cayley_mem_ball (locMaps hΦ (hAH hz))
  obtain ⟨r, hr, hfin, hb⟩ := QuantumZipper.CA.Car.exists_short_semicircle_finite N1_1.isOpen_H hgd hgi hgb
    (x₀ := 0) hρ0 hρ1 fun z hz => hz.1
  simp only [Complex.ofReal_zero, zero_add] at hfin hb
  have hr0 : 0 < r := (pow_pos hρ0 2).trans hr.1
  set L := ∫⁻ θ in Ioo 0 π, ‖deriv g (r * Complex.exp (θ * Complex.I))‖ₑ * ENNReal.ofReal r with hL
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  have hLle : L.toReal ≤ ω / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h1
    exact le_of_sq_le_sq (h1.trans hρ) (by positivity)
  have hg1 : ∀ z ∈ H, g z = toRound (Φ (pt (A z))) := fun z hz => by
    rw [hΦ.pt_eq (hAH hz)]; rfl
  -- interior points of the circle
  have hin : ∀ z ∈ H, ‖z‖ = r → ‖g z - g (r * Complex.I)‖ ≤ ω / 2 := by
    intro w hw hwr
    have hwim : 0 < w.im := hw
    have hθ : Complex.arg w ∈ Ioo 0 π :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwim.le) fun h =>
        hwim.ne' (Complex.arg_eq_zero_iff.1 h.symm).2, Complex.arg_lt_pi_iff.2 (Or.inr hwim.ne')⟩
    have hw_eq : (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) = w := by
      rw [← hwr]; exact Complex.norm_mul_exp_arg_mul_I w
    have hi_eq : (r : ℂ) * Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = r * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have hpi2 : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have key : ENNReal.ofReal ‖g w - g (r * Complex.I)‖ ≤ L := by
      rcases le_total (Complex.arg w) (π / 2) with h | h
      · have := QuantumZipper.RS.ofReal_norm_sub_le_semicircle hgd hr0 hθ.1 h hpi2.2
        rwa [hw_eq, hi_eq, norm_sub_rev] at this
      · have := QuantumZipper.RS.ofReal_norm_sub_le_semicircle hgd hr0 hpi2.1 h hθ.2
        rwa [hw_eq, hi_eq] at this
    exact ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 key).trans hLle
  -- all points, by continuity
  have hall : ∀ p ∈ circ x (r * |x|), ‖toRound (Φ p) - g (r * Complex.I)‖ ≤ ω / 2 := by
    rintro _ ⟨z, ⟨hz0, hz⟩, rfl⟩
    set w : ℂ := (z - x) / (|x| : ℝ) with hw
    have hx' : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hAw : A w = z := by simp only [hA, hw]; field_simp; ring
    have hwr : ‖w‖ = r := by
      rw [hw, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hx0.le, mul_div_cancel_right₀ _ hx0.ne']
    have hwim : 0 ≤ w.im := by
      rw [hw, Complex.div_ofReal_im]; simpa using div_nonneg hz0 hx0.le
    -- rotate towards the top
    set β : ℝ → ℂ := fun t => w * Complex.exp ((t * (π / 2 - Complex.arg w) : ℝ) * Complex.I) with hβ
    have hβc : Continuous β := by fun_prop
    have hβ0 : β 0 = w := by simp [hβ]
    have harg0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.2 hwim
    have hβr : ∀ t, ‖β t‖ = r := fun t => by
      simp only [hβ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hwr]
    have hβH : ∀ t ∈ Ioc (0 : ℝ) 1, β t ∈ H := fun t ht => by
      have e : β t = (r : ℂ) * Complex.exp (((1 - t) * Complex.arg w + t * (π / 2) : ℝ) * Complex.I) := by
        simp only [hβ]
        have e1 : w = (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) := by
          rw [← hwr]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
        calc w * Complex.exp ((t * (π / 2 - Complex.arg w) : ℝ) * Complex.I) =
            (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) *
              Complex.exp ((t * (π / 2 - Complex.arg w) : ℝ) * Complex.I) := by rw [← e1]
          _ = _ := by
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast; ring
      rw [e]
      refine QuantumZipper.RS.ofReal_mul_exp_mem_H hr0 ⟨?_, ?_⟩
      · have h1 : 0 ≤ (1 - t) * Complex.arg w := mul_nonneg (by linarith [ht.2]) harg0
        have h2 : 0 < t * (π / 2) := mul_pos ht.1 (by positivity)
        linarith
      · have h1 : (1 - t) * Complex.arg w ≤ (1 - t) * π :=
          mul_le_mul_of_nonneg_left (Complex.arg_le_pi w) (by linarith [ht.2])
        have h2 : t * (π / 2) < t * π := mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) ht.1
        linarith
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, pt (A (β t)) ∈ closure half := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hβ0, hAw]; exact N6_1.pt_mem_closure_half' hz0
      · exact subset_closure ⟨_, hAH (hβH t ⟨h, ht.2⟩), rfl⟩
    have hc : ContinuousOn (fun t => toRound (Φ (pt (A (β t))))) (Icc 0 1) :=
      continuousOn_toRound.comp (hΦ.cont.comp (OnePoint.continuous_coe.comp
        ((by fun_prop : Continuous A).comp hβc)).continuousOn hm) fun t ht => hΦ.maps (hm t ht)
    have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self
    have h1 : Tendsto (fun t => ‖toRound (Φ (pt (A (β t)))) - g (r * Complex.I)‖) (𝓝[Ioc 0 1] 0)
        (𝓝 ‖toRound (Φ (pt z)) - g (r * Complex.I)‖) := by
      have := (h0.tendsto.sub_const (g (r * Complex.I))).norm
      simpa only [hβ0, hAw] using this
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hg1 _ (hβH t ht)]
    exact hin _ (hβH t ht) (hβr t)
  refine ⟨r, hr, fun p hp q hq => ?_⟩
  calc _ = ‖(toRound (Φ p) - g (r * Complex.I)) - (toRound (Φ q) - g (r * Complex.I))‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hall p hp, hall q hq])

end IGBlueprint.Lib.N10_9Fin
