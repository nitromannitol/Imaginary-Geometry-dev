import IGBlueprint.Lib.N77_3FinFirst

/-!
# Node 77.5, `ChordStep`: the push off the real line which keeps a closed set fixed

`pus K s z = z + i s dist(z, K)`. It keeps `K`, it is injective for `s < 1`, and it moves the points of the closed half-plane off `K`
into the open half-plane. `Pus` is the map of the sphere, `Pus_near`: it is close to the identity if `0 ∈ K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.N77_3Fin.Sup (im_nonneg pt_far far_open pole_far)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The push. -/
def pus (K : Set ℂ) (s : ℝ) (z : ℂ) : ℂ := z + ((s * infDist z K : ℝ) : ℂ) * Complex.I

variable {K : Set ℂ} {s : ℝ}

theorem pus_re (z : ℂ) : (pus K s z).re = z.re := by simp [pus]
theorem pus_im (z : ℂ) : (pus K s z).im = z.im + s * infDist z K := by simp [pus]

theorem pus_fix {z : ℂ} (hz : z ∈ K) : pus K s z = z := by simp [pus, infDist_zero_of_mem hz]

theorem pus_dist (hs : 0 ≤ s) (z : ℂ) : ‖z - pus K s z‖ = s * infDist z K := by
  unfold pus
  rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hs infDist_nonneg)]

theorem pus_norm (hs : 0 ≤ s) {z : ℂ} (hz : 0 ≤ z.im) : ‖z‖ ≤ ‖pus K s z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply, pus_re, pus_im]
  have : 0 ≤ s * infDist z K := mul_nonneg hs infDist_nonneg
  nlinarith

theorem pus_inj (hs : 0 ≤ s) (hs1 : s < 1) : Function.Injective (pus K s) := by
  intro z w h
  have h1 : z.re = w.re := by rw [← pus_re (K := K) (s := s) z, h, pus_re]
  have h2 : z.im + s * infDist z K = w.im + s * infDist w K := by
    rw [← pus_im (K := K) (s := s) z, h, pus_im]
  have h3 : dist z w = |z.im - w.im| := by
    rw [Complex.dist_of_re_eq h1, Real.dist_eq]
  have h4 : |infDist w K - infDist z K| ≤ |z.im - w.im| := by
    rw [← h3, abs_le]
    constructor
    · linarith [infDist_le_infDist_add_dist (s := K) (x := z) (y := w)]
    · linarith [infDist_le_infDist_add_dist (s := K) (x := w) (y := z), dist_comm z w]
  have h5 : z.im - w.im = s * (infDist w K - infDist z K) := by linarith
  have h6 : |z.im - w.im| ≤ s * |z.im - w.im| := by
    conv_lhs => rw [h5, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left h4 hs
  have h7 : |z.im - w.im| = 0 := by nlinarith [abs_nonneg (z.im - w.im)]
  exact Complex.ext h1 (by linarith [abs_eq_zero.1 h7])

/-- The pushed point is high over its distance to `K`. -/
theorem pus_high (hs : 0 < s) (hs1 : s < 1) {z : ℂ} (hz : 0 ≤ z.im) (hd : 0 < infDist z K) :
    s / 2 * infDist (pus K s z) K < (pus K s z).im := by
  have h1 : infDist (pus K s z) K ≤ infDist z K + s * infDist z K := by
    have := infDist_le_infDist_add_dist (s := K) (x := pus K s z) (y := z)
    rwa [dist_eq_norm, ← norm_neg, neg_sub, pus_dist hs.le] at this
  rw [pus_im]
  nlinarith [mul_pos hs hd, mul_pos hs (sub_pos.2 hs1), mul_le_mul_of_nonneg_left h1 (half_pos hs).le,
    mul_pos (mul_pos hs hd) (sub_pos.2 hs1)]

/-- The push on the sphere. -/
def Pus (K : Set ℂ) (s : ℝ) : SphereMap := atInfinity (pus K s)

theorem Pus_pt (z : ℂ) : Pus K s (pt z) = pt (pus K s z) := rfl
theorem Pus_pole : Pus K s pole = pole := rfl

theorem Pus_cont (hs : 0 ≤ s) : ContinuousOn (Pus K s) (closure half) := by
  intro q hq
  by_cases h : q = pole
  · subst h
    have h1 : Tendsto (Pus K s) (𝓝[closure half] pole) (𝓝 pole) := by
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 ?_
      rintro L ⟨-, hL⟩
      obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
      filter_upwards [nhdsWithin_le_nhds ((far_open R).mem_nhds (pole_far R)), self_mem_nhdsWithin] with p hp hpc
      by_cases hpp : p = pole
      · right; rw [hpp]; rfl
      · left
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
        refine ⟨pus K s z, fun h2 => ?_, rfl⟩
        have h3 := mem_closedBall_zero_iff.1 (hR h2)
        have h4 := pt_far.1 hp
        linarith [pus_norm (K := K) hs (im_nonneg hpc)]
    exact h1
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
    refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
    show ContinuousAt (fun w : ℂ => pt (pus K s w)) z
    refine (OnePoint.continuous_coe.comp ?_).continuousAt
    have := continuous_infDist_pt K
    unfold pus
    fun_prop

theorem Pus_inj (hs : 0 ≤ s) (hs1 : s < 1) : Function.Injective (Pus K s) := by
  intro p q h
  by_cases h1 : p = pole
  · by_cases h2 : q = pole
    · rw [h1, h2]
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
      rw [h1] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    by_cases h2 : q = pole
    · rw [h2] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
      exact congrArg pt (pus_inj hs hs1 (OnePoint.coe_injective h))

/-- The push is small. -/
theorem Pus_near (h0 : (0 : ℂ) ∈ K) (hs : 0 ≤ s) (hs1 : s ≤ 1) {p : Sph} (hp : p ∈ closure half) :
    sdist p (Pus K s p) ≤ Real.pi * s := by
  by_cases h1 : p = pole
  · subst h1
    show 2 * Real.arcsin 0 ≤ _
    rw [Real.arcsin_zero, mul_zero]
    have := Real.pi_pos; positivity
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  show 2 * Real.arcsin (‖z - pus K s z‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖pus K s z‖ ^ 2))) ≤ _
  have e1 : ‖z - pus K s z‖ ≤ s * ‖z‖ := by
    rw [pus_dist hs]
    have := infDist_le_dist_of_mem (x := z) h0
    rw [dist_zero_right] at this
    exact mul_le_mul_of_nonneg_left this hs
  have g1 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have g2 : 1 ≤ √(1 + ‖pus K s z‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖pus K s z‖])
  have h2 : ‖z - pus K s z‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖pus K s z‖ ^ 2)) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ hs)
    calc ‖z‖ ≤ √(1 + ‖z‖ ^ 2) * 1 := by rw [mul_one]; exact g1
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 (by positivity)
  have h3 := Real.monotone_arcsin h2
  have h4 : Real.arcsin s ≤ Real.pi / 2 * s := by
    have h5 := Real.mul_le_sin (Real.arcsin_nonneg.2 hs) (Real.arcsin_le_pi_div_two s)
    rw [Real.sin_arcsin (by linarith) hs1] at h5
    have := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    linarith
  linarith

/-- A pushed curve is close to the curve. -/
theorem fd_push (h0 : (0 : ℂ) ∈ K) (hs : 0 ≤ s) (hs1 : s ≤ 1) {A : Curve} (hA : A.trace ⊆ closure half) :
    A.fd (A.map (Pus K s)) ≤ Real.pi * s := by
  have h2 : A.fd (A.map (Pus K s)) = (Curve.ofRaw A.rep).fd (A.map (Pus K s)) := by rw [N17_2Chart.ofRaw_rep]
  rw [h2, N17_2Chart.map_eq isClosed_closure.isCompact hA (Pus_cont hs), Lib.fd_ofRaw]
  refine Lib.matchCost_le _ _ (OrderIso.refl _) _ fun u => ?_
  exact Pus_near h0 hs hs1 (hA (N17_2Chart.rep_mem_trace A u))

end IGBlueprint.Lib.N77_5FinFst
