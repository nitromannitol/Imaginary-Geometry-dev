import IGBlueprint.Lib.N21_2FinFibre
import IGBlueprint.Lib.N21_2FinReflA
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N21_1DiskPoissonHarm

/-! # Node 21.2: a countable family of tests

The family has normalized bumps on small balls and the integer combinations which determine a
distribution. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open LQGMetric

/-- The centres. -/
def ctr (i : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ i
/-- The radii. -/
def rad (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem rad_pos (j : ℕ) : 0 < rad j := by unfold rad; positivity

theorem exists_rad {ε : ℝ} (hε : 0 < ε) : ∃ j, rad j < ε := exists_nat_one_div_lt hε

theorem exists_ctr (z : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ i, dist z (ctr i) < ε := by
  obtain ⟨y, hy, i, rfl⟩ := (Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ)) z ε hε
  exact ⟨i, by rw [dist_comm]; exact hy⟩

/-- A small ball of the family around a point of an open set. -/
theorem exists_ball_idx {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j, rad j < ε ∧ z ∈ ball (ctr i) (rad j / 2) ∧ closedBall (ctr i) (rad j) ⊆ U := by
  obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨j, hj⟩ := exists_rad (lt_min hε (half_pos hd))
  have h0 := rad_pos j
  obtain ⟨i, hi⟩ := exists_ctr z (half_pos h0)
  refine ⟨i, j, hj.trans_le (min_le_left _ _), hi, fun x hx => hB ?_⟩
  have h1 := hj.trans_le (min_le_right _ _)
  rw [mem_closedBall] at hx
  rw [mem_ball]
  have h2 := dist_triangle x (ctr i) z
  rw [dist_comm (ctr i) z] at h2
  linarith

/-- The bump on the ball `(i, j)`. -/
def bumpF (i j : ℕ) : ContDiffBump (ctr i) := ⟨rad j / 2, rad j, half_pos (rad_pos j), half_lt_self (rad_pos j)⟩

/-- The normalized bump. -/
def bumpT (i j : ℕ) : PlaneTest :=
  ⟨(bumpF i j).normed volume, (bumpF i j).contDiff_normed, (bumpF i j).hasCompactSupport_normed, fun _ _ => trivial⟩

theorem tsupport_bumpT (i j : ℕ) : tsupport (bumpT i j : ℂ → ℝ) = closedBall (ctr i) (rad j) :=
  (bumpF i j).tsupport_normed_eq

/-- The average over a bump is close to the value for a Lipschitz function. -/
theorem bump_avg {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x ∈ U, ∀ y ∈ U, |g x - g y| ≤ L * ‖x - y‖) {i j : ℕ} (hs : closedBall (ctr i) (rad j) ⊆ U) {z : ℂ}
    (hz : z ∈ closedBall (ctr i) (rad j)) : |g z - ∫ x, g x * bumpT i j x| ≤ 2 * L * rad j := by
  have hc : ContinuousOn g U := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, dist_eq_norm]; exact hg x hx y hy
  obtain ⟨ψ, hψ⟩ := exists_test_window (W := ⟨U, hU⟩) (bumpT i j) (by rw [tsupport_bumpT]; exact hs)
  have hi : Integrable fun x => g x * bumpT i j x := by
    have := integrable_window ψ (g := g) hc
    rwa [hψ] at this
  have h1 : ∫ x, (bumpT i j : ℂ → ℝ) x = 1 := (bumpF i j).integral_normed
  have hb : Integrable (bumpT i j : ℂ → ℝ) := (bumpT i j).continuous.integrable_of_hasCompactSupport (bumpT i j).hasCompactSupport
  have h0 : ∀ x, 0 ≤ (bumpT i j : ℂ → ℝ) x := (bumpF i j).nonneg_normed
  have h2 : g z - ∫ x, g x * bumpT i j x = ∫ x, (g z - g x) * bumpT i j x := by
    simp_rw [sub_mul]
    rw [integral_sub (hb.const_mul _) hi, integral_const_mul, h1, mul_one]
  rw [h2]
  have h3 : ∀ x, ‖(g z - g x) * bumpT i j x‖ ≤ 2 * L * rad j * bumpT i j x := fun x => by
    rw [norm_mul, Real.norm_of_nonneg (h0 x)]
    by_cases hx : x ∈ closedBall (ctr i) (rad j)
    · refine mul_le_mul_of_nonneg_right ((hg z (hs hz) x (hs hx)).trans ?_) (h0 x)
      have : ‖z - x‖ ≤ 2 * rad j := by
        rw [← dist_eq_norm]
        have := dist_triangle_right z x (ctr i)
        rw [mem_closedBall] at hz hx
        linarith
      nlinarith
    · rw [show bumpT i j x = 0 from image_eq_zero_of_notMem_tsupport (by rwa [tsupport_bumpT]), mul_zero, mul_zero]
  refine (norm_integral_le_of_norm_le (hb.const_mul _) (.of_forall h3)).trans ?_
  rw [integral_const_mul, h1, mul_one]

/-- The indices. -/
abbrev TIdx := (ℕ × ℕ) ⊕ (Finset ℕ × CoordJ)

/-- The countable family. -/
def tests : TIdx → PlaneTest
  | .inl x => bumpT x.1 x.2
  | .inr x => liftTest (comb (N21_1Sealed.stdWin x.1) x.2)

/-- Two distributions on a window agree when they agree on the members of the family with support in
the window. -/
theorem eq_of_tests {U : Window} {f g : Test U → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k (hk : tsupport (tests k : ℂ → ℝ) ⊆ points U), f (toWin (tests k) hk) = g (toWin (tests k) hk))
    (ψ : Test U) : f ψ = g ψ := by
  obtain ⟨S, hKS, hSU⟩ := Classical.choose_spec N21_1Sealed.exists_windows (tsupport ψ) U
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  have hSU' : N21_1Sealed.stdWin S ≤ U := hSU
  let ψ' : Test (N21_1Sealed.stdWin S) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hKS⟩
  obtain ⟨c, hc⟩ := N21_1Sealed.exists_comb_tendsto (N21_1Sealed.stdWin S) ψ'
  have he : N2_3R.incl (N21_1Sealed.stdWin S) U ψ' = ψ := by
    ext z
    rw [N21_1Sealed.coe_incl hSU']
    rfl
  have hl := ((N2_3R.incl (N21_1Sealed.stdWin S) U).continuous.tendsto ψ').comp hc
  rw [he] at hl
  refine tendsto_nhds_unique (((hf.tendsto ψ).comp hl).congr fun k => ?_) ((hg.tendsto ψ).comp hl)
  have hk : tsupport (tests (.inr (S, c k)) : ℂ → ℝ) ⊆ points U :=
    (tsupport_liftTest (comb (N21_1Sealed.stdWin S) (c k))).trans hSU'
  have h1 : N2_3R.incl (N21_1Sealed.stdWin S) U (comb (N21_1Sealed.stdWin S) (c k)) = toWin (tests (.inr (S, c k))) hk := by
    ext z
    rw [N21_1Sealed.coe_incl hSU']
    rfl
  show f (N2_3R.incl _ _ _) = g (N2_3R.incl _ _ _)
  rw [h1]
  exact h _ hk

/-- Continuous functions with the same tested values are equal. -/
theorem eqOn_of_tested {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ ψ : Test ⟨U, hU⟩, ∫ z, f z * ψ z = ∫ z, g z * ψ z) : EqOn f g U := by
  have h1 : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → (f x - g x) = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hf.sub hg).locallyIntegrableOn hU.measurableSet) fun φ hφ hk hs => ?_
    let ψ : Test ⟨U, hU⟩ := ⟨φ, hφ, hk, hs⟩
    have h2 := h ψ
    have h3 := integrable_window ψ hf
    have h4 := integrable_window ψ hg
    have h5 : ∀ x, φ x • (f x - g x) = f x * ψ x - g x * ψ x := fun x => by
      show φ x * _ = f x * φ x - g x * φ x
      ring
    simp_rw [h5]
    rw [integral_sub h3 h4, h2, sub_self]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hU.measurableSet).2 (h1.mono fun x hx hxU => ?_)) hU hf hg
  exact sub_eq_zero.1 (hx hxU)

/-- **A continuous function which is weakly harmonic is harmonic.** -/
theorem harmonic_of_weak {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContinuousOn f U)
    (h : ∀ ψ : MarkovZB.zsSub U, ∫ z, f z * MarkovHarm.cmTestOn (U := ⟨U, hU⟩) ψ z = 0) : Harmonic U f := by
  let W : Window := ⟨U, hU⟩
  have hl : LocallyIntegrableOn f (points W) := hf.locallyIntegrableOn hU.measurableSet
  obtain ⟨g, hg, h1⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (regular W f) fun ψ => by
    rw [N25_2.regular_apply hl]; exact h ψ
  have hgc : ContinuousOn g U := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  have h2 := eqOn_of_tested hU hf hgc fun ψ => by rw [← h1, N25_2.regular_apply hl]
  intro z hz
  exact (InnerProductSpace.harmonicAt_congr_nhds (eventually_of_mem (hU.mem_nhds hz) h2)).2 (hg z hz)

end IGBlueprint.Lib.N21_2Fin
