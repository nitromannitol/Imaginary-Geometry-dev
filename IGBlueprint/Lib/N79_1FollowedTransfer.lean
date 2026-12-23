import IGBlueprint.Lib.N79_1RadialRay
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.N23_1FrontierInduction
import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.RegularStarts
import IGBlueprint.DiskMean

/-!
# Following the rays passes back through a time of the radial line

The clause that a radial line follows, at a time, the rays of a dense family: if it holds for the line restarted at an
earlier time, for the family read in the disk of the restart and for the field read there, then it holds for the line
itself. The rays are moved by `N79_1RadialRay.chart_ray`, whose conclusions for rational data are collected in
`Charts`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1FollowedTransfer

open IGBlueprint IGBlueprint.Lib N79_1 N79_1RadialRay N23_1 N23_1Fin RadSew

/-- the line with driver `W` follows, at time `t`, the rays of the family `Z` of the field `φ` (`FollowedAt` of the
root of 79.1) -/
def Clause (k s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (W : Angle) (φ : Fld dWin) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (radialTip W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (radialCoverTip W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip W (a + (b - a) * u).toNNReal)).subarc
        (ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the conclusion of the chart change of the rays for one choice of the data -/
def ChartAt (k s : ℝ) (G : ℂ → ℂ) (a0 : ℂ → ℝ) (z c c' : ℂ) (δ η ε δ' η' ε' β β' : ℚ) (φ' : Fld dWin) : Prop :=
  (δ : ℝ) < η → (η : ℝ) < ε → z ∈ Metric.ball c δ →
    (δ' : ℝ) < η' → (η' : ℝ) < ε' → G z ∈ Metric.ball c' δ' →
    (∀ u ∈ Metric.ball c ε, ‖u‖ < 1) → DifferentiableOn ℂ G (Metric.ball c ε) → InjOn G (Metric.ball c ε) →
    (∀ u ∈ Metric.ball c ε, ‖G u‖ < 1) → Metric.ball c' ε' ⊆ G '' Metric.ball c δ →
    Lift (Metric.ball c ε) G a0 →
    (∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
    (∀ u ∈ Metric.ball c ε, 0 < (G u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re) →
    ∀ φ : Fld dWin,
      restrictField (win (Metric.ball c η)) φ = pullAdd (win (Metric.ball c η)) G (correction k s β β' G a0) φ' →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧ MapsTo R unitInterval (Metric.closedBall c ε) ∧
        ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z φ =
          (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, ray k s β' (win (Metric.ball c' δ')) (win (Metric.ball c' η'))
          (win (Metric.ball c' ε')) (G z) φ' = Curve.ofFun fun u => pt (G (R (σ * u)))

/-- the conclusions of the chart change of the rays for all rational data, for the new field `φ'` -/
def Charts (k s : ℝ) (G : ℂ → ℂ) (a0 : ℂ → ℝ) (Z : ℕ → ℂ) (φ' : Fld dWin) : Prop :=
  ∀ (n : ℕ) (c c' : ℂ) (δ η ε δ' η' ε' β β' : ℚ), ratPoint c → ratPoint c' →
    ChartAt k s G a0 (Z n) c c' δ η ε δ' η' ε' β β' φ'

theorem ae_chartAt {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) (G : ℂ → ℂ) (a0 : ℂ → ℝ)
    (z c c' : ℂ) (δ η ε δ' η' ε' β β' : ℚ) (M : ℂ → ℝ) (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ' ∂gffLaw dWin M, ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ' := by
  by_cases h : (δ : ℝ) < η ∧ (η : ℝ) < ε ∧ z ∈ Metric.ball c δ ∧
      (δ' : ℝ) < η' ∧ (η' : ℝ) < ε' ∧ G z ∈ Metric.ball c' δ' ∧
      (∀ u ∈ Metric.ball c ε, ‖u‖ < 1) ∧ DifferentiableOn ℂ G (Metric.ball c ε) ∧ InjOn G (Metric.ball c ε) ∧
      (∀ u ∈ Metric.ball c ε, ‖G u‖ < 1) ∧ Metric.ball c' ε' ⊆ G '' Metric.ball c δ ∧
      Lift (Metric.ball c ε) G a0 ∧
      (∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (∀ u ∈ Metric.ball c ε, 0 < (G u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    filter_upwards [chart_ray hk hpg G a0 c z c' δ η ε δ' η' ε' s β β' h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 M hM] with φ' hφ'
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact hφ'
  · refine Eventually.of_forall fun φ' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => ?_
    exact absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ h

theorem ae_charts {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) (G : ℂ → ℂ) (a0 : ℂ → ℝ)
    (Z : ℕ → ℂ) (M : ℂ → ℝ) (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ' ∂gffLaw dWin M, Charts k s G a0 Z φ' := by
  have all : ∀ᵐ φ' ∂gffLaw dWin M, ∀ (n : ℕ) (x y x' y' δ η ε δ' η' ε' β β' : ℚ),
      ChartAt k s G a0 (Z n) ((x : ℂ) + (y : ℂ) * Complex.I) ((x' : ℂ) + (y' : ℂ) * Complex.I)
        δ η ε δ' η' ε' β β' φ' := by
    simp only [ae_all_iff]
    intro n x y x' y' δ η ε δ' η' ε' β β'
    exact ae_chartAt hk hpg s G a0 _ _ _ δ η ε δ' η' ε' β β' M hM
  filter_upwards [all] with φ' h
  intro n c c' δ η ε δ' η' ε' β β' hc hc'
  obtain ⟨x, y, rfl⟩ := hc
  obtain ⟨x', y', rfl⟩ := hc'
  exact h n x y x' y' δ η ε δ' η' ε' β β'

/-- a point near `v0 = ‖v0‖ e^{iθ}` lies in the half plane of every angle near `θ` -/
private theorem re_pos_near {v v0 : ℂ} {β θ : ℝ} (h0 : v0 = (‖v0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (hβ : |θ - β| ≤ 1 / 4) (hv : ‖v - v0‖ < ‖v0‖ / 2) : 0 < (v * Complex.exp (-(β : ℂ) * Complex.I)).re := by
  set E : ℂ := Complex.exp (-(β : ℂ) * Complex.I) with hE
  have hEn : ‖E‖ = 1 := by
    rw [hE, show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 : v0 * E = (‖v0‖ : ℂ) * Complex.exp (Complex.I * ((θ - β : ℝ) : ℂ)) := by
    conv_lhs => rw [h0]
    rw [hE, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 : ‖v0 * E - (‖v0‖ : ℂ)‖ ≤ ‖v0‖ * (1 / 4) := by
    rw [h1, ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rwa [Real.norm_eq_abs])
  have h3 : ‖v * E - (‖v0‖ : ℂ)‖ < ‖v0‖ := by
    have e : v * E - (‖v0‖ : ℂ) = (v - v0) * E + (v0 * E - (‖v0‖ : ℂ)) := by ring
    have n1 : ‖(v - v0) * E‖ = ‖v - v0‖ := by rw [norm_mul, hEn, mul_one]
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [n1]
    linarith [norm_nonneg (v - v0)]
  have h4 := (Complex.abs_re_le_norm (v * E - (‖v0‖ : ℂ))).trans_lt h3
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h4
  linarith [h4.1]

private theorem argAt_eq {v : ℂ} {β θ : ℝ} (hv : v ≠ 0) (h0 : v = (‖v‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (hβ : |θ - β| ≤ 1 / 4) : argAt β v = θ := by
  have h1 : v * Complex.exp (-(β : ℂ) * Complex.I) =
      (‖v‖ : ℂ) * (Complex.cos ((θ - β : ℝ) : ℂ) + Complex.sin ((θ - β : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_mul_I]
    conv_lhs => rw [h0]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hb := abs_le.1 hβ
  unfold argAt
  rw [h1, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hv)
    ⟨by linarith [Real.pi_gt_three, hb.1], by linarith [Real.pi_gt_three, hb.2]⟩]
  ring

private theorem exp_argAt (β : ℝ) (v : ℂ) :
    (‖v‖ : ℂ) * Complex.exp ((argAt β v : ℂ) * Complex.I) = v := by
  have h := Complex.norm_mul_exp_arg_mul_I (v * Complex.exp (-(β : ℂ) * Complex.I))
  have hn : ‖v * Complex.exp (-(β : ℂ) * Complex.I)‖ = ‖v‖ := by
    rw [norm_mul, show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hn] at h
  unfold argAt
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, h, mul_left_comm, ← Complex.exp_add]
  rw [show (β : ℂ) * Complex.I + -(β : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]

private theorem continuousOn_argAt {β : ℝ} {S : Set ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g S)
    (h : ∀ u ∈ S, 0 < (g u * Complex.exp (-(β : ℂ) * Complex.I)).re) :
    ContinuousOn (fun u => argAt β (g u)) S := by
  intro u hu
  refine continuousWithinAt_const.add ?_
  refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
    (f := fun v => g v * Complex.exp (-(β : ℂ) * Complex.I)) ?_ ((hg u hu).mul continuousWithinAt_const)
  exact Complex.continuousAt_arg (Or.inl (h u hu))

/-- a continuous real function with `exp (i h) = 1` on a preconnected set which vanishes somewhere is zero -/
private theorem eq_zero_of_exp {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℝ} (hc : ContinuousOn h S)
    (he : ∀ u ∈ S, Complex.exp ((h u : ℂ) * Complex.I) = 1) {u0 : ℂ} (hu0 : u0 ∈ S) (h0 : h u0 = 0) :
    ∀ u ∈ S, h u = 0 := by
  have hz : ∀ u ∈ S, ∃ n : ℤ, h u = n * (2 * π) := by
    intro u hu
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (he u hu)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  have hno : ∀ u ∈ S, h u ≠ π ∧ h u ≠ -π := by
    intro u hu
    obtain ⟨n, hn⟩ := hz u hu
    constructor
    · intro hp
      have : ((2 * n : ℤ) : ℝ) = 1 := by
        have h2 : (n : ℝ) * (2 * π) = 1 * π := by rw [← hn, hp, one_mul]
        have h3 : ((n : ℝ) * 2) * π = 1 * π := by rw [mul_assoc]; exact h2
        have h4 := mul_right_cancel₀ Real.pi_ne_zero h3
        push_cast; linarith
      have h5 : (2 * n : ℤ) = 1 := by exact_mod_cast this
      omega
    · intro hp
      have : ((2 * n : ℤ) : ℝ) = -1 := by
        have h2 : (n : ℝ) * (2 * π) = (-1) * π := by rw [← hn, hp, neg_one_mul]
        have h3 : ((n : ℝ) * 2) * π = (-1) * π := by rw [mul_assoc]; exact h2
        have h4 := mul_right_cancel₀ Real.pi_ne_zero h3
        push_cast; linarith
      have h5 : (2 * n : ℤ) = -1 := by exact_mod_cast this
      omega
  intro u hu
  obtain ⟨n, hn⟩ := hz u hu
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · exfalso
    have hle : h u ≤ -π := by
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      rw [hn]; nlinarith [Real.pi_pos]
    obtain ⟨w, hw, hwv⟩ := hS.intermediate_value hu hu0 hc
      (show -π ∈ Icc (h u) (h u0) from ⟨hle, by rw [h0]; linarith [Real.pi_pos]⟩)
    exact (hno w hw).2 hwv
  · simpa using hn
  · exfalso
    have hle : π ≤ h u := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [hn]; nlinarith [Real.pi_pos]
    obtain ⟨w, hw, hwv⟩ := hS.intermediate_value hu0 hu hc
      (show π ∈ Icc (h u0) (h u) from ⟨by rw [h0]; linarith [Real.pi_pos], hle⟩)
    exact (hno w hw).1 hwv

/-- the logarithm of the cover is the logarithm of the ratio of the inverse chart -/
theorem coverLog_eq_logRatio {W : Angle} (hA : AllGen W) (a : ℝ≥0) :
    EqOn (radialCoverLog W a) (logRatio D (radialInv W a) (-(a : ℝ))) D := by
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (a : ℝ)) :=
    (hA.cont.comp continuous_real_toNNReal).continuousOn
  set L : ℂ → ℂ := logRatio D (radialInv W a) (-(a : ℝ)) with hLdef
  obtain ⟨hLd, hL0, hLe⟩ := logRatio_radialInv (W := W) (T := a) hWc
  have hcov := radialCoverLog_spec hA.cont (hA.gen0 a)
  have h1 : ∀ z ∈ D, Complex.exp (radialCoverLog W a z) = Complex.exp (L z) := by
    intro z hz
    rw [hcov.2.2 z (subset_closure hz), hLe z hz]
  have h2 : ContinuousOn (fun z => (radialCoverLog W a z - L z).im) D :=
    Complex.continuous_im.comp_continuousOn ((hcov.1.mono subset_closure).sub hLd.continuousOn)
  have h3 : ∀ z ∈ D, (radialCoverLog W a z - L z).re = 0 := by
    intro z hz
    have h4 := congrArg (‖·‖) (h1 z hz)
    simp only [Complex.norm_exp] at h4
    rw [Complex.sub_re, Real.exp_injective h4, sub_self]
  have h4 : ∀ z ∈ D, (((radialCoverLog W a z - L z).im : ℂ)) * Complex.I = radialCoverLog W a z - L z := by
    intro z hz
    apply Complex.ext
    · rw [h3 z hz]; simp
    · simp
  have h5 := eq_zero_of_exp (S := D) (convex_ball (0 : ℂ) 1).isPreconnected h2
    (fun z hz => by rw [h4 z hz, Complex.exp_sub, h1 z hz, div_self (Complex.exp_ne_zero _)])
    (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)
    (by rw [hcov.2.1, show L 0 = ((-(a : ℝ) : ℝ) : ℂ) from hL0]; simp)
  intro z hz
  have h6 := h4 z hz
  rw [h5 z hz] at h6
  simp at h6
  exact sub_eq_zero.1 h6.symm

set_option maxHeartbeats 1600000 in
/-- **The clause passes back through the time `τ`.** -/
theorem clause_of_rest {k s : ℝ} {W : Angle} (hA : AllGen W) {τ t : ℝ≥0} (hτt : τ < t) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (Z : ℕ → ℂ) (φ φ' : Fld dWin)
    (hφ' : φ' = pullAdd dWin (radialInv W τ)
      (fun z => s * (logRatio D (radialInv W τ) (-(τ : ℝ)) z).im -
        chi k * (logDeriv D (radialInv W τ) (-(τ : ℝ)) z).im) φ)
    (hy : radialTip W t ∈ Ω) (hyn : radialTip W t ∉ radialTip W '' Icc 0 τ)
    (hch : Charts k s (radialMap W τ) (fun u => -(logDeriv D (radialInv W τ) (-(τ : ℝ)) (radialMap W τ u)).im) Z φ')
    (hnew : radialTip (shiftW W τ) (t - τ) ∈ radialMap W τ '' (Ω ∩ radialDomain W τ) →
      Clause k s (radialMap W τ '' (Ω ∩ radialDomain W τ))
        (fun n => if Z n ∈ radialDomain W τ then radialMap W τ (Z n) else 0) (shiftW W τ) φ' (t - τ)) :
    Clause k s Ω Z W φ t := by
  intro N hN e he
  set G : ℂ → ℂ := radialMap W τ with hGdef
  set F : ℂ → ℂ := radialInv W τ with hFdef
  set U : Set ℂ := radialDomain W τ with hUdef
  set W' : Angle := shiftW W τ with hW'def
  set s' : ℝ≥0 := t - τ with hs'def
  set y : ℂ := radialTip W t with hydef
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hgτ : diskGenerated W τ := hA.gen0 τ
  have hFc : ContinuousOn F (closure D) := hgτ.1
  have hFd : DifferentiableOn ℂ F D := hgτ.2.1
  have hFb : BijOn F D U := hgτ.2.2.1
  have hFG : InvOn G F D U := hgτ.2.2.2.1
  have hUc : U = connectedComponentIn (D \ radialTip W '' Icc 0 τ) 0 := hgτ.2.2.2.2.2
  have hUo : IsOpen U := RadGen.isOpen_radialDomain hWc
  have hUD : U ⊆ D := by
    intro z hz
    rw [hUc] at hz
    exact (connectedComponentIn_subset _ _ hz).1
  have hD : IsOpen D := Metric.isOpen_ball
  have hFU : ∀ x ∈ D, F x ∈ U := fun x hx => hFb.mapsTo hx
  have hGF : ∀ x ∈ D, G (F x) = x := fun x hx => hFG.1 hx
  have hFG' : ∀ z ∈ U, F (G z) = z := fun z hz => hFG.2 hz
  have hGU : ∀ z ∈ U, G z ∈ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hFb.surjOn hz
    rwa [hGF x hx]
  have hGi : InjOn G U := fun a ha b hb hab => by rw [← hFG' a ha, ← hFG' b hb, hab]
  have hGd : DifferentiableOn ℂ G U := fun z hz =>
    (N21_1Pair.radialMap_deriv_inverse hWc hz).differentiableAt.differentiableWithinAt
  have hG0 : G 0 = 0 := RadGen.radialMap_zero hWc
  have hF0 : F 0 = 0 := radialInv_zero hWc
  have hτs : τ + s' = t := add_tsub_cancel_of_le hτt.le
  have hs'0 : 0 < s' := tsub_pos_of_lt hτt
  have hg' : ∀ r : ℝ≥0, diskGenerated W' r := fun r => hA.gen τ r
  have hcis : ∀ x : ℝ, cis x ∈ closure D := by
    intro x
    rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball (0 : ℂ) one_ne_zero,
      Metric.mem_closedBall, dist_zero_right]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
  have hFcl : MapsTo (radialInv W' s') (closure D) (closure D) := by
    intro x hx
    have h1 : MapsTo (radialInv W' s') D D := by
      intro z hz
      have h2 := (hg' s').2.2.1.mapsTo hz
      rw [(hg' s').2.2.2.2.2] at h2
      exact (connectedComponentIn_subset _ _ h2).1
    exact h1.closure_of_continuousOn (hg' s').1 hx
  have htip : ∀ r : ℝ≥0, radialTip W (τ + r) = F (radialTip W' r) := fun r =>
    radialTip_add (W := W) hA.cont hFc (hg' r).1
  have htipcl : ∀ r : ℝ≥0, radialTip W' r ∈ closure D := by
    intro r
    have h1 : MapsTo (radialInv W' r) D D := by
      intro z hz
      have h2 := (hg' r).2.2.1.mapsTo hz
      rw [(hg' r).2.2.2.2.2] at h2
      exact (connectedComponentIn_subset _ _ h2).1
    exact h1.closure_of_continuousOn (hg' r).1 (hcis _)
  -- the tip at time `t` lies in the disk of the restart
  set x : ℂ := radialTip W' s' with hxdef
  have hyF : y = F x := by rw [hydef, ← hτs]; exact htip s'
  have hxcl : x ∈ closure D := htipcl s'
  have hyD : y ∈ D := (hΩD hy).1
  have hy0 : y ≠ 0 := fun h => (hΩD hy).2 h
  have hyU : y ∈ U := by
    have hycl : y ∈ closure U := by
      rw [hyF]
      have h1 : MapsTo F D U := hFb.mapsTo
      have h2 : ContinuousWithinAt F D x := (hFc x hxcl).mono subset_closure
      exact h2.mem_closure hxcl h1
    set T : Set ℂ := radialTip W '' Icc 0 τ with hTdef
    have hTc : IsClosed T := (isCompact_Icc.image hA.tip0).isClosed
    have hVo : IsOpen (D \ T) := hD.sdiff hTc
    have hyV : y ∈ D \ T := ⟨hyD, hyn⟩
    have hCo : IsOpen (connectedComponentIn (D \ T) y) := hVo.connectedComponentIn
    obtain ⟨z, hzC, hzU⟩ := mem_closure_iff.1 hycl _ hCo (mem_connectedComponentIn hyV)
    rw [hUc] at hzU ⊢
    rw [connectedComponentIn_eq hzU, ← connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hyV
  have hxD : x ∈ D ∧ G y = x := by
    obtain ⟨x0, hx0, hx0y⟩ := hFb.surjOn hyU
    have hGy : G y = x0 := by rw [← hx0y]; exact hGF x0 hx0
    have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
    have h1 : Tendsto F (𝓝[D] x) (𝓝 y) := by
      rw [hyF]
      exact (hFc x hxcl).mono subset_closure
    have h2 : Tendsto (fun z => G (F z)) (𝓝[D] x) (𝓝 (G y)) :=
      (hGd.continuousOn.continuousAt (hUo.mem_nhds hyU)).tendsto.comp h1
    have h3 : Tendsto (fun z => G (F z)) (𝓝[D] x) (𝓝 x) := by
      refine (tendsto_id.mono_left (nhdsWithin_le_nhds (a := x) (s := D))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hGF z hz).symm
    have h4 : G y = x := tendsto_nhds_unique h2 h3
    exact ⟨by rw [← h4, hGy]; exact hx0, h4⟩
  obtain ⟨hxD, hGy⟩ := hxD
  have hx0 : x ≠ 0 := by
    intro h
    apply hy0
    rw [hyF, h, hF0]
  -- the old balls
  have hGc : ContinuousAt G y := hGd.continuousOn.continuousAt (hUo.mem_nhds hyU)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := by
    have h1 : ∀ᶠ z in 𝓝 y, G z ∈ Metric.ball x (‖x‖ / 8) := by
      have h2 := hGc.tendsto
      rw [hGy] at h2
      exact h2.eventually (Metric.ball_mem_nhds _ (by have := norm_pos_iff.2 hx0; positivity))
    filter_upwards [hN, hΩ.mem_nhds hy, hUo.mem_nhds hyU, h1] with z h2 h3 h4 h5
    exact ⟨h2, h3, h4, h5⟩
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r0 : ℝ := min r1 (‖y‖ / 8) with hr0def
  have hr0 : 0 < r0 := lt_min hr1 (by have := norm_pos_iff.2 hy0; positivity)
  obtain ⟨c, hcr, hcy⟩ : ∃ c : ℂ, ratPoint c ∧ dist y c < r0 / 16 := by
    have h16 : (0 : ℝ) < r0 / 32 := by positivity
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y.re - r0 / 32 < y.re + r0 / 32 by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y.im - r0 / 32 < y.im + r0 / 32 by linarith)
    refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ⟨p, q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(y - ((p : ℂ) + (q : ℂ) * Complex.I)).re| < r0 / 32 := by
      rw [abs_lt]; simp; constructor <;> linarith
    have e2 : |(y - ((p : ℂ) + (q : ℂ) * Complex.I)).im| < r0 / 32 := by
      rw [abs_lt]; simp; constructor <;> linarith
    linarith
  obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn (show r0 / 16 < r0 / 8 by linarith)
  obtain ⟨η, hη1, hη2⟩ := exists_rat_btwn (show r0 / 8 < r0 / 4 by linarith)
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (show r0 / 4 < r0 / 2 by linarith)
  have hδη : (δ : ℝ) < η := hδ2.trans hη1
  have hηε : (η : ℝ) < ε := hη2.trans hε1
  have hyc : y ∈ Metric.ball c δ := by rw [Metric.mem_ball]; linarith
  have hsub : Metric.closedBall c ε ⊆ Metric.ball y r0 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    calc dist z y ≤ dist z c + dist c y := dist_triangle _ _ _
      _ < r0 := by rw [dist_comm c y]; linarith
  have hin : ∀ z ∈ Metric.closedBall c ε, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := fun z hz =>
    hball z (Metric.ball_subset_ball (min_le_left _ _) (hsub hz))
  have hinb : ∀ z ∈ Metric.ball c ε, z ∈ N ∧ z ∈ Ω ∧ z ∈ U ∧ G z ∈ Metric.ball x (‖x‖ / 8) := fun z hz =>
    hin z (Metric.ball_subset_closedBall hz)
  have hbε : Metric.ball c ε ⊆ U := fun z hz => (hinb z hz).2.2.1
  have hbδ : Metric.ball c δ ⊆ Metric.ball c ε := Metric.ball_subset_ball (hδη.trans hηε).le
  have hbη : Metric.ball c η ⊆ Metric.ball c ε := Metric.ball_subset_ball hηε.le
  -- the new neighbourhood
  set N' : Set ℂ := G '' Metric.ball c δ with hN'def
  have hN'o : IsOpen N' := by
    have e : N' = D ∩ F ⁻¹' Metric.ball c δ := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huU := hbε (hbδ hu)
        exact ⟨hGU u huU, by rw [mem_preimage, hFG' u huU]; exact hu⟩
      · rintro ⟨hv, hv'⟩
        exact ⟨F v, hv', hGF v hv⟩
    rw [e]
    exact (hFc.mono subset_closure).isOpen_inter_preimage hD Metric.isOpen_ball
  have hxN' : x ∈ N' := ⟨y, hyc, hGy⟩
  have htip'c : Continuous (radialTip W') := hA.tip τ
  obtain ⟨e1, he1, htip'near⟩ : ∃ e1 > 0, ∀ r : ℝ≥0, |(r : ℝ) - s'| < e1 → radialTip W' r ∈ N' := by
    have h1 : radialTip W' ⁻¹' N' ∈ 𝓝 s' := htip'c.continuousAt.preimage_mem_nhds (hN'o.mem_nhds hxN')
    obtain ⟨e1, he1, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨e1, he1, fun r hr => h2 ?_⟩
    rw [Metric.mem_ball, NNReal.dist_eq]
    exact hr
  set e' : ℝ := min e (min (1 / 4) e1) with he'def
  have he' : 0 < e' := lt_min he (lt_min (by norm_num) he1)
  have he'e : e' ≤ e := min_le_left _ _
  have he'4 : e' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he'1 : e' ≤ e1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, c', δ', η', ε', β', a', b', hc'r, hδη', hηε', hball', hZ', ha'0, ha's, hsb', hsa', hbs', hβ'near,
    _, hsubarc⟩ := hnew (show x ∈ G '' (Ω ∩ U) from ⟨y, ⟨hy, hyU⟩, hGy⟩) N' (hN'o.mem_nhds hxN') e' he'
  have hδη'' : (δ' : ℝ) < η' := by exact_mod_cast hδη'
  have hηε'' : (η' : ℝ) < ε' := by exact_mod_cast hηε'
  -- the point of the new family
  have hZ'ε : (if Z n ∈ U then G (Z n) else 0) ∈ N' ∩ (G '' (Ω ∩ U)) :=
    hball' (Metric.ball_subset_ball (hδη''.trans hηε'').le hZ')
  have h0Ω : (0 : ℂ) ∉ G '' (Ω ∩ U) := by
    rintro ⟨u, ⟨huΩ, huU⟩, hu0⟩
    have : u = 0 := by rw [← hFG' u huU, hu0, hF0]
    exact (hΩD huΩ).2 this
  have hZU : Z n ∈ U := by
    by_contra h
    rw [if_neg h] at hZ'ε
    exact h0Ω hZ'ε.2
  dsimp only at hZ'
  rw [if_pos hZU] at hZ' hZ'ε
  have hZδ : Z n ∈ Metric.ball c δ := by
    obtain ⟨u, hu, huZ⟩ := hZ'ε.1
    have : u = Z n := hGi (hbε (hbδ hu)) hZU huZ
    exact this ▸ hu
  -- the base point
  set r : ℝ≥0 := a'.toNNReal with hrdef
  have hr : (r : ℝ) = a' := Real.coe_toNNReal _ ha'0.le
  set v0 : ℂ := radialTip W' r with hv0def
  set u0 : ℂ := radialTip W (τ + r) with hu0def
  have hv0N' : v0 ∈ N' := by
    refine htip'near r ?_
    rw [hr, abs_lt]
    constructor <;> linarith
  have hu0F : u0 = F v0 := htip r
  obtain ⟨u1, hu1, hu1v⟩ := hv0N'
  have hu1u0 : u1 = u0 := by rw [hu0F, ← hu1v]; exact (hFG' u1 (hbε (hbδ hu1))).symm
  have hu0δ : u0 ∈ Metric.ball c δ := hu1u0 ▸ hu1
  have hu0ε : u0 ∈ Metric.ball c ε := hbδ hu0δ
  have hGu0 : G u0 = v0 := by rw [← hu1u0]; exact hu1v
  have hv0D : v0 ∈ D := hGu0 ▸ hGU u0 (hbε hu0ε)
  -- the two arguments at the base point
  set θ' : ℝ := (radialCoverTip W' r).re with hθ'def
  set θ : ℝ := (radialCoverTip W (τ + r)).re with hθdef
  have hpolar : ∀ (V : Angle) (m : ℝ≥0), Continuous V → diskGenerated V m →
      radialTip V m = (‖radialTip V m‖ : ℂ) * Complex.exp (((radialCoverTip V m).re : ℂ) * Complex.I) := by
    intro V m hV hg
    have h1 := radialCoverTip_exp hV hg
    set z := radialCoverTip V m
    have h2 : Complex.exp (Complex.I * z) = (Real.exp (-z.im) : ℂ) * Complex.exp ((z.re : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    have h3 : ‖radialTip V m‖ = Real.exp (-z.im) := by
      rw [← h1, h2, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h3, ← h2, h1]
  have hW'c : Continuous W' := continuous_shiftW hA.cont τ
  have hv0p : v0 = (‖v0‖ : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) := hpolar W' r hW'c (hg' r)
  have hu0p : u0 = (‖u0‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := hpolar W (τ + r) hA.cont (hA.gen0 _)
  set L : ℂ → ℂ := logRatio D F (-(τ : ℝ)) with hLdef
  obtain ⟨hLd, hL0, hLe⟩ := logRatio_radialInv (W := W) (T := τ) hWc
  have hθθ : θ = θ' + (L v0).im := by
    have hEq : EqOn (radialCoverLog W τ) L D := coverLog_eq_logRatio hA τ
    have hadd := radialCoverTip_add (W := W) hA.cont (s := τ) (t := r) hgτ (hg' r) (hA.gen0 _)
    have hexp : Complex.exp (Complex.I * radialCoverTip W' r) = v0 := radialCoverTip_exp hW'c (hg' r)
    rw [hθdef, hadd]
    unfold radialCoverInv
    rw [hexp, hEq hv0D]
    simp [hθ'def]
    rfl
  -- the old angle
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ - e' < θ + e' by linarith)
  have hβθ : |θ - (β : ℝ)| < e' := by rw [abs_lt]; constructor <;> linarith
  have hβ'θ : |θ' - (β' : ℝ)| < e' := by rw [abs_sub_comm]; exact hβ'near
  have hux : ∀ u ∈ Metric.ball c ε, ‖u - u0‖ < ‖u0‖ / 2 := by
    intro u hu
    have h1 := hsub (Metric.ball_subset_closedBall hu)
    have h2 := hsub (Metric.ball_subset_closedBall hu0ε)
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have h3 : r0 ≤ ‖y‖ / 8 := min_le_right _ _
    have h4 : ‖u - u0‖ ≤ ‖u - y‖ + ‖u0 - y‖ := by
      rw [norm_sub_rev u0 y]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h5 : ‖y‖ - ‖u0‖ ≤ ‖u0 - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have := norm_pos_iff.2 hy0
    linarith
  have hGx : ∀ u ∈ Metric.ball c ε, ‖G u - v0‖ < ‖v0‖ / 2 := by
    intro u hu
    have h1 := (hinb u hu).2.2.2
    have h2 := (hinb u0 hu0ε).2.2.2
    rw [hGu0] at h2
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have h4 : ‖G u - v0‖ ≤ ‖G u - x‖ + ‖v0 - x‖ := by
      rw [norm_sub_rev v0 x]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h5 : ‖x‖ - ‖v0‖ ≤ ‖v0 - x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have := norm_pos_iff.2 hx0
    linarith
  have hhβ : ∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re := fun u hu =>
    re_pos_near hu0p (hβθ.le.trans he'4) (hux u hu)
  have hhβ' : ∀ u ∈ Metric.ball c ε, 0 < (G u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re := fun u hu =>
    re_pos_near hv0p (hβ'θ.le.trans he'4) (hGx u hu)
  have hne : ∀ u ∈ Metric.ball c ε, u ≠ 0 := by
    intro u hu h
    have := hhβ u hu
    rw [h] at this
    simp at this
  have hGne : ∀ u ∈ Metric.ball c ε, G u ≠ 0 := by
    intro u hu h
    have := hhβ' u hu
    rw [h] at this
    simp at this
  have hGball : ContinuousOn G (Metric.ball c ε) := hGd.continuousOn.mono hbε
  have hGmaps : MapsTo G (Metric.ball c ε) D := fun u hu => hGU u (hbε hu)
  have hdiff : ∀ u ∈ Metric.ball c ε, argAt β u - argAt β' (G u) = (L (G u)).im := by
    have hc : ContinuousOn (fun u => argAt β u - argAt β' (G u) - (L (G u)).im) (Metric.ball c ε) :=
      ((continuousOn_argAt (g := id) continuousOn_id hhβ).sub (continuousOn_argAt hGball hhβ')).sub
        (Complex.continuous_im.comp_continuousOn (hLd.continuousOn.comp hGball hGmaps))
    have h1 := eq_zero_of_exp (convex_ball c (ε : ℝ)).isPreconnected hc (u0 := u0) (by
      intro u hu
      have hu0' := hne u hu
      have hv0' := hGne u hu
      have h2 : Complex.exp (L (G u)) = u / G u := by
        rw [hLe (G u) (hGmaps hu), if_neg hv0']
        exact congrArg (· / G u) (hFG' u (hbε hu))
      have h3 : Complex.exp (((L (G u)).im : ℂ) * Complex.I) = (u / G u) / (‖u / G u‖ : ℂ) := by
        rw [← h2, Complex.norm_exp, eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne'), mul_comm,
          Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have hpu : Complex.exp ((argAt β u : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast (norm_pos_iff.2 hu0').ne'), mul_comm, exp_argAt]
      have hpv : Complex.exp ((argAt β' (G u) : ℂ) * Complex.I) = G u / (‖G u‖ : ℂ) := by
        rw [eq_div_iff (by exact_mod_cast (norm_pos_iff.2 hv0').ne'), mul_comm, exp_argAt]
      rw [Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, hpu, hpv,
        h3, norm_div, Complex.ofReal_div]
      have n1 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hu0').ne'
      have n2 : (‖G u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hv0').ne'
      field_simp) hu0ε (by
      have h2 : argAt β u0 = θ := argAt_eq (hne u0 hu0ε) hu0p (hβθ.le.trans he'4)
      have h3 : argAt β' (G u0) = θ' := by
        rw [hGu0]
        exact argAt_eq (hGu0 ▸ hGne u0 hu0ε) hv0p (hβ'θ.le.trans he'4)
      rw [h2, h3, hGu0, hθθ]
      ring)
    intro u hu
    linarith [h1 u hu]
  -- the argument of the derivative
  set LD : ℂ → ℂ := logDeriv D F (-(τ : ℝ)) with hLDdef
  obtain ⟨hLDd, _, hLDe⟩ := N21_1Pair.radialInv_logDeriv_spec (W := W) (T := τ) hWc
  set a0 : ℂ → ℝ := fun u => -(LD (G u)).im with ha0def
  have ha0c : ContinuousOn a0 (Metric.ball c ε) :=
    (Complex.continuous_im.comp_continuousOn (hLDd.continuousOn.comp hGball hGmaps)).neg
  have ha0 : Lift (Metric.ball c ε) G a0 := by
    refine ⟨ha0c, fun u hu => ?_⟩
    have h1 : deriv G u = Complex.exp (-(LD (G u))) := by
      rw [Complex.exp_neg, hLDe (G u) (hGmaps hu)]
      exact (N21_1Pair.radialMap_deriv_inverse hWc (hbε hu)).deriv
    refine ⟨by rw [h1]; exact Complex.exp_ne_zero _, ?_⟩
    rw [h1, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [ha0def]
  -- the old field through the new one
  set κ : ℂ → ℝ := correction k s β β' G a0 with hκdef
  have hκc : ContinuousOn κ (Metric.ball c ε) := by
    refine ((continuousOn_const.mul (continuousOn_argAt hGball hhβ')).sub (continuousOn_const.mul ha0c)).sub
      (continuousOn_const.mul (continuousOn_argAt (g := id) continuousOn_id hhβ))
  set f : ℂ → ℝ := fun z => s * (L z).im - chi k * (LD z).im with hfdef
  have hfc : ContinuousOn f D :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hLd.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hLDd.continuousOn))
  have hfield : restrictField (win (Metric.ball c η)) φ = pullAdd (win (Metric.ball c η)) G κ φ' := by
    have hpts : points (win (Metric.ball c η)) = Metric.ball c η := Metric.isOpen_ball.interior_eq
    have hdw : points dWin = D := hD.interior_eq
    have hle : win (Metric.ball c η) ≤ dWin := by
      show points (win (Metric.ball c η)) ⊆ points dWin
      rw [hpts, hdw]
      exact fun z hz => hUD (hbε (hbη hz))
    rw [hφ', N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := win (Metric.ball c η)) (f := F) (g := G)
      (a := f) (b := κ) (by rw [hdw]; exact hFd) (by rw [hdw]; exact RadGen.injOn_radialInv hWc)
      (by rw [hdw]; exact fun z hz => hUD (hFU z hz)) (by rw [hdw]; exact hfc)
      (by rw [hpts]; exact hGd.mono (hbη.trans hbε)) (by rw [hpts]; exact hGi.mono (hbη.trans hbε))
      (by rw [hpts, hdw]; exact hGmaps.mono_left hbη) (by rw [hpts]; exact hκc.mono hbη),
      ← N21_2.pullAdd_id_restrict hle]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      rw [hpts] at hz
      exact (hFG' z (hbε (hbη hz))).symm
    · intro z hz
      rw [hpts] at hz
      have h1 := hdiff z (hbη hz)
      simp only [hfdef, hκdef, correction, ha0def]
      rw [← h1]
      ring
  -- the rays
  have hZ'ball : G (Z n) ∈ Metric.ball c' δ' := hZ'
  obtain ⟨R, hRc, hRm, hray, σ, hσ, hray'⟩ := hch n c c' δ η ε δ' η' ε' β β' hcr hc'r hδη hηε hZδ hδη'' hηε'' hZ'ball
    (fun u hu => by
      have := hUD (hbε hu)
      rwa [D, Metric.mem_ball, dist_zero_right] at this)
    (hGd.mono hbε) (hGi.mono hbε)
    (fun u hu => by
      have := hGmaps hu
      rwa [D, Metric.mem_ball, dist_zero_right] at this)
    (fun z hz => (hball' hz).1) ha0 hhβ hhβ' φ hfield
  -- the old clause
  have hab' : a' < b' := ha's.trans hsb'
  have htime : ∀ u ∈ unitInterval, ((τ : ℝ) + a' + ((τ : ℝ) + b' - ((τ : ℝ) + a')) * u).toNNReal =
      τ + (a' + (b' - a') * u).toNNReal := by
    intro u hu
    have h1 : 0 ≤ a' + (b' - a') * u := by
      have := mul_nonneg (sub_nonneg.2 hab'.le) hu.1
      linarith
    rw [← toNNReal_add h1]
    congr 1
    ring
  have hs'r : (s' : ℝ) = t - τ := NNReal.coe_sub hτt.le
  have har : ((τ : ℝ) + a').toNNReal = τ + r := toNNReal_add ha'0.le
  refine ⟨n, c, δ, η, ε, β, τ + a', τ + b', hcr, by exact_mod_cast hδη, by exact_mod_cast hηε,
    fun z hz => ⟨(hinb z hz).1, (hinb z hz).2.1⟩, hZδ, by positivity, by linarith, by linarith, by linarith,
    by linarith, ?_, hhβ, ?_⟩
  · rw [har, abs_sub_comm]
    exact hβθ.trans_le he'e
  · rw [hray]
    set A : ℝ → ℂ := fun u => radialTip W' (a' + (b' - a') * u).toNNReal with hAdef
    set B : ℝ → ℂ := fun u => G (R (σ * u)) with hBdef
    have hAc : ContinuousOn A unitInterval :=
      (htip'c.comp (continuous_real_toNNReal.comp (by fun_prop))).continuousOn
    have hσI : MapsTo (fun u => σ * u) unitInterval unitInterval := fun u hu =>
      ⟨mul_nonneg hσ.1.le hu.1, by nlinarith [hσ.1, hσ.2, hu.1, hu.2]⟩
    have hRσ : ContinuousOn (fun u => R (σ * u)) unitInterval :=
      hRc.comp (continuous_const.mul continuous_id).continuousOn hσI
    have hRσm : MapsTo (fun u => R (σ * u)) unitInterval (Metric.closedBall c ε) := fun u hu => hRm (hσI hu)
    have hBc : ContinuousOn B unitInterval :=
      (hGd.continuousOn.mono fun z hz => (hin z hz).2.2.1).comp hRσ hRσm
    have hBm : MapsTo B unitInterval (closure D) := fun u hu =>
      subset_closure (hGU _ (hin _ (hRσm hu)).2.2.1)
    have hAm : MapsTo A unitInterval (closure D) := fun u _ => htipcl _
    have h1 : (Curve.ofFun fun u => pt (A u)).subarc (Curve.ofFun fun u => pt (B u)) := by
      dsimp only at hsubarc
      rw [if_pos hZU] at hsubarc
      rw [hray'] at hsubarc
      exact hsubarc
    have hFpt : ContinuousOn (atInfinity F) (Curve.ofFun fun u => pt (B u)).trace := by
      have h2 : ContinuousOn (atInfinity F) (pt '' closure D) := by
        refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
        exact OnePoint.continuous_coe.comp_continuousOn hFc
      refine h2.mono ?_
      rw [N30_2Trace.trace_ofFun (f := fun u => pt (B u)) (OnePoint.continuous_coe.comp_continuousOn hBc)]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨B u, hBm hu, rfl⟩
    have h2 : ((Curve.ofFun fun u => pt (A u)).map (atInfinity F)).subarc
        ((Curve.ofFun fun u => pt (B u)).map (atInfinity F)) := by
      obtain ⟨p, hp, q, hq, e⟩ := h1
      set Y : Curve := Curve.ofFun fun u => pt (B u)
      have hK : IsCompact Y.trace := isCompact_Icc.image (N17_2Window.continuous_run Y)
      set g : RawCurve := N17_2Chart.comp (atInfinity F) Y.rep hFpt fun u => N17_2Chart.rep_mem_trace Y u with hg
      have hGc : Continuous fun u : ℝ => g (projIcc 0 1 zero_le_one u) := g.continuous.comp continuous_projIcc
      have e1 : (Y.part p q).map (atInfinity F) =
          Curve.ofFun fun u => g (projIcc 0 1 zero_le_one (p + (q - p) * u)) := by
        rw [N17_2Raw.part_map hK subset_rfl hFpt]
        exact (N17_2Chart.ofFun_eq fun _ => rfl).symm
      have e2 : Y.map (atInfinity F) = Curve.ofFun fun u => g (projIcc 0 1 zero_le_one u) := by
        rw [N17_2Chart.map_eq hK subset_rfl hFpt]
        refine (N17_2Chart.ofFun_eq fun u => ?_).symm
        rw [projIcc_of_mem zero_le_one u.2]
      rw [← e, e1, e2]
      exact N79_1SubarcKit.ofFun_window_subarc (F := fun u => g (projIcc 0 1 zero_le_one u)) hGc.continuousOn
        hp.1 hq.1 hq.2
    rw [map_ofFun_pt hAc hAm hFc, map_ofFun_pt hBc hBm hFc] at h2
    have eA : (Curve.ofFun fun u => pt (F (A u))) =
        Curve.ofFun fun u => pt (radialTip W ((τ : ℝ) + a' + ((τ : ℝ) + b' - ((τ : ℝ) + a')) * u).toNNReal) := by
      apply N34_3.ofFun_congr
      intro u
      rw [htime u u.2, htip]
    have eB : (Curve.ofFun fun u => pt (F (B u))) = Curve.ofFun fun u => pt (R (σ * u)) := by
      apply N34_3.ofFun_congr
      intro u
      simp only [hBdef]
      rw [hFG' _ (hin _ (hRσm u.2)).2.2.1]
    rw [eA, eB] at h2
    refine N79_1SubarcKit.subarc_of_subarc_window (F := fun u => pt (R u))
      (OnePoint.continuous_coe.comp_continuousOn hRc) (α := 0) (β := σ) le_rfl hσ.1.le hσ.2 ?_
    simpa only [sub_zero, zero_add] using h2

end IGBlueprint.Lib.N79_1FollowedTransfer
