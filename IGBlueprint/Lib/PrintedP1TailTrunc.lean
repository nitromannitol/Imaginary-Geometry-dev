import IGBlueprint.Lib.PrintedP1TailLimit
import IGBlueprint.Lib.PrintedP1GreenClosure
import IGBlueprint.Lib.N37_3CM
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-!
# A bounded harmonic function with zero boundary values has finite energy

Let `u` be harmonic on the window `A` and `ζ` a smooth cut-off such that `u` is bounded on the
support of `ζ` and tends to `0` at the boundary points of `A` in that support, except finitely many.
Then `ζ u` is in the zero boundary Dirichlet space of `A`. The values of `u` are truncated, the
exceptional points are cut out (in the plane this costs a bounded energy at every scale), and the
Caccioppoli inequality bounds the energy of the resulting test functions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.Tail

/-- Odd smooth truncations of the values, with the weight used in the Caccioppoli inequality. -/
theorem exists_trunc {ε : ℝ} (hε : 0 < ε) : ∃ h k H : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ H ∧
    (∀ t, HasDerivAt h (k t) t) ∧ (∀ t, HasDerivAt H (k t ^ 2) t) ∧ Continuous k ∧
    (∀ t, |t| ≤ ε → h t = 0 ∧ H t = 0 ∧ k t = 0) ∧ (∀ t, |h t| ≤ |t|) ∧
    (∀ t, |h t - t| ≤ 2 * ε) ∧ ∀ t, |H t| ≤ k t * |h t| := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t => Real.smoothTransition ((t ^ 2 - ε ^ 2) / (3 * ε ^ 2)) :=
    ⟨_, rfl⟩
  have hks : ContDiff ℝ ∞ k := by
    rw [hk]
    exact Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hkc : Continuous k := hks.continuous
  have hk0 : ∀ t, 0 ≤ k t := fun t => by rw [hk]; exact Real.smoothTransition.nonneg _
  have hk1 : ∀ t, k t ≤ 1 := fun t => by rw [hk]; exact Real.smoothTransition.le_one _
  have hkz : ∀ t, |t| ≤ ε → k t = 0 := fun t ht => by
    rw [hk]
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this
    linarith
  have hke : ∀ t, 2 * ε ≤ t → k t = 1 := fun t ht => by
    rw [hk]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    have := pow_le_pow_left₀ (by positivity) ht 2
    linarith
  have hkm : ∀ s t, 0 ≤ s → s ≤ t → k s ≤ k t := fun s t hs hst => by
    rw [hk]
    refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ (by positivity))
    have := pow_le_pow_left₀ hs hst 2
    linarith
  have hkev : ∀ t, k (-t) = k t := fun t => by rw [hk]; simp only [neg_sq]
  have prim : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → (∀ t, q (-t) = q t) →
      ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∀ t, HasDerivAt Q (q t) t) ∧ (∀ t, Q (-t) = -Q t) ∧
        ∀ t, Q t = ∫ s in (0:ℝ)..t, q s := by
    intro q hq hqe
    have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, q s) (q t) t := fun t =>
      hq.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
    refine ⟨fun t => ∫ s in (0:ℝ)..t, q s, ?_, hd, fun t => ?_, fun _ => rfl⟩
    · refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
      rw [show deriv (fun t => ∫ s in (0:ℝ)..t, q s) = q from funext fun t => (hd t).deriv]
      exact hq
    · have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := t) q
      simp only [hqe, neg_zero] at this
      show (∫ s in (0:ℝ)..(-t), q s) = -∫ s in (0:ℝ)..t, q s
      rw [this, intervalIntegral.integral_symm]
  obtain ⟨h, hhs, hhd, hho, hhi⟩ := prim k hks hkev
  obtain ⟨H, hHs, hHd, hHo, hHi⟩ := prim (fun t => k t ^ 2) (hks.pow 2) (fun t => by rw [hkev])
  have ii : ∀ (q : ℝ → ℝ), Continuous q → ∀ a b : ℝ, IntervalIntegrable q volume a b :=
    fun q hq a b => hq.intervalIntegrable a b
  -- the bounds for nonnegative arguments
  have pos : ∀ t, 0 ≤ t → (t ≤ ε → h t = 0 ∧ H t = 0) ∧ 0 ≤ h t ∧ h t ≤ t ∧ t - h t ≤ 2 * ε ∧
      0 ≤ H t ∧ H t ≤ k t * h t := by
    intro t ht
    have h0 : 0 ≤ h t := by
      rw [hhi]; exact intervalIntegral.integral_nonneg ht fun s _ => hk0 s
    have h1 : h t ≤ t := by
      rw [hhi]
      refine (intervalIntegral.integral_mono_on ht (ii k hkc _ _)
        (ii (fun _ => 1) continuous_const _ _) fun s _ => hk1 s).trans ?_
      simp
    have hz : ∀ b, 0 ≤ b → b ≤ ε → h b = 0 ∧ H b = 0 := by
      intro b hb hbe
      have : ∀ s ∈ uIcc 0 b, k s = 0 := fun s hs => by
        rw [uIcc_of_le hb] at hs
        exact hkz s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hbe)
      constructor
      · rw [hhi, intervalIntegral.integral_congr (g := fun _ => 0) this,
          intervalIntegral.integral_zero]
      · rw [hHi, intervalIntegral.integral_congr (g := fun _ => 0)
          (fun s hs => show k s ^ 2 = 0 by rw [this s hs]; ring), intervalIntegral.integral_zero]
    refine ⟨hz t ht, h0, h1, ?_, ?_, ?_⟩
    · rcases le_total t (2 * ε) with h2 | h2
      · linarith
      have e : h t = h (2 * ε) + (t - 2 * ε) := by
        rw [hhi, hhi, ← intervalIntegral.integral_add_adjacent_intervals (ii k hkc 0 (2 * ε))
          (ii k hkc (2 * ε) t), intervalIntegral.integral_congr (a := 2 * ε) (b := t)
          (g := fun _ => 1) (fun s hs => by rw [uIcc_of_le h2] at hs; exact hke s hs.1)]
        simp
      have : 0 ≤ h (2 * ε) := by
        rw [hhi]; exact intervalIntegral.integral_nonneg (by positivity) fun s _ => hk0 s
      linarith
    · rw [hHi]; exact intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
    · rw [hHi, hhi, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht (ii _ (hkc.pow 2) _ _)
        (ii _ (continuous_const.mul hkc) _ _) fun s hs => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hkm s t hs.1 hs.2) (hk0 s)
  have abs' : ∀ t, ∃ a, 0 ≤ a ∧ a = |t| ∧ |h t| = |h a| ∧ |H t| = |H a| ∧ k t = k a ∧
      |h t - t| = |h a - a| := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact ⟨t, ht, (abs_of_nonneg ht).symm, rfl, rfl, rfl, rfl⟩
    refine ⟨-t, neg_nonneg.2 ht, (abs_of_nonpos ht).symm, by rw [hho, abs_neg], by rw [hHo, abs_neg],
      (hkev t).symm, ?_⟩
    rw [hho, ← abs_neg]
    congr 1
    ring
  refine ⟨h, k, H, hhs, hHs, hhd, hHd, hkc, fun t ht => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, ha, hat, e1, e2, e3, -⟩ := abs' t
    have hz := (pos a ha).1 (hat ▸ ht)
    refine ⟨abs_eq_zero.1 (by rw [e1, hz.1, abs_zero]), abs_eq_zero.1 (by rw [e2, hz.2, abs_zero]),
      hkz t ht⟩
  · obtain ⟨a, ha, hat, e1, -⟩ := abs' t
    obtain ⟨-, p1, p2, -⟩ := pos a ha
    rw [e1, ← hat, abs_of_nonneg p1]
    exact p2
  · obtain ⟨a, ha, -, -, -, -, e4⟩ := abs' t
    obtain ⟨-, -, p2, p3, -⟩ := pos a ha
    rw [e4, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 p2)]
    exact p3
  · obtain ⟨a, ha, -, e1, e2, e3, -⟩ := abs' t
    obtain ⟨-, p1, -, -, p4, p5⟩ := pos a ha
    rw [e1, e2, e3, abs_of_nonneg p1, abs_of_nonneg p4]
    exact p5

/-- Smooth cut-offs which vanish near finitely many points, with energy bounded at every scale. -/
theorem exists_cut_points (E : Finset ℂ) : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ η : ℂ → ℝ,
    ContDiff ℝ ∞ η ∧ (∀ z, η z ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ E, ∀ᶠ z in 𝓝 x, η z = 0) ∧
    (∀ z, (∀ x ∈ E, 2 * δ ≤ ‖z - x‖) → η z = 1) ∧
    Integrable (fun z => ‖fderiv ℝ η z‖ ^ 2) ∧ ∫ z, ‖fderiv ℝ η z‖ ^ 2 ≤ K := by
  obtain ⟨β, hβs, hβc, hβ1, hβ0, hβm⟩ := Holes.exists_cut1
  obtain ⟨C, hC⟩ := (hβs.continuous_deriv (by simp)).bounded_above_of_compact_support hβc.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨(E.card : ℝ) * ∑ _x ∈ E, (4 * C) ^ 2 * (π * 2 ^ 2), fun δ hδ => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ → ℝ, g = fun x z => 1 - β (‖z - x‖ ^ 2 / δ ^ 2) := ⟨_, rfl⟩
  have hn : ∀ x, ContDiff ℝ ∞ fun z : ℂ => ‖z - x‖ ^ 2 / δ ^ 2 := fun x =>
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
  have hgs : ∀ x, ContDiff ℝ ∞ (g x) := fun x => by
    rw [hg]; exact contDiff_const.sub (hβs.comp (hn x))
  have hgm : ∀ x z, g x z ∈ Icc (0:ℝ) 1 := fun x z => by
    have := hβm (‖z - x‖ ^ 2 / δ ^ 2)
    simp only [hg]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hfar : ∀ x z, 2 * δ ≤ ‖z - x‖ → g x z = 1 := fun x z h => by
    have : β (‖z - x‖ ^ 2 / δ ^ 2) = 0 := hβ0 _ (by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) h 2
      nlinarith [sq_nonneg δ])
    simp only [hg, this, sub_zero]
  have hd : ∀ x z, ‖fderiv ℝ (g x) z‖ ≤
      (closedBall x (2 * δ)).indicator (fun _ => 4 * C / δ) z := by
    intro x z
    by_cases hz : z ∈ closedBall x (2 * δ)
    · rw [indicator_of_mem hz]
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : HasFDerivAt (fun z : ℂ => ‖z - x‖ ^ 2 / δ ^ 2)
          ((δ ^ 2)⁻¹ • (2 • (innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ ℂ))) z := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).norm_sq
        simpa [div_eq_inv_mul] using this.const_mul (δ ^ 2)⁻¹
      have h2 := (((hβs.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z h1).const_sub 1
      have e : g x = fun z => 1 - (β ∘ fun z : ℂ => ‖z - x‖ ^ 2 / δ ^ 2) z := by rw [hg]; rfl
      rw [e, h2.fderiv, norm_neg, norm_smul]
      have h3 : ‖(δ ^ 2)⁻¹ • (2 • (innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ ℂ))‖ ≤
          4 / δ := by
        rw [norm_smul, ContinuousLinearMap.comp_id, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (norm_nsmul_le.trans_eq
          (by rw [innerSL_apply_norm])) (by positivity)).trans ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        push_cast
        refine (mul_le_mul_of_nonneg_left hz zero_le_two).trans_eq ?_
        field_simp
        ring
      refine (mul_le_mul (hC _) h3 (norm_nonneg _) hC0).trans_eq (by ring)
    · rw [indicator_of_notMem hz]
      rw [mem_closedBall, dist_eq_norm, not_le] at hz
      have : g x =ᶠ[𝓝 z] fun _ => 1 := by
        have : ∀ᶠ w in 𝓝 z, 2 * δ < ‖w - x‖ :=
          ((continuous_id.sub continuous_const).norm.tendsto z).eventually_const_lt hz
        filter_upwards [this] with w hw using hfar x w hw.le
      rw [this.fderiv_eq]
      simp
  refine ⟨fun z => ∏ x ∈ E, g x z, contDiff_prod fun x _ => hgs x,
    fun z => ⟨Finset.prod_nonneg fun x _ => (hgm x z).1,
      Finset.prod_le_one₀ (fun x _ => (hgm x z).1) fun x _ => (hgm x z).2⟩,
    fun x hx => ?_, fun z hz => Finset.prod_eq_one fun x hx => hfar x z (hz x hx), ?_⟩
  · have : ∀ᶠ z in 𝓝 x, ‖z - x‖ < δ := by
      filter_upwards [ball_mem_nhds x hδ] with z hz
      rwa [mem_ball, dist_eq_norm] at hz
    filter_upwards [this] with z hz
    refine Finset.prod_eq_zero hx ?_
    have : β (‖z - x‖ ^ 2 / δ ^ 2) = 1 := hβ1 _ (by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
    simp only [hg, this, sub_self]
  · have hb : ∀ z, ‖fderiv ℝ (fun z => ∏ x ∈ E, g x z) z‖ ^ 2 ≤
        (E.card : ℝ) * ∑ x ∈ E, (closedBall x (2 * δ)).indicator (fun _ => (4 * C / δ) ^ 2) z := by
      intro z
      have h1 : HasFDerivAt (fun z => ∏ x ∈ E, g x z)
          (∑ x ∈ E, (∏ y ∈ E.erase x, g y z) • fderiv ℝ (g x) z) z :=
        HasFDerivAt.finsetProd fun x _ => ((hgs x).differentiable (by simp) z).hasFDerivAt
      have h2 : ‖fderiv ℝ (fun z => ∏ x ∈ E, g x z) z‖ ≤ ∑ x ∈ E, ‖fderiv ℝ (g x) z‖ := by
        rw [h1.fderiv]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun y _ => (hgm y z).1)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Finset.prod_le_one₀ (fun y _ => (hgm y z).1) fun y _ => (hgm y z).2)
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
        (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) (hd x z) 2).trans_eq ?_
      by_cases hz : z ∈ closedBall x (2 * δ) <;> simp [hz]
    have hi : ∀ x ∈ E, Integrable fun z => (closedBall x (2 * δ)).indicator
        (fun _ => (4 * C / δ) ^ 2) z := fun x _ =>
      (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
        measurableSet_closedBall
    have hi' := (integrable_finsetSum E hi).const_mul (E.card : ℝ)
    have hcont : Continuous fun z => ‖fderiv ℝ (fun z => ∏ x ∈ E, g x z) z‖ ^ 2 :=
      ((contDiff_prod fun x _ => hgs x).continuous_fderiv (by simp)).norm.pow 2
    have hint : Integrable fun z => ‖fderiv ℝ (fun z => ∏ x ∈ E, g x z) z‖ ^ 2 :=
      hi'.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb z)
    refine ⟨hint, (integral_mono hint hi' hb).trans_eq ?_⟩
    rw [integral_const_mul, integral_finsetSum E hi]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def,
      Complex.volume_closedBall, smul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.coe_toReal, NNReal.coe_real_pi]
    field_simp

theorem norm_sq_clm (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective L
  rw [LinearIsometryEquiv.norm_map, Complex.sq_norm, Complex.normSq_apply]
  simp [InnerProductSpace.toDual_apply_apply, Complex.inner, sq]

/-- Gluing with `0` off the open set. -/
theorem glue {A : Set ℂ} (hA : IsOpen A) {F : ℂ → ℝ} {n : ℕ∞} (hF : ∀ z ∈ A, ContDiffAt ℝ n F z)
    (h0 : ∀ z ∉ A, ∀ᶠ w in 𝓝 z, w ∈ A → F w = 0) :
    ContDiff ℝ n (A.indicator F) ∧ tsupport (A.indicator F) ⊆ A := by
  have hz : ∀ z ∉ A, A.indicator F =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [h0 z hz] with w hw
    by_cases h : w ∈ A
    · rw [indicator_of_mem h, hw h]
    · rw [indicator_of_notMem h]
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hzs => ?_⟩
  · by_cases h : z ∈ A
    · refine (hF z h).congr_of_eventuallyEq ?_
      filter_upwards [hA.mem_nhds h] with w hw using indicator_of_mem hw F
    · exact contDiffAt_const.congr_of_eventuallyEq (hz z h)
  · by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.2 (hz z h)) hzs

/-- A harmonic function is weakly harmonic: the gradient pairing with a test function vanishes. -/
theorem harmonic_ibp {A : Set ℂ} (hA : IsOpen A) {u ψ : ℂ → ℝ} (hu : Harmonic A u)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ A) :
    (Integrable fun z => fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I) ∧
    ∫ z, (fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I) = 0 := by
  have hus : ∀ z ∈ A, ContDiffAt ℝ ∞ u z := fun z hz =>
    (HarmonicAt.analyticAt (hu z hz)).contDiffAt
  have key : ∀ v : ℂ, ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ z ∈ A, fderiv ℝ F z v = fderiv ℝ u z v * fderiv ℝ ψ z v +
        ψ z * fderiv ℝ (fderiv ℝ u) z v v) ∧ ∀ z ∉ A, fderiv ℝ F z v = 0 := by
    intro v
    have hd : ∀ z ∈ A, ContDiffAt ℝ ∞ (fun w => fderiv ℝ u w v) z := fun z hz =>
      ((hus z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    obtain ⟨g1, g2⟩ := glue (n := 1) hA (F := fun w => fderiv ℝ u w v * ψ w)
      (fun z hz => ((hd z hz).mul hψ.contDiffAt).of_le (mod_cast le_top)) fun z hz => by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)] with w hw _
        rw [hw, Pi.zero_apply, mul_zero]
    refine ⟨_, g1, HasCompactSupport.intro hc.isCompact fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_⟩
    · exact indicator_apply_eq_zero.2 fun _ => by simp [image_eq_zero_of_notMem_tsupport hz]
    · have e : A.indicator (fun w => fderiv ℝ u w v * ψ w) =ᶠ[𝓝 z]
          fun w => fderiv ℝ u w v * ψ w := by
        filter_upwards [hA.mem_nhds hz] with w hw using indicator_of_mem hw _
      have h2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
        ((hus z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      rw [e.fderiv_eq, fderiv_fun_mul ((hd z hz).differentiableAt (by simp))
        (hψ.differentiable (by simp) z), fderiv_clm_apply h2 (differentiableAt_const v)]
      simp
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hz (g2 h)]
      rfl
  obtain ⟨F, hF, hFc, hFA, hFo⟩ := key 1
  obtain ⟨G, hG, hGc, hGA, hGo⟩ := key Complex.I
  have zero : ∀ (F : ℂ → ℝ) (v : ℂ), ContDiff ℝ 1 F → HasCompactSupport F →
      (Integrable fun z => fderiv ℝ F z v) ∧ ∫ z, fderiv ℝ F z v = 0 := by
    intro F v hF hFc
    have hi : Integrable fun z => fderiv ℝ F z v :=
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hFc.fderiv_apply (𝕜 := ℝ) v)
    refine ⟨hi, ?_⟩
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun _ : ℂ => (1:ℝ)) (g := F) (by simp) (by simpa using hi)
      (by simpa using hF.continuous.integrable_of_hasCompactSupport hFc)
      (fun _ _ => differentiableAt_const _) (fun z _ => hF.differentiable one_ne_zero z)
    simpa using this
  have he : (fun z => fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
      fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I) =
      fun z => fderiv ℝ F z 1 + fderiv ℝ G z Complex.I := by
    funext z
    by_cases hz : z ∈ A
    · have hL : fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I = 0 := by
        have h := (hu z hz).2.self_of_nhds
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h
        simpa [iteratedFDeriv_two_apply] using h
      rw [hFA z hz, hGA z hz]
      linear_combination (-ψ z) * hL
    · rw [hFo z hz, hGo z hz]
      have : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz (hs h)
      simp [this]
  rw [he]
  obtain ⟨i1, z1⟩ := zero F 1 hF hFc
  obtain ⟨i2, z2⟩ := zero G Complex.I hG hGc
  exact ⟨i1.add i2, by rw [integral_add i1 i2, z1, z2, add_zero]⟩

/-- **A bounded harmonic function with zero boundary values, cut off, is in the zero boundary
space.** -/
theorem dirichletMember_trunc {A : Window} (hA : ZBAdmissible A) (hne : (points A).Nonempty)
    {u ζ : ℂ → ℝ} (hu : Harmonic (points A) u) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    {M : ℝ} (hM : ∀ z ∈ points A, z ∈ tsupport ζ → |u z| ≤ M) (E : Finset ℂ)
    (h0 : ∀ x ∈ tsupport ζ, x ∈ closure (points A) → x ∉ points A → x ∉ E →
      Tendsto u (𝓝[points A] x) (𝓝 0)) :
    dirichletMember A (fun z => ζ z * u z) := by
  have hAo : IsOpen (points A) := A.isOpen
  obtain ⟨Kη, hη⟩ := exists_cut_points E
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have he' : Tendsto e atTop (𝓝 0) := by rw [he]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  choose η hηs hηm hηz hη1 hηi hηK using fun n => hη (e n) (he0 n)
  choose h k H hhs hHs hhd hHd hkc htz hh1 hh2 hHk using fun n => exists_trunc (he0 n)
  have hus : ∀ z ∈ points A, ContDiffAt ℝ ∞ u z := fun z hz =>
    (HarmonicAt.analyticAt (hu z hz)).contDiffAt
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℂ → ℝ, θ = fun n z => ζ z * η n z := ⟨_, rfl⟩
  have hθs : ∀ n, ContDiff ℝ ∞ (θ n) := fun n => by rw [hθ]; exact hζ.mul (hηs n)
  have hθc : ∀ n, HasCompactSupport (θ n) := fun n => by rw [hθ]; exact hζc.mul_right
  -- functions vanishing with the truncated values vanish near the boundary
  have near : ∀ n, ∀ x ∉ points A, ∀ᶠ w in 𝓝 x, w ∈ points A → θ n w = 0 ∨ |u w| < e n := by
    intro n x hx
    by_cases h1 : x ∈ tsupport ζ
    swap
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with w hw _
      left; simp only [hθ, hw, Pi.zero_apply, zero_mul]
    by_cases h2 : x ∈ E
    · filter_upwards [hηz n x h2] with w hw _
      left; simp only [hθ, hw, mul_zero]
    by_cases h3 : x ∈ closure (points A)
    swap
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3] with w hw hwA
      exact absurd (subset_closure hwA) hw
    have := (h0 x h1 h3 hx h2).eventually (ball_mem_nhds (0:ℝ) (he0 n))
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with w hw hwA
    right
    have := hw hwA
    rwa [Real.dist_eq, sub_zero] at this
  have glued : ∀ n (F : ℝ → ℝ) (m : ℕ → ℕ) (q : ℂ → ℝ), ContDiff ℝ ∞ F → (∀ t, |t| ≤ e n → F t = 0) →
      ContDiff ℝ ∞ q → (∀ z, θ n z = 0 → q z = 0) →
      ContDiff ℝ ∞ ((points A).indicator fun z => q z * F (u z)) ∧
        tsupport ((points A).indicator fun z => q z * F (u z)) ⊆ points A := by
    intro n F _ q hF hF0 hq hq0
    refine glue hAo (fun z hz => hq.contDiffAt.mul (hF.contDiffAt.comp z (hus z hz))) fun x hx => ?_
    filter_upwards [near n x hx] with w hw hwA
    rcases hw hwA with h | h
    · rw [hq0 w h, zero_mul]
    · rw [hF0 _ h.le, mul_zero]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ → ℝ, g = fun n => (points A).indicator fun z => θ n z * h n (u z) :=
    ⟨_, rfl⟩
  have hgg : ∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ points A := fun n => by
    rw [hg]
    exact glued n (h n) id (θ n) (hhs n) (fun t ht => (htz n t ht).1) (hθs n) fun _ h => h
  have hgc : ∀ n, HasCompactSupport (g n) := fun n => by
    refine HasCompactSupport.intro (hθc n).isCompact fun z hz => ?_
    rw [hg]
    exact indicator_apply_eq_zero.2 fun _ => by simp [image_eq_zero_of_notMem_tsupport hz]
  -- the energy bound
  obtain ⟨Z, hZ⟩ := hζc.exists_bound_of_continuous hζ.continuous
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ, ∫ z, ‖fderiv ℝ ζ z‖ ^ 2 ≤ Z1 := ⟨_, le_rfl⟩
  have hM' : ∀ z ∈ points A, z ∈ tsupport ζ → |u z| ≤ |M| := fun z hz hz' =>
    (hM z hz hz').trans (le_abs_self _)
  have hθE : ∀ n, ∫ z, ‖fderiv ℝ (θ n) z‖ ^ 2 ≤ 2 * Z1 + 2 * Z ^ 2 * Kη := by
    intro n
    have hi1 := Holes.int_sq_fderiv hζ hζc
    have hb : ∀ z, ‖fderiv ℝ (θ n) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ ζ z‖ ^ 2 +
        2 * Z ^ 2 * ‖fderiv ℝ (η n) z‖ ^ 2 := by
      intro z
      have hd : fderiv ℝ (θ n) z = ζ z • fderiv ℝ (η n) z + η n z • fderiv ℝ ζ z := by
        rw [hθ]
        exact fderiv_fun_mul (hζ.differentiable (by simp) z) ((hηs n).differentiable (by simp) z)
      have h1 : ‖fderiv ℝ (θ n) z‖ ≤ Z * ‖fderiv ℝ (η n) z‖ + ‖fderiv ℝ ζ z‖ := by
        rw [hd]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hZ z) (norm_nonneg _)
        · rw [norm_smul, Real.norm_of_nonneg (hηm n z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hηm n z).2
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (Z * ‖fderiv ℝ (η n) z‖ - ‖fderiv ℝ ζ z‖)]
    refine (integral_mono (Holes.int_sq_fderiv (hθs n) (hθc n)) ((hi1.const_mul 2).add
      ((hηi n).const_mul _)) hb).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi1.const_mul 2) ((hηi n).const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hZ1 zero_le_two)
      (mul_le_mul_of_nonneg_left (hηK n) (by positivity))
  have energy : ∀ n, ∫ z, ‖fderiv ℝ (g n) z‖ ^ 2 ≤ 10 * M ^ 2 * (2 * Z1 + 2 * Z ^ 2 * Kη) := by
    intro n
    have hθi := Holes.int_sq_fderiv (hθs n) (hθc n)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℝ, ψ = (points A).indicator fun z => θ n z ^ 2 * H n (u z) :=
      ⟨_, rfl⟩
    have hψg : ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ points A := by
      rw [hψ]
      exact glued n (H n) id _ (hHs n) (fun t ht => (htz n t ht).2.1) ((hθs n).pow 2)
        fun z h => by rw [h]; ring
    have hψc : HasCompactSupport ψ := HasCompactSupport.intro (hθc n).isCompact fun z hz => by
      rw [hψ]
      exact indicator_apply_eq_zero.2 fun _ => by simp [image_eq_zero_of_notMem_tsupport hz]
    have hof : ∀ z ∉ points A, fderiv ℝ (g n) z = 0 ∧ fderiv ℝ ψ z = 0 := fun z hz =>
      ⟨fderiv_of_notMem_tsupport ℝ fun h' => hz ((hgg n).2 h'),
        fderiv_of_notMem_tsupport ℝ fun h' => hz (hψg.2 h')⟩
    have hdg : ∀ z ∈ points A, fderiv ℝ (g n) z =
          h n (u z) • fderiv ℝ (θ n) z + (θ n z * k n (u z)) • fderiv ℝ u z ∧
        fderiv ℝ ψ z = (θ n z ^ 2 * k n (u z) ^ 2) • fderiv ℝ u z +
          (2 * θ n z * H n (u z)) • fderiv ℝ (θ n) z := by
      intro z hz
      have hu' := ((hus z hz).differentiableAt (by simp)).hasFDerivAt
      have hθ' := ((hθs n).differentiable (by simp) z).hasFDerivAt
      have h1 := hθ'.mul ((hhd n (u z)).comp_hasFDerivAt z hu')
      have h2 := (hθ'.pow 2).mul ((hHd n (u z)).comp_hasFDerivAt z hu')
      have e1 : g n =ᶠ[𝓝 z] θ n * (h n ∘ u) := by
        filter_upwards [hAo.mem_nhds hz] with w hw
        rw [hg]; exact indicator_of_mem hw _
      have e2 : ψ =ᶠ[𝓝 z] (fun w => θ n w ^ 2) * (H n ∘ u) := by
        filter_upwards [hAo.mem_nhds hz] with w hw
        rw [hψ]; exact indicator_of_mem hw _
      refine ⟨?_, ?_⟩
      · rw [e1.fderiv_eq, h1.fderiv, smul_smul, add_comm]
        rfl
      · rw [e2.fderiv_eq, h2.fderiv]
        ext w
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Function.comp_apply, Pi.pow_apply,
          smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    -- the weight
    obtain ⟨P, hP⟩ : ∃ P : ℂ → ℝ, P = fun z => ‖fderiv ℝ (g n) z - (points A).indicator
        (fun z => h n (u z) • fderiv ℝ (θ n) z) z‖ ^ 2 := ⟨_, rfl⟩
    have hPv : ∀ z ∈ points A, P z = (θ n z * k n (u z)) ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := fun z hz => by
      simp only [hP]
      rw [indicator_of_mem hz, (hdg z hz).1, add_sub_cancel_left, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    have hP0 : ∀ z ∉ points A, P z = 0 := fun z hz => by
      simp only [hP]
      rw [indicator_of_notMem hz, (hof z hz).1]
      simp
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℝ, Q = fun z => ‖(points A).indicator
        (fun z => h n (u z) • fderiv ℝ (θ n) z) z‖ ^ 2 := ⟨_, rfl⟩
    have hQle : ∀ z, Q z ≤ M ^ 2 * ‖fderiv ℝ (θ n) z‖ ^ 2 := fun z => by
      simp only [hQ]
      by_cases hz : z ∈ points A
      swap
      · rw [indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero]; positivity
      rw [indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs]
      by_cases hz' : z ∈ tsupport ζ
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := pow_le_pow_left₀ (abs_nonneg _) ((hh1 n _).trans (hM' z hz hz')) 2
        rwa [sq_abs M] at this
      · have : fderiv ℝ (θ n) z = 0 := fderiv_of_notMem_tsupport ℝ fun h' => by
          rw [hθ] at h'
          exact hz' (tsupport_mul_subset_left h')
        rw [this, norm_zero]
        simp
    have hdgc : Continuous (fderiv ℝ (g n)) := (hgg n).1.continuous_fderiv (by simp)
    have hdgi := Holes.int_sq_fderiv (hgg n).1 (hgc n)
    have hψi := Holes.int_sq_fderiv hψg.1 hψc
    have hQm : AEStronglyMeasurable ((points A).indicator
        (fun z => h n (u z) • fderiv ℝ (θ n) z)) volume := by
      rw [aestronglyMeasurable_indicator_iff hAo.measurableSet]
      refine ContinuousOn.aestronglyMeasurable (fun z hz => ?_) hAo.measurableSet
      exact ((((hhs n).continuous.continuousAt).comp (hus z hz).continuousAt).smul
        ((hθs n).continuous_fderiv (by simp)).continuousAt).continuousWithinAt
    have hQi : Integrable Q := by
      refine (hθi.const_mul (M ^ 2)).mono' (by rw [hQ]; exact hQm.norm.pow 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (by rw [hQ]; positivity)]
      exact hQle z
    have hPi : Integrable P := by
      refine ((hdgi.const_mul 2).add (hQi.const_mul 2)).mono'
        (by rw [hP]; exact (hdgc.aestronglyMeasurable.sub hQm).norm.pow 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (by rw [hP]; positivity)]
      simp only [hP, hQ, Pi.add_apply]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖fderiv ℝ (g n) z‖ - ‖(points A).indicator
        (fun z => h n (u z) • fderiv ℝ (θ n) z) z‖)]
    -- integration by parts against the harmonic function
    have ibp : ∫ z, (fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
        fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I) = 0 := (harmonic_ibp hAo hu hψg.1 hψc hψg.2).2
    have hpt : ∀ z, P z ≤ 4 * Q z + 2 * (fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
        fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I) := by
      intro z
      by_cases hz : z ∈ points A
      swap
      · have : 0 ≤ Q z := by rw [hQ]; positivity
        rw [hP0 z hz, (hof z hz).2]
        simp only [ContinuousLinearMap.zero_apply, mul_zero, add_zero]
        linarith
      rw [hPv z hz, (hdg z hz).2]
      simp only [hQ, indicator_of_mem hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        add_apply, smul_apply, smul_eq_mul]
      rw [norm_sq_clm (fderiv ℝ u z), norm_sq_clm (fderiv ℝ (θ n) z)]
      set a := fderiv ℝ u z 1
      set b := fderiv ℝ u z Complex.I
      set c := fderiv ℝ (θ n) z 1
      set d := fderiv ℝ (θ n) z Complex.I
      set t := θ n z
      set κ := k n (u z)
      set v := h n (u z)
      set w := H n (u z)
      have hw : w ^ 2 ≤ κ ^ 2 * v ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hHk n (u z)) 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      have key : ∀ p q : ℝ, -(t ^ 2 * κ ^ 2 * p ^ 2 / 2 + 2 * v ^ 2 * q ^ 2) ≤ 2 * t * w * p * q := by
        intro p q
        rcases eq_or_ne κ 0 with hκ | hκ
        · have : w = 0 := by
            have : w ^ 2 ≤ 0 := by simpa [hκ] using hw
            exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
          rw [this, hκ]
          nlinarith [sq_nonneg (v * q)]
        have h1 : 0 ≤ (t * κ ^ 2 * p + 2 * w * q) ^ 2 := sq_nonneg _
        have h2 : w ^ 2 * q ^ 2 ≤ κ ^ 2 * v ^ 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg q)
        have h3 : 0 < κ ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ h3
        nlinarith [h1, h2]
      have k1 := key a c
      have k2 := key b d
      nlinarith [k1, k2]
    have hipi : Integrable fun z => fderiv ℝ u z 1 * fderiv ℝ ψ z 1 +
        fderiv ℝ u z Complex.I * fderiv ℝ ψ z Complex.I :=
      (harmonic_ibp hAo hu hψg.1 hψc hψg.2).1
    have hPQ : ∫ z, P z ≤ 4 * ∫ z, Q z := by
      refine (integral_mono hPi ((hQi.const_mul 4).add (hipi.const_mul 2)) hpt).trans_eq ?_
      rw [integral_add' (hQi.const_mul 4) (hipi.const_mul 2), integral_const_mul,
        integral_const_mul, ibp, mul_zero, add_zero]
    have htot : ∀ z, ‖fderiv ℝ (g n) z‖ ^ 2 ≤ 2 * P z + 2 * Q z := fun z => by
      simp only [hP, hQ]
      set X := fderiv ℝ (g n) z
      set Y := (points A).indicator (fun z => h n (u z) • fderiv ℝ (θ n) z) z
      have h1 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := norm_le_norm_sub_add X Y
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (‖X - Y‖ - ‖Y‖)]
    have hQint : ∫ z, Q z ≤ M ^ 2 * (2 * Z1 + 2 * Z ^ 2 * Kη) := by
      refine (integral_mono hQi (hθi.const_mul (M ^ 2)) hQle).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hθE n) (sq_nonneg M)
    refine (integral_mono hdgi ((hPi.const_mul 2).add (hQi.const_mul 2)) htot).trans ?_
    rw [integral_add' (hPi.const_mul 2) (hQi.const_mul 2), integral_const_mul, integral_const_mul]
    linarith
  -- the pairings
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * π)⁻¹ * (10 * M ^ 2 * (2 * Z1 + 2 * Z ^ 2 * Kη)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (by positivity)
      ((integral_nonneg fun _ => sq_nonneg _).trans (energy 0))
  have hpos : ∃ f ∈ zeroSpace (points A), 0 < dirichletEnergyOn (points A) f :=
    exists_pos_energy_zeroSpace_m7d hAo hne
  refine dirichletMember_of_tendsto (f := g) hC0 (fun n φ => ?_) fun φ => ?_
  · have hmem : g n ∈ zeroSpace (points A) := ⟨(hgg n).1, hgc n, (hgg n).2⟩
    have hV := isDNSpace_zeroSpace (points A)
    have e1 : ∫ z, g n z * φ z = ⟪zbRiesz A φ, gradFeat (points A) (g n)⟫ :=
      (inner_zbRiesz_gradFeat hA hpos φ hmem).symm
    have e2 : ‖gradFeat (points A) (g n)‖ ^ 2 = dirichletEnergyOn (points A) (g n) :=
      norm_gradFeat_sq (hV.smooth _ hmem) (hV.energy _ hmem)
    have e3 : dirichletEnergyOn (points A) (g n) ≤ C := by
      rw [Holes.dirichletEnergyOn_eq (hgg n).2, hC]
      exact mul_le_mul_of_nonneg_left (energy n) (by positivity)
    have e4 : greenCov (points A) φ φ = ‖zbRiesz A φ‖ ^ 2 := by
      show zeroGFFTestCov (A : Set ℂ) φ φ = _
      rw [zeroGFFTestCov_eq_inner hA, real_inner_self_eq_norm_sq]
    rw [e1, e4]
    calc ⟪zbRiesz A φ, gradFeat (points A) (g n)⟫ ^ 2
        ≤ (‖zbRiesz A φ‖ * ‖gradFeat (points A) (g n)‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ ≤ C * ‖zbRiesz A φ‖ ^ 2 := by
          rw [mul_pow, mul_comm, e2]
          exact mul_le_mul_of_nonneg_right e3 (sq_nonneg _)
  · have hφc : Continuous fun z => φ z := φ.contDiff.continuous
    refine tendsto_integral_of_dominated_convergence (fun z => Z * |M| * ‖φ z‖)
      (fun n => ((hgg n).1.continuous.mul hφc).aestronglyMeasurable)
      ((hφc.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm).const_mul _)
      (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
      by_cases hz : z ∈ points A
      swap
      · rw [hg]
        show ‖(points A).indicator _ z‖ ≤ _
        rw [indicator_of_notMem hz, norm_zero]; positivity
      rw [show g n z = θ n z * h n (u z) by rw [hg]; exact indicator_of_mem hz _]
      by_cases hz' : z ∈ tsupport ζ
      swap
      · simp only [hθ, image_eq_zero_of_notMem_tsupport hz', zero_mul, norm_zero]; positivity
      rw [norm_mul]
      refine mul_le_mul ?_ ((hh1 n _).trans (hM' z hz hz')) (norm_nonneg _) hZ0
      simp only [hθ, norm_mul]
      rw [Real.norm_of_nonneg (hηm n z).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hηm n z).2).trans (hZ z)
    · have hE0 : ∀ᵐ z : ℂ ∂volume, z ∉ (E : Set ℂ) :=
        compl_mem_ae_iff.2 (E.finite_toSet.measure_zero volume)
      filter_upwards [hE0] with z hz
      by_cases hzA : z ∈ points A
      swap
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hzA (φ.tsupport_subset h')
        simp only [this, mul_zero]
        exact tendsto_const_nhds
      refine Tendsto.mul_const _ ?_
      have h1 : ∀ᶠ n in atTop, η n z = 1 := by
        have : ∀ᶠ n in atTop, ∀ x ∈ E, 2 * e n ≤ ‖z - x‖ := by
          rw [eventually_all_finset]
          intro x hx
          have hzx : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h' => hz (h' ▸ hx))
          have : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by simpa using he'.const_mul 2
          exact (this.eventually_lt_const hzx).mono fun n hn => hn.le
        filter_upwards [this] with n hn using hη1 n z hn
      have h2 : Tendsto (fun n => h n (u z)) atTop (𝓝 (u z)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hh2 n (u z)) ?_
        simpa using he'.const_mul 2
      refine (h2.const_mul (ζ z)).congr' ?_
      filter_upwards [h1] with n hn
      rw [show g n z = θ n z * h n (u z) by rw [hg]; exact indicator_of_mem hzA _]
      simp only [hθ, hn, mul_one]

end IGBlueprint.PrintedIV.Tail
