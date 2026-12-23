import IGBlueprint.Lib.N39_3FinCut
import IGBlueprint.Lib.N39_3FinAvg
import LQGMetric.Papers.DFGPS.ZBBridge

/-!
# Node 39.3: vectors orthogonal to the tests of a smaller window

`lim_rep`: a vector of the energy space which is orthogonal to the tests of `U` is a square integrable function, harmonic in `U`; its
values are the limits of the averages of the approximating tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N25_2 (prof continuous_prof prof_eq_zero prof_nonneg hasCompactSupport_prof prof_rot integral_prof)

variable {D U : Window}

theorem zs_memLp {u : ℂ → ℝ} (hu : u ∈ zeroSpace (D : Set ℂ)) : MemLp u 2 :=
  hu.1.continuous.memLp_of_hasCompactSupport hu.2.1

theorem int_sq_eq {f : ℂ → ℝ} (hf : MemLp f 2) : ∫ z, f z ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Pairings converge under convergence in the square mean. -/
theorem pair_lim {u : ℕ → ℂ → ℝ} {w q : ℂ → ℝ} (hu : ∀ n, MemLp (u n) 2) (hw : MemLp w 2) (hq : MemLp q 2)
    (h : Tendsto (fun n => ∫ z, (u n z - w z) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u n z * q z) atTop (𝓝 (∫ z, w z * q z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun n => √(∫ z, (u n z - w z) ^ 2) * ‖hq.toLp q‖) atTop (𝓝 0) := by
    simpa using h.sqrt.mul_const ‖hq.toLp q‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
  have hd : MemLp (fun z => u n z - w z) 2 := (hu n).sub hw
  have e : (∫ z, u n z * q z) - ∫ z, w z * q z = ⟪hq.toLp q, hd.toLp _⟫ := by
    rw [L2.inner_def]
    refine (integral_sub ((hu n).integrable_mul hq) (hw.integrable_mul hq)).symm.trans (integral_congr_ae ?_)
    filter_upwards [hd.coeFn_toLp, hq.coeFn_toLp] with z h3 h4
    rw [h3, h4, RCLike.inner_apply, conj_trivial]
    change u n z * q z - w z * q z = _
    ring
  rw [e, int_sq_eq hd, Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact norm_inner_le_norm _ _

/-- Weighted squares under convergence in the square mean. -/
theorem sq_le_lim {u w q : ℂ → ℝ} (hu : MemLp u 2) (hw : MemLp w 2) {Q : ℝ} (hq0 : ∀ z, 0 ≤ q z) (hqQ : ∀ z, q z ≤ Q)
    (hqm : Continuous q) : ∫ z, u z ^ 2 * q z ≤ 2 * (∫ z, w z ^ 2 * q z) + 2 * Q * ∫ z, (u z - w z) ^ 2 := by
  have hd : Integrable fun z => (u z - w z) ^ 2 := (hu.sub hw).integrable_sq
  have hwq : Integrable fun z => w z ^ 2 * q z := by
    refine (hw.integrable_sq.mul_const Q).mono' (hw.1.pow 2 |>.mul hqm.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq0 z))]
    exact mul_le_mul_of_nonneg_left (hqQ z) (sq_nonneg _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hwq.const_mul 2) (hd.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (sq_nonneg _) (hq0 z)) ((hwq.const_mul 2).add (hd.const_mul _))
    (.of_forall fun z => ?_)
  change u z ^ 2 * q z ≤ 2 * (w z ^ 2 * q z) + 2 * Q * (u z - w z) ^ 2
  have h1 : u z ^ 2 ≤ 2 * w z ^ 2 + 2 * (u z - w z) ^ 2 := by nlinarith [sq_nonneg (u z - 2 * w z)]
  have h2 := mul_le_mul_of_nonneg_right h1 (hq0 z)
  have h3 := mul_le_mul_of_nonneg_left (hqQ z) (show 0 ≤ 2 * (u z - w z) ^ 2 by positivity)
  nlinarith

/-- **The representation.** -/
theorem lim_rep (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) (hU : U ≤ D) {e : EH D} (he : e ∈ (sub hU)ᗮ)
    {u : ℕ → zsSub (D : Set ℂ)} (hu : Tendsto (fun n => gradLin D (u n)) atTop (𝓝 e)) :
    ∃ w gh : ℂ → ℝ, MemLp w 2 ∧ Tendsto (fun n => ∫ z, ((u n).1 z - w z) ^ 2) atTop (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd gh (points U) ∧ (∀ᵐ y, y ∈ points U → w y = gh y) ∧ (∀ᵐ y, y ∉ points D → w y = 0) ∧
      ∀ (y : ℂ) (δ : ℝ), 0 < δ → closedBall y δ ⊆ points U → Tendsto (fun n => avg (u n).1 y δ) atTop (𝓝 (gh y * ∫ z, prof 1 z)) := by
  have hA := adm_bdd hD
  obtain ⟨P, hP, hPu⟩ := poinc hD
  let T : ℕ → Lp ℝ 2 (volume : Measure ℂ) := fun n => (zs_memLp (u n).2).toLp _
  have hTd : ∀ n k, ‖T n - T k‖ ^ 2 ≤ P * (2 * π) * ‖gradLin D (u n) - gradLin D (u k)‖ ^ 2 := by
    intro n k
    have h1 := hPu (u n - u k).1 (u n - u k).2
    have h2 := lin_norm (u n - u k)
    rw [map_sub] at h2
    have h3 : T n - T k = (zs_memLp (u n - u k).2).toLp _ := (MemLp.toLp_sub _ _).symm
    rw [h3, ← int_sq_eq, h2]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hC : CauchySeq T := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := cauchySeq_iff_tendsto_dist_atTop_0.1 hu.cauchySeq
    have h2 : Tendsto (fun p : ℕ × ℕ => √(P * (2 * π)) * dist (gradLin D (u p.1)) (gradLin D (u p.2))) atTop (𝓝 0) := by
      simpa using h1.const_mul (√(P * (2 * π)))
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h2
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hTd p.1 p.2
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hC
  let w : ℂ → ℝ := W
  have hw : MemLp w 2 := Lp.memLp W
  have hlim : Tendsto (fun n => ∫ z, ((u n).1 z - w z) ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ z, ((u n).1 z - w z) ^ 2 = ‖T n - W‖ ^ 2 := by
      intro n
      have h2 : MemLp (fun z => (u n).1 z - w z) 2 := (zs_memLp (u n).2).sub hw
      rw [int_sq_eq h2]
      congr 2
      have h3 : h2.toLp _ = (zs_memLp (u n).2).toLp _ - hw.toLp w := MemLp.toLp_sub _ _
      rw [h3, Lp.toLp_coeFn]
    simp only [h1]
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hW).pow 2
    simpa using this
  have hloc : LocallyIntegrableOn w (points U) := (hw.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  -- harmonicity
  have hharm : ∀ f : zsSub (U : Set ℂ), regular U w (cmTestOn f) = 0 := by
    intro f
    rw [N25_2.regular_apply hloc]
    have h1 := pair_lim (fun n => zs_memLp (u n).2) hw ((cmTestOn (inc hU f)).continuous.memLp_of_hasCompactSupport
      (cmTestOn (inc hU f)).hasCompactSupport (p := 2)) hlim
    have h2 : ∀ n, ∫ z, (u n).1 z * cmTestOn (inc hU f) z = ⟪gradLin D (inc hU f), gradLin D (u n)⟫ := by
      intro n
      rw [← rz_inner hA hne]
      congr 1
      exact Subtype.ext (DFGPS.zbRiesz_cmTestOn' hA (inc hU f))
    simp only [h2] at h1
    have h3 : Tendsto (fun n => ⟪gradLin D (inc hU f), gradLin D (u n)⟫) atTop (𝓝 ⟪gradLin D (inc hU f), e⟫) :=
      tendsto_const_nhds.inner hu
    have h4 : ⟪gradLin D (inc hU f), e⟫ = 0 := (Submodule.mem_orthogonal _ _).1 he _ (inc_mem hU f)
    rw [h4] at h3
    exact tendsto_nhds_unique h1 h3
  obtain ⟨gh, hgh, hghT⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (regular U w) hharm
  have hghc : ContinuousOn gh (points U) := N25_2.continuousOn_of_harmonic hgh
  have hae : ∀ᵐ y, y ∈ points U → w y = gh y := by
    have h1 : LocallyIntegrableOn (fun y => w y - gh y) (points U) :=
      hloc.sub (hghc.locallyIntegrableOn U.isOpen.measurableSet)
    have h2 := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g hg hgc hgU => by
      let φ : Test U := ⟨g, hg, hgc, hgU⟩
      have h3 := hghT φ
      rw [N25_2.regular_apply hloc] at h3
      have h4 : Integrable fun z => w z * φ z :=
        hw.integrable_mul (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (p := 2))
      have h5 : ∫ z, (w z * φ z - gh z * φ z) = 0 := by
        rw [integral_sub h4 (N25_2.integrable_mul_test hghc φ), h3, sub_self]
      have h6 : (∫ x, g x • (w x - gh x)) = ∫ z, (w z * φ z - gh z * φ z) := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        change g z * (w z - gh z) = w z * g z - gh z * g z
        ring
      exact h6.trans h5
    filter_upwards [h2] with y hy hyU
    exact sub_eq_zero.1 (hy hyU)
  refine ⟨w, gh, hw, hlim, hgh, hae, ?_, ?_⟩
  · have h1 : ∫ z in (points D)ᶜ, w z ^ 2 = 0 := by
      refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (integral_nonneg fun _ => sq_nonneg _)
      have hi : Integrable fun z => ((u n).1 z - w z) ^ 2 := ((zs_memLp (u n).2).sub hw).integrable_sq
      refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := (points D)ᶜ) hi (.of_forall fun _ => sq_nonneg _))
      refine setIntegral_congr_fun D.isOpen.measurableSet.compl fun z hz => ?_
      have : (u n).1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ((u n).2.2.2 h)
      change w z ^ 2 = ((u n).1 z - w z) ^ 2
      rw [this]; ring
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hw.integrable_sq.integrableOn] at h1
    filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet.compl).1 h1] with y hy hyD
    have := hy hyD
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · intro y δ hδ hB
    have hb : Continuous fun x : ℂ => prof δ (x - y) := (continuous_prof δ).comp (by fun_prop)
    have hbc : HasCompactSupport fun x : ℂ => prof δ (x - y) :=
      HasCompactSupport.intro (isCompact_closedBall y δ) fun x hx => prof_eq_zero hδ (by
        rw [mem_closedBall, not_le, dist_eq_norm] at hx; exact hx.le)
    have h1 := pair_lim (fun n => zs_memLp (u n).2) hw (hb.memLp_of_hasCompactSupport hbc (p := 2)) hlim
    simp only [avg_prof _ y hδ] at h1
    have h2 : ∫ z, w z * prof δ (z - y) = δ ^ 2 * (gh y * ∫ z, prof 1 z) := by
      have h3 : ∫ z, w z * prof δ (z - y) = ∫ z, gh z * prof δ (z - y) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with z hz
        by_cases hzB : z ∈ closedBall y δ
        · rw [hz (hB hzB)]
        · rw [prof_eq_zero hδ (by rw [mem_closedBall, not_le, dist_eq_norm] at hzB; exact hzB.le), mul_zero, mul_zero]
      rw [h3, ← integral_add_left_eq_self (fun z => gh z * prof δ (z - y)) y]
      simp only [add_sub_cancel_left]
      rw [GM.integral_mul_radial_of_harmonic U.isOpen hgh hB (continuous_prof δ) (fun x hx => prof_eq_zero hδ hx.le) (prof_rot δ),
        integral_prof hδ.le]
      ring
    rw [(avg_prof w y hδ).symm.trans h2] at h1
    have h4 := h1.const_mul (δ ^ 2)⁻¹
    simpa only [inv_mul_cancel_left₀ (show δ ^ 2 ≠ 0 by positivity)] using h4

end IGBlueprint.Lib.N39_3Fin
