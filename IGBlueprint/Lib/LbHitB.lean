import IGBlueprint.Lib.LbHit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # The supermartingale bound for the gap to stay on one side

`martingale_ML`: the stopped exponential observable minus its integrated generator is a
martingale (Leo's `Ito.martingale_itoLocalized`). `measure_stay_le`: Markov's inequality and
`n → ∞` give `P(G, s (X - b₂) < 0 on [0, T]) ≤ A e^{-θ T}`. -/

namespace IGBlueprint.Lib.LbHit

open InteractingSLE IGBlueprint.Lib.LbGen

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

/-- The stopped observable minus its integrated generator. -/
def ML (κ m e x : ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (s b2 n : ℝ) (T : ℝ≥0) (θ lam A : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  lyΦ θ lam s A e (ΛL e x X B G (min t (sigL X B G s b2 n T ω)) ω,
      B (min t (sigL X B G s b2 n T ω)) ω) -
    ∫ u in (0 : ℝ)..(min t (sigL X B G s b2 n T ω) : ℝ≥0),
      Ito.itoGen (lyΦ θ lam s A e) (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω)
        (lamL κ m X G u ω)

namespace LbHyp

variable (h : LbHyp 𝓗 P κ m e x X B G)
include h

theorem intervalIntegrable_lamL (ω : Ω) (T' : ℝ) (hT' : 0 ≤ T') :
    IntervalIntegrable (lamL κ m X G · ω) volume 0 T' := by
  by_cases hω : ω ∈ G
  · simp only [lamL, hω, if_true]
    have i1 : IntervalIntegrable (fun u : ℝ => κ * Real.cot (X u.toNNReal ω / 2) - m)
        volume 0 T' :=
      ((h.intervalIntegrable_cot hω T' hT').const_mul κ).sub intervalIntegrable_const
    have i2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T' := intervalIntegrable_const
    exact ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  · simp only [lamL, hω, if_false]
    exact intervalIntegrable_const

theorem martingale_ML {s b2 n : ℝ} (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0)
    (θ lam A : ℝ) : Martingale (ML κ m e x X B G s b2 n T θ lam A) 𝓗 P := by
  have hσ := h.isStoppingTime_sigL s b2 n T
  have hΛm : ∀ t, Measurable[𝓗 t] (ΛL e x X B G t) := fun t => by
    have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ h.hG
    exact Measurable.ite hGt
      (((h.hXm t).sub (measurable_const.mul (h.hB.2.1 t))).prodMk measurable_const)
      measurable_const
  have hΛc : ∀ ω, Continuous (ΛL e x X B G · ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [ΛL, hω, if_true]
      exact ((h.hXc ω).sub (continuous_const.mul (h.hBc ω))).prodMk NNReal.continuous_coe
    · simp only [ΛL, hω, if_false]
      exact continuous_const
  have hpi := Real.pi_pos
  refine Ito.martingale_itoLocalized (E := ℝ × ℝ) h.hB h.hBc isOpen_univ
    ((contDiff_lyΦ θ lam s A e).contDiffOn) (isCompact_Kc e n T hn T.coe_nonneg)
    (subset_univ _) hσ (Λ := ΛL e x X B G) (lam := lamL κ m X G)
    (Kb := κ * n + (|m| + 1) * T)
    (fun t => ChartIto.measurable_stopped hΛm hΛc hσ t)
    (fun ω => h.intervalIntegrable_lamL ω _ (NNReal.coe_nonneg _)) (fun ω t ht => ?_)
    (fun ω => ?_) (fun ω t ht => ?_)
  · by_cases hω : ω ∈ G
    · exact h.ΛL_eq hω t
    · have ht0 : t = 0 := le_antisymm (ht.trans (h.sigL_zero_of_not hω).le) zero_le
      subst ht0
      simp
  · have hσT := h.sigL_le s b2 n T ω
    have hKb0 : 0 ≤ κ * n + (|m| + 1) * T :=
      add_nonneg (mul_nonneg h.hκ hn) (mul_nonneg (by positivity) T.coe_nonneg)
    by_cases hω : ω ∈ G
    · have hσ0 := (sigL X B G s b2 n T ω).coe_nonneg
      have hc := h.intervalIntegrable_cot hω _ hσ0
      have hb := intervalIntegral.integral_mono_on hσ0
        ((h.intervalIntegrable_lamL ω _ hσ0).norm)
        ((hc.abs.const_mul κ).add intervalIntegrable_const)
        (fun u _ => h.norm_lamL_le (ω := ω) u)
      rw [intervalIntegral.integral_add (hc.abs.const_mul κ) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hb
      have hI := (h.phiL_le hxs hn (T := T) hω le_rfl).2.2
      have hI' : ∫ u in (0 : ℝ)..(sigL X B G s b2 n T ω : ℝ), |Real.cot (X u.toNNReal ω / 2)|
          ≤ n := hI
      have h1 := mul_le_mul_of_nonneg_left hI' h.hκ
      have h2 : ((sigL X B G s b2 n T ω : ℝ≥0) : ℝ) * (|m| + 1) ≤ (|m| + 1) * T := by
        have : ((sigL X B G s b2 n T ω : ℝ≥0) : ℝ) ≤ T := hσT
        nlinarith [abs_nonneg m]
      linarith
    · simp only [lamL, hω, if_false, norm_zero, intervalIntegral.integral_zero]
      exact hKb0
  · by_cases hω : ω ∈ G
    · obtain ⟨-, hBn, -⟩ := h.phiL_le hxs hn hω ht
      have hX := h.hXI ω t
      have htT : (t : ℝ) ≤ T :=
        NNReal.coe_le_coe.2 (ht.trans (h.sigL_le s b2 n T ω))
      simp only [ΛL, hω, if_true]
      refine ⟨?_, ?_, hBn⟩
      · calc |X t ω - e * B t ω| ≤ |X t ω| + |e * B t ω| := abs_sub _ _
          _ ≤ 2 * π + |e| * n := by
            rw [abs_mul, abs_of_nonneg hX.1]
            have := mul_le_mul_of_nonneg_left hBn (abs_nonneg e)
            linarith [hX.2]
      · rw [abs_of_nonneg t.coe_nonneg]; exact htT
    · have ht0 : t = 0 := le_antisymm (ht.trans (h.sigL_zero_of_not hω).le) zero_le
      subst ht0
      simp only [ΛL, hω, if_false, h.hB0, NNReal.coe_zero]
      refine ⟨?_, by simp, by simp [hn]⟩
      show |x| ≤ 2 * π + |e| * n
      rw [abs_of_nonneg h.hx.1]
      have := mul_nonneg (abs_nonneg e) hn
      linarith [h.hx.2]

theorem X_zero {ω : Ω} (hω : ω ∈ G) : X 0 ω = x := by
  have hX0 := h.heq ω hω 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h.hB0, mul_zero] at hX0
  exact hX0

theorem ML_zero (s b2 n : ℝ) (T : ℝ≥0) (θ lam A : ℝ) (ω : Ω) :
    ML κ m e x X B G s b2 n T θ lam A 0 ω = A - Real.exp (lam * s * x) := by
  have hm : min 0 (sigL X B G s b2 n T ω) = 0 := min_eq_left zero_le
  simp only [ML, hm, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  by_cases hω : ω ∈ G
  · simp only [ΛL, hω, if_true, lyΦ, h.X_zero hω, h.hB0, mul_zero, sub_zero, add_zero,
      NNReal.coe_zero, Real.exp_zero, one_mul]
  · simp only [ΛL, hω, if_false, lyΦ, h.hB0, mul_zero, add_zero, Real.exp_zero, one_mul]

/-- **The martingale at `T` dominates `e^{θ σ}`.** -/
theorem exp_le_ML (he : e ≠ 0) {s b2 n : ℝ} (hs : s = 1 ∨ s = -1) (hb2 : b2 ∈ Ioo 0 (2 * π))
    (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (T : ℝ≥0) (ω : Ω) :
    Real.exp (lyθ κ m e s b2 * (sigL X B G s b2 n T ω : ℝ)) ≤
      ML κ m e x X B G s b2 n T (lyθ κ m e s b2) (lyLam κ m e s b2) (lyA κ m e s b2) T ω := by
  set lam := lyLam κ m e s b2 with hlam
  set A := lyA κ m e s b2 with hA
  set θ := lyθ κ m e s b2 with hθ
  set σ := sigL X B G s b2 n T ω with hσdef
  have hlam0 : 0 < lam := lyLam_pos he
  have hθ0 : 0 < θ := lyθ_pos he
  have hA0 : 0 < A := lyA_pos κ m e s b2
  have hθA : θ * A = lam * Real.exp (-(2 * π * lam)) := by
    simp only [hθ, lyθ, ← hlam, ← hA]; field_simp
  have hσT : σ ≤ T := h.sigL_le s b2 n T ω
  have hm : min T σ = σ := min_eq_right hσT
  -- `A - e^{λ s y} ≥ 1` on `[0, 2π]`
  have hAE : ∀ y ∈ Icc (0 : ℝ) (2 * π), 1 ≤ A - Real.exp (lam * s * y) := by
    intro y hy
    have : Real.exp (lam * s * y) ≤ Real.exp (2 * π * lam) := by
      refine Real.exp_le_exp.2 ?_
      rcases hs with rfl | rfl
      · nlinarith [mul_le_mul_of_nonneg_left hy.2 hlam0.le]
      · nlinarith [mul_nonneg hlam0.le hy.1, Real.pi_pos, hlam0]
    simp only [hA, lyA, ← hlam]
    linarith
  by_cases hω : ω ∈ G
  · -- the integrated generator is nonpositive
    have hgen : ∫ u in (0 : ℝ)..(σ : ℝ), Ito.itoGen (lyΦ θ lam s A e)
        (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω) (lamL κ m X G u ω) ≤ 0 := by
      rw [intervalIntegral.integral_of_le σ.coe_nonneg]
      refine integral_nonpos_of_ae ?_
      have hnc := (h.hnc ω hω σ).1
      have hsub : Ioc (0 : ℝ) σ ⊆ Icc 0 σ := Ioc_subset_Icc_self
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub hnc] with u hu hX
      have huσ : u.toNNReal ≤ σ := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hside := (h.phiL_le hxs hn hω huσ).1
      have ea : X u.toNNReal ω - e * B u.toNNReal ω + e * B u.toNNReal ω = X u.toNNReal ω :=
        sub_add_cancel _ _
      show Ito.itoGen (lyΦ θ lam s A e) (ΛL e x X B G u.toNNReal ω, B u.toNNReal ω)
        (lamL κ m X G u ω) ≤ 0
      simp only [ΛL, lamL, hω, if_true]
      refine itoGen_lyΦ_le hs hlam0 (one_le_side he (dS_le h.hκ hs hb2 hX hside)) ?_ hθ0.le
        hθA.le
      rw [ea]
      refine Real.exp_le_exp.2 ?_
      have hXI := h.hXI ω u.toNNReal
      rcases hs with rfl | rfl
      · nlinarith [mul_nonneg hlam0.le hXI.1, Real.pi_pos]
      · nlinarith [mul_nonneg hlam0.le (sub_nonneg.2 hXI.2)]
    simp only [ML, hm, ← hσdef]
    have hΦ : Real.exp (θ * σ) ≤ lyΦ θ lam s A e (ΛL e x X B G σ ω, B σ ω) := by
      simp only [lyΦ, ΛL, hω, if_true, sub_add_cancel]
      have := hAE _ (h.hXI ω σ)
      have he := Real.exp_pos (θ * σ)
      nlinarith
    linarith
  · have hσ0 : σ = 0 := h.sigL_zero_of_not hω
    have hm0 : min T (sigL X B G s b2 n T ω) = 0 := by
      rw [← hσdef, hσ0]; exact min_eq_right zero_le
    rw [hσ0, NNReal.coe_zero, mul_zero, Real.exp_zero]
    simp only [ML, hm0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
    simp only [lyΦ, ΛL, hω, if_false, h.hB0, mul_zero, add_zero, NNReal.coe_zero, Real.exp_zero,
      one_mul]
    exact hAE x h.hx

end LbHyp

end IGBlueprint.Lib.LbHit
