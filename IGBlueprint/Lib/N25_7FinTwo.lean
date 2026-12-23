import IGBlueprint.Lib.N25_2Two

/-!
# Node 25.7: variation convergence on a fixed ball with locally bounded means

The second clause of node 25.2 asks for means which are bounded on the whole windows. Here the
bound is needed on the growing balls only (`clause_two_local`). The proof is the one of
`N25_2.clause_two`; the bound is used only for the increments of the bumps, which live on the balls
(`proper_var_local`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Real Topology

namespace IGBlueprint.Lib.N25_7Fin

open IGBlueprint LQGMetric LQGMetric.GM InteractingSLE.GFF QuantumZipper QuantumZipper.K3 N25_2

variable {W : Window} {z : ℂ} {r δ : ℝ}
variable (hδ : 0 < δ) (hK : ((famK z (3 * r) δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ))

/-- Proper side increments, with a bound of the mean on the inner window only. -/
theorem proper_var_local {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {C : ℝ} (hC : ∀ w ∈ points W, |m w| ≤ C) (hWU : W ≤ U)
    {L : ℝ} (hL : ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖) (hL0 : 0 ≤ L)
    (hr : 0 ≤ r) {Z K : Fld U → Fld W} (hZ : IsZeroBoundaryGFF W Z (gffLaw U m))
    (hind : IndepFun Z K (gffLaw U m)) (hdec : ∀ T, restrictField W T = Z T + K T)
    {y : ℂ} (hy : y ∈ closedBall z (3 * r)) :
    MemLp (fun T => K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z)) 2
        (gffLaw U m) ∧
      ∫ T, (K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z)) ^ 2 ∂(gffLaw U m) ≤
        propV r δ L C (∫ x, prof 1 x ^ 2) := by
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have := isProbabilityMeasure_gffLaw hU hml
  set φ : Test W := famT z (3 * r) hδ hK y - famT z (3 * r) hδ hK z
  set ψ : Test U := InteractingSLE.GFF.testIncl W U φ
  have hψ : ∀ x, ψ x = prof δ (x - y) - prof δ (x - z) := fun x => by
    show ((InteractingSLE.GFF.testIncl W U φ : Test U) : ℂ → ℝ) x = _
    rw [InteractingSLE.GFF.coe_testIncl hWU]
    exact famT_sub_apply hδ hK hy hr x
  have e : ∀ T, K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z) = K T φ :=
    fun T => (map_sub (K T) _ _).symm
  simp_rw [e]
  obtain ⟨hXL, hXsq⟩ := proper_sq hU hml ψ
  have hZL : MemLp (fun T => Z T φ) 2 (gffLaw U m) :=
    (hZ.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hdec' : ∀ᵐ T ∂(gffLaw U m), T ψ = K T φ + Z T φ := Eventually.of_forall fun T => by
    have := congrArg (fun S : Fld W => S φ) (hdec T)
    rw [restrictField_eq hWU, restrictDist_apply] at this
    rw [this, add_apply, add_comm]
  have hiKZ : IndepFun (fun T => K T φ) (fun T => Z T φ) (gffLaw U m) :=
    (hind.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)).symm
  obtain ⟨hYL, hY⟩ := integral_sq_le_of_indep hXL hZL (hZ.process.centered φ) hiKZ hdec'
  refine ⟨hYL, hY.trans ?_⟩
  rw [hXsq]
  -- the Dirichlet term
  have h1 : zeroGFFTestCov U ψ ψ ≤ 2 * π * (3 * r) ^ 2 * (δ ^ 2 * ∫ x, prof 1 x ^ 2) := by
    refine (zeroGFFTestCov_translate_le hU (continuous_prof δ) (hasCompactSupport_prof hδ)
      y z ψ hψ).trans ?_
    rw [integral_prof_sq hδ.le]
    have hyz : ‖y - z‖ ≤ 3 * r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    have hJ : 0 ≤ ∫ x, prof 1 x ^ 2 := integral_nonneg fun x => sq_nonneg _
    gcongr
  -- the mean term
  have hρ : 0 ≤ 3 * r + 1 + δ := by linarith
  have h2 : |∫ x, m x * ψ x| ≤ C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π) := by
    have hbound : ∀ x, ‖m x * ψ x‖ ≤
        (closedBall z (3 * r + 1 + δ)).indicator (fun _ => C * (L / δ * (3 * r))) x := by
      intro x
      by_cases hx : x ∈ closedBall z (3 * r + 1 + δ)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, hψ]
        have hxW : x ∈ points W := hK hx
        exact mul_le_mul (hC x hxW) (prof_diff_le hδ hL hL0 hy x) (abs_nonneg _)
          ((abs_nonneg _).trans (hC x hxW))
      · rw [indicator_of_notMem hx, hψ, prof_diff_zero hδ hy, mul_zero, norm_zero]
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        linarith
    have := norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne))
      (Eventually.of_forall hbound)
    rw [integral_indicator_const _ measurableSet_closedBall, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [smul_eq_mul, measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ]
    simp [mul_comm]
  have h3 : (∫ x, m x * ψ x) ^ 2 ≤ (C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold propV
  linarith

/-- **Clause two of node 25.2 with the means bounded on the growing balls only.** -/
theorem clause_two_local {g : Gauge} (hg : g.plane) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧ ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop) (hC : ∃ C, ∀ n, ∀ w ∈ ball z (R n), |m n w| ≤ C) :
    Tendsto (fun n => tv (g.properLaw (U n) (m n) (win (ball z r)))
      (g.planeLaw (win (ball z r)))) atTop (𝓝 0) := by
  obtain ⟨C0, hC0⟩ := hC
  set C := max C0 0
  have hCn : 0 ≤ C := le_max_right _ _
  have hCb : ∀ n, ∀ w ∈ ball z (R n), |m n w| ≤ C := fun n w hw =>
    (hC0 n w hw).trans (le_max_left _ _)
  obtain ⟨L, hL0, hL⟩ := exists_lip
  obtain ⟨c₁, hc₁, hside⟩ := side_bound hr z
  obtain ⟨Kd, hKd0, hdy⟩ := exists_dyadic
  have := isProb_unif
  set B := win (ball z r)
  set p := N25_2.period g
  set J₁ := ∫ x, prof 1 x ^ 2
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun x => sq_nonneg _
  have hBne : (points B).Nonempty := ⟨z, by rw [points_ballWin]; exact mem_ball_self hr⟩
  have hpin := N25_2Pin.measurable_pin hBne hg
  -- the bound at a fixed depth `N` and a large `n`
  have hbound : ∀ N : ℕ, 0 < N → ∀ n, max (6 * r + 2) (4 ^ N * r) < R n →
      tv (g.properLaw (U n) (m n) B) (g.planeLaw B) ≤
        Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) +
        c₁ * Real.sqrt (propV r (R n / 2) L C J₁) / (∫ x, prof (R n / 2) x) +
        c₁ * Real.sqrt (planeV z r (R n / 2) L) / (∫ x, prof (R n / 2) x) := by
    intro N hN n hn
    have hn1 : 6 * r + 2 < R n := (le_max_left _ _).trans_lt hn
    have hn2 : 4 ^ N * r < R n := (le_max_right _ _).trans_lt hn
    obtain ⟨hGn, hmn, hballn⟩ := hU n
    set Rn := R n
    set δ := Rn / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    set W : Window := win (ball z Rn)
    have hWpts : points W = ball z Rn := points_ballWin z Rn
    have hWb : Bornology.IsBounded (points W) := by rw [hWpts]; exact isBounded_ball
    have hadm : ZBAdmissible W := zbAdmissible_of_isBounded hWb
    have hWU : W ≤ U n := fun x hx => hballn (by rw [← hWpts]; exact hx)
    have hBW : B ≤ W := fun x hx => by
      show x ∈ points W
      rw [hWpts]
      have : x ∈ points B := hx
      rw [points_ballWin] at this
      exact ball_subset_ball (by linarith) this
    have hK : ((famK z (3 * r) δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ) := fun x hx => by
      show x ∈ points W
      rw [hWpts]
      have : x ∈ closedBall z (3 * r + 1 + δ) := hx
      exact closedBall_subset_ball (by simp only [δ]; linarith) this
    have hball : ball z (4 * r) ⊆ points W := by
      rw [hWpts]; exact ball_subset_ball (by linarith)
    have hWne : (points W).Nonempty := ⟨z, hball (mem_ball_self (by positivity))⟩
    have : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
      isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
    have hR : Measurable (restrictDist (D := W) B) := measurable_restrictDist B
    -- the dyadic cut-off
    obtain ⟨F, hF, hF1, hFE⟩ := hdy z r hr N hN
    have hFW : F ∈ zeroSpace (W : Set ℂ) := ⟨hF.1, hF.2.1, hF.2.2.trans (by
      show ball z (4 ^ N * r) ⊆ points W
      rw [hWpts]; exact ball_subset_ball hn2.le)⟩
    have hFE' : dirichletEnergyOn (W : Set ℂ) F ≤ Kd / N := by
      rw [energy_eq_of_tsupport_subset hFW.2.2, ← energy_eq_of_tsupport_subset hF.2.2]
      exact hFE
    have hF1' : ∀ w ∈ points B, F w = 1 := fun w hw => hF1 w (by rwa [points_ballWin] at hw)
    -- the middle law
    set M := ((gffLaw W fun _ => 0).prod unif).map fun q => phased g (restrictDist B q.1) q.2
    -- the proper side
    have hml : LocallyIntegrableOn (m n) (points (U n)) :=
      (continuousOn_of_harmonic hmn).locallyIntegrableOn (U n).isOpen.measurableSet
    have := isProbabilityMeasure_gffLaw hGn.2 hml
    obtain ⟨Z, K, hZm, hKm, hZ, hind, hharm, hdec⟩ := proper_markov hGn.2 hmn hWU
    have hpropEq : g.properLaw (U n) (m n) B =
        (gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T)) := by
      unfold Gauge.properLaw
      congr 1
      funext T
      unfold Gauge.localize
      rw [restrictField_eq (hBW.trans hWU), ← InteractingSLE.GFF.restrictDist_restrictDist hBW hWU,
        ← restrictField_eq hWU, hdec]
    have h1 := tv_phase_mix hBne hadm hWne hg hFW hF1' hBW hZm hKm hZ hind
    have h1' : Real.sqrt (Real.exp (p ^ 2 * dirichletEnergyOn (W : Set ℂ) F) - 1) ≤
        Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) := by
      refine Real.sqrt_le_sqrt ?_
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hFE' (sq_nonneg p))
      linarith
    have h2 := hside W δ hδ hK hball hadm hg hZm hKm hZ hind hharm (propV r δ L C J₁)
      (fun y hy => proper_var_local hδ hK hGn.2 hmn (fun w hw => hCb n w (by rwa [hWpts] at hw)) hWU hL hL0 hr.le hZ hind hdec hy)
    -- the plane side
    obtain ⟨Ω, _, P, _, h, Z', K', hh, hZ'm, hK'm, hZ', hind', hharm', hsplit⟩ :=
      exists_plane_split hWb
    have hplaneEq : g.planeLaw B =
        (P.prod unif).map fun q => phased g (restrictDist B (Z' q.1 + K' q.1)) q.2 := by
      rw [planeLaw_eq hBne hg hh]
      have e1 : (P.map fun ω => restrictDist B (h ω)) =
          P.map fun ω => restrictDist B (Z' ω + K' ω) := by
        congr 1
        funext ω
        rw [← hsplit ω, InteractingSLE.GFF.restrictDist_restrictDist hBW le_top]
      rw [e1]
      have hm1 : Measurable fun ω => restrictDist B (Z' ω + K' ω) := by
        have := measurableAdd₂_fld (U := W)
        exact hR.comp (hZ'm.add hK'm)
      have := Measure.map_prod_map P unif hm1 measurable_id
      rw [Measure.map_id] at this
      rw [this, Measure.map_map (g := fun p : Fld B × ℝ => g.pin (shift p.1 (N25_2.period g * p.2)))
        (measurable_phased hBne hg) (hm1.prodMap measurable_id)]
      rfl
    have h3 := hside W δ hδ hK hball hadm hg hZ'm hK'm hZ' hind' hharm' (planeV z r δ L)
      (fun y hy => plane_var hδ hK hh hZ' hind' hsplit hL hL0 hr.le hy)
    -- assembling
    rw [hpropEq, hplaneEq]
    set A := (gffLaw (U n) (m n) |>.prod unif).map fun q =>
      phased g (restrictDist B (Z q.1 + K q.1)) q.2
    calc _ ≤ tv ((gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T))) A +
          tv A ((P.prod unif).map fun q => phased g (restrictDist B (Z' q.1 + K' q.1)) q.2) :=
          tv_triangle
      _ ≤ tv ((gffLaw (U n) (m n)).map fun T => g.pin (restrictDist B (Z T + K T))) A +
          (tv A M + tv M ((P.prod unif).map fun q =>
            phased g (restrictDist B (Z' q.1 + K' q.1)) q.2)) := by
          gcongr; exact tv_triangle
      _ ≤ _ := by
          rw [tv_comm M]
          have := h1.trans h1'
          have h2' : tv A M ≤ c₁ * Real.sqrt (propV r δ L C J₁) / (∫ x, prof δ x) := h2
          have h3' : tv ((P.prod unif).map fun q =>
              phased g (restrictDist B (Z' q.1 + K' q.1)) q.2) M ≤
              c₁ * Real.sqrt (planeV z r δ L) / (∫ x, prof δ x) := h3
          calc _ ≤ Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1) +
                (c₁ * Real.sqrt (propV r δ L C J₁) / (∫ x, prof δ x) +
                  c₁ * Real.sqrt (planeV z r δ L) / (∫ x, prof δ x)) :=
                add_le_add this (add_le_add h2' h3')
            _ = _ := by ring
  -- the limit
  have hR2 : Tendsto (fun n => R n / 2) atTop atTop := hR.atTop_div_const two_pos
  have hT1 := (tendsto_side hc₁ (by positivity : (0 : ℝ) ≤ 18 * π * r ^ 2 * J₁ +
      (12 * C * L * r * π) ^ 2) (fun δ => propV r δ L C J₁) (le_max_left 1 (3 * r + 1))
      fun δ hδ => propV_le hr hL0 hCn hJ₁ hδ).comp hR2
  have hT2 := (tendsto_side hc₁ (by
      have := N25_2.logBallConst_nonneg
      positivity : (0 : ℝ) ≤ (3 * r * L) ^ 2 * (4 * π) * (16 * π + logBallConst))
      (fun δ => planeV z r δ L) (le_max_left 1 (‖z‖ + 3 * r + 1))
      fun δ hδ => planeV_le hr hL0 hδ).comp hR2
  have hT0 : Tendsto (fun N : ℕ => Real.sqrt (Real.exp (p ^ 2 * (Kd / N)) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Kd / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat Kd
    have h1' : Tendsto (fun N : ℕ => p ^ 2 * (Kd / (N : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul (p ^ 2)
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1').sub_const 1
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at h3
    exact h3
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le tv_nonneg,
    fun a ha => ?_⟩
  obtain ⟨N₀, hN₀⟩ := (tendsto_order.1 hT0).2 (a / 3) (by positivity) |>.exists_forall_of_atTop
  set N := max N₀ 1
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNb := hN₀ N (le_max_left _ _)
  filter_upwards [(tendsto_order.1 hT1).2 (a / 3) (by positivity),
    (tendsto_order.1 hT2).2 (a / 3) (by positivity),
    hR.eventually_gt_atTop (max (6 * r + 2) (4 ^ N * r))] with n hn1 hn2 hn3
  have := hbound N hN n hn3
  simp only [Function.comp_apply] at hn1 hn2
  have hs := add_lt_add (add_lt_add hNb hn1) hn2
  calc _ ≤ _ := this
    _ < a / 3 + a / 3 + a / 3 := hs
    _ = a := by ring

end IGBlueprint.Lib.N25_7Fin
