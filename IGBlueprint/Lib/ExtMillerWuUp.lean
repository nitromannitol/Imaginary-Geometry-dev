import IGBlueprint.Lib.ExtMillerWuStop

/-!
# Miller–Wu, interior dimension: the two-point moment estimate
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}

omit mΩ in
theorem rsTest_MX (κ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (t : ℝ≥0) (ω : Ω) :
    rsTest κ r (rsProc κ B z t ω) = MX (rsLam κ r) (gg κ r) (2 * r) (drive κ B ω) z t := by
  rw [MX]; exact rsTest_val κ r _ _

variable {z : ℂ} {D K c Λ δ r ε T₁ Cg : ℝ} {N : ℝ≥0}

/-- The state functions entering the weight at the second stopping time. -/
def wtU (a : ℝ) (p : St) : ℝ := Real.exp (a * p.1.2) * p.1.1.im ^ (-a)

theorem measurable_wt (a : ℝ) : Measurable (wtU a) := by unfold wtU; fun_prop

theorem rsTest_nonneg' {κ r : ℝ} {p : ℂ × ℝ} (hp : 0 ≤ p.1.im) : 0 ≤ rsTest κ r p := by
  obtain ⟨Z, L⟩ := p
  rw [rsTest_val]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hp _))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- The constant of the two-point estimate. -/
def cUp (κ c r Λ δ T₁ Cg T : ℝ) : ℝ := yL Λ δ T₁ T ^ (-(2 * r)) * yU T ^ gg κ r *
  (96 ^ rsLam κ r * cPair c T (rsLam κ r) (gg κ r) (2 * r) Λ δ T₁ Cg +
    (24 * cSep c T) ^ rsLam κ r)

/-- **The two-point moment estimate.** -/
theorem Gb.pair_upper (h : Gb P B) (hκ : 0 ≤ κ) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hK : 0 ≤ K)
    (hx : K * z.im ≤ z.re) (hD : 0 < D) (hD1 : D ≤ 1) (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hy : z.im ≤ c * D) (hT : T₁ < N) (hΛ : 0 < Λ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC1 : 12 * Λ / (1 - δ) ≤ Cg) (hC2 : 32 / gC Λ δ ≤ Cg ^ 2) (hC3 : 2 * yU N ≤ Cg)
    (hr : 0 ≤ r) (hag : gg κ r < rsLam κ r)
    (hε : 16 * c ^ 2 * rsLam κ r + (rsLam κ r + 2 * r - gg κ r) * δ / (1 - δ) ≤ ε)
    {S : Set Ω} (hS : ∀ ω ∈ S, GX K Λ δ T₁ N (drive κ B ω) z ∧
      GX K Λ δ T₁ N (drive κ B ω) (z + D)) :
    ∫⁻ ω, S.indicator (fun ω => ENNReal.ofReal (Real.exp (rsLam κ r * ld (drive κ B ω) z N) *
      Real.exp (rsLam κ r * ld (drive κ B ω) (z + D) N) *
        ddl (drive κ B ω) z (z + D) N ^ (-rsLam κ r))) ω ∂P ≤
      ENNReal.ofReal (cUp κ c r Λ δ T₁ Cg N * (z.im ^ (-gg κ r) *
        D ^ (-(rsLam κ r - gg κ r) - ε)) * (z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r))) := by
  have hz' : 0 < (z + (D : ℂ)).im := by simpa using hz
  have hg := gg_nonneg hκ r
  set a := rsLam κ r with ha
  set g := gg κ r with hgd
  have ha0 : 0 < a := hg.trans_lt hag
  have hq : 0 ≤ 2 * r := by linarith
  have hN : (0 : ℝ) ≤ N := N.coe_nonneg
  have hU := one_le_yU hN
  have hCg : 0 < Cg := by linarith
  have hL := yL_pos hΛ hδ1 hT
  have hcS := cSep_pos (T := (N : ℝ)) hc
  set C₀ := yL Λ δ T₁ N ^ (-(2 * r)) * yU N ^ g with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  set X := z.im ^ (-g) * D ^ (-(a - g) - ε) with hX
  have hX0 : 0 < X := by positivity
  set Cp := cPair c N a g (2 * r) Λ δ T₁ Cg with hCp
  have hCp0 : 0 ≤ Cp := by
    have : 0 < c7 Λ δ T₁ N Cg := lt_min (by positivity) (by positivity)
    rw [hCp]; unfold cPair; positivity
  -- the stopping time
  set σ : Ω → ℝ≥0 := rho2 κ B z D K c δ Cg N with hσd
  have hσ : IsStoppingTime h.fl fun ω => (σ ω : WithTop ℝ≥0) := h.rho2_st hz hδ1 hCg.le
  have hcat := fun ω => h.rho2_catch (κ := κ) (D := D) (K := K) (c := c) (N := N) (Cg := Cg) hz hδ1 ω
  have hfst := fun ω => h.rho1_first (κ := κ) (D := D) (K := K) (c := c) (N := N) hz ω
  have hσN : ∀ ω, σ ω ≤ N := fun ω => by exact_mod_cast (hcat ω).mem.2
  have hNst : IsStoppingTime h.fl fun _ : Ω => ((N : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ _
  have h0st : IsStoppingTime h.fl fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ _
  have dy := h.dyn_two κ hz (w := z + D) (by simp)
  -- the good set at the stopping time
  set G : Set St := {p | wtU a p * rsTest κ r p.2 ≤ Cp * X * rsTest κ r p.1} with hG
  have hGm : MeasurableSet G := measurableSet_le
    ((measurable_wt a).mul ((measurable_rsTest κ r).comp measurable_snd))
    (((measurable_rsTest κ r).comp measurable_fst).const_mul _)
  set ψ : St → ℝ≥0∞ := G.indicator fun p => ENNReal.ofReal (96 ^ a * C₀ * wtU a p) with hψ
  have hψm : Measurable ψ := (((measurable_wt a).const_mul _).ennreal_ofReal).indicator hGm
  have hζ : Measurable[hσ.measurableSpace] fun ω => ψ (twoProc κ B z (z + D) (σ ω) ω) :=
    hψm.comp (dy.stop_meas hσ)
  set R : ℂ → ℝ≥0 → Ω → ℝ≥0∞ := fun w t ω => ENNReal.ofReal (rsTest κ r (rsProc κ B w t ω)) with hR
  have hRm : ∀ w : ℂ, 0 < w.im → ∀ t, Measurable (R w t) := fun w hw t =>
    ((measurable_rsTest κ r).comp (((h.dyn_one κ hw).meas t).mono (h.fl.le t) le_rfl)).ennreal_ofReal
  have hζ' : Measurable fun ω => ψ (twoProc κ B z (z + D) (σ ω) ω) :=
    hζ.mono hσ.measurableSpace_le le_rfl
  -- the pointwise bound
  have hpt : ∀ ω, S.indicator (fun ω => ENNReal.ofReal (Real.exp (a * ld (drive κ B ω) z N) *
      Real.exp (a * ld (drive κ B ω) (z + D) N) * ddl (drive κ B ω) z (z + D) N ^ (-a))) ω ≤
      ψ (twoProc κ B z (z + D) (σ ω) ω) * R (z + D) N ω +
        ENNReal.ofReal ((24 * cSep c N) ^ a * X * C₀) * R z N ω := by
    intro ω
    by_cases hω : ω ∈ S
    swap
    · rw [indicator_of_notMem hω]; exact zero_le
    rw [indicator_of_mem hω]
    obtain ⟨g1, g2⟩ := hS ω hω
    have st : Start K c (drive κ B ω) z D N :=
      ⟨h.dc κ ω, h.d0 κ ω, hz, hz1, hK, hx, hD, hD1, hc, hc4, hN, hy⟩
    have m1 := g1.mass (a := a) hz1 hT hg hq
    have m2 := g2.mass (a := a) (by simpa using hz1) hT hg hq
    rw [← hC₀, ← rsTest_MX] at m1 m2
    have hd0 : 0 ≤ ddl (drive κ B ω) z (z + D) N ^ (-a) := Real.rpow_nonneg (norm_nonneg _) _
    have p1 := rsTest_nonneg' (κ := κ) (r := r) (p := rsProc κ B z N ω)
      (im_pos' (h.dc κ ω) (show z ∈ H from hz) hN).le
    have p2 := rsTest_nonneg' (κ := κ) (r := r) (p := rsProc κ B (z + D) N ω)
      (im_pos' (h.dc κ ω) (show z + (D : ℂ) ∈ H from hz') hN).le
    rcases st.pair (hfst ω) g1 hT hC1 hC2 hC3 (hcat ω) hΛ hδ hδ1 hg hag hq hε with ⟨e1, e2⟩ | e1
    · refine le_add_right ?_
      have hmem : twoProc κ B z (z + D) (σ ω) ω ∈ G := by
        rw [← rsTest_MX, ← rsTest_MX] at e1
        exact e1
      rw [hψ, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by
        have := im_pos' (h.dc κ ω) (show z ∈ H from hz) (σ ω).coe_nonneg
        have : 0 ≤ wtU a (twoProc κ B z (z + D) (σ ω) ω) :=
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg this.le _)
        positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2' : Real.exp (a * ld (drive κ B ω) z N) * ddl (drive κ B ω) z (z + D) N ^ (-a) ≤
        96 ^ a * wtU a (twoProc κ B z (z + D) (σ ω) ω) := e2
      calc _ = (Real.exp (a * ld (drive κ B ω) z N) * ddl (drive κ B ω) z (z + D) N ^ (-a)) *
            Real.exp (a * ld (drive κ B ω) (z + D) N) := by ring
        _ ≤ (96 ^ a * wtU a (twoProc κ B z (z + D) (σ ω) ω)) *
            (C₀ * rsTest κ r (rsProc κ B (z + D) N ω)) :=
          mul_le_mul e2' m2 (Real.exp_pos _).le (le_trans (by positivity) e2')
        _ = _ := by ring
    · refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = (Real.exp (a * ld (drive κ B ω) (z + D) N) * ddl (drive κ B ω) z (z + D) N ^ (-a)) *
            Real.exp (a * ld (drive κ B ω) z N) := by ring
        _ ≤ ((24 * cSep c N) ^ a * X) * (C₀ * rsTest κ r (rsProc κ B z N ω)) :=
          mul_le_mul e1 m1 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have hR0 : ∀ ω, R z 0 ω = ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := fun ω => by
    simp only [hR]
    rw [h.one_zero κ hz, rsTest_val, mul_zero, Real.exp_zero, one_mul]
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  have b1 : ∫⁻ ω, R z N ω ∂P ≤ ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := by
    have := h.sample_one hκ r hz h0st hNst (fun _ => zero_le) (fun _ => le_rfl)
      (ζ := fun _ => 1) measurable_const
    simp only [one_mul] at this
    refine this.trans (le_of_eq ?_)
    have e : ∀ ω, ENNReal.ofReal (rsTest κ r (rsProc κ B z 0 ω)) =
      ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := hR0
    simp only [e, lintegral_const, measure_univ, mul_one]
  have b2 : ∫⁻ ω, R z (σ ω) ω ∂P ≤ ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := by
    have := h.sample_one hκ r hz h0st hσ (fun _ => zero_le) hσN
      (ζ := fun _ => 1) measurable_const
    simp only [one_mul] at this
    refine this.trans (le_of_eq ?_)
    have e : ∀ ω, ENNReal.ofReal (rsTest κ r (rsProc κ B z 0 ω)) =
      ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := hR0
    simp only [e, lintegral_const, measure_univ, mul_one]
  have b3 : ∫⁻ ω, ψ (twoProc κ B z (z + D) (σ ω) ω) * R (z + D) N ω ∂P ≤
      ENNReal.ofReal (96 ^ a * C₀ * (Cp * X)) * ENNReal.ofReal (z.im ^ (-g) * ‖z‖ ^ (2 * r)) := by
    refine (h.sample_one hκ r hz' hσ hNst hσN (fun _ => le_rfl) hζ).trans ?_
    refine (lintegral_mono (g := fun ω => ENNReal.ofReal (96 ^ a * C₀ * (Cp * X)) * R z (σ ω) ω)
      fun ω => ?_).trans ?_
    · by_cases hmem : twoProc κ B z (z + D) (σ ω) ω ∈ G
      · simp only [hψ, indicator_of_mem hmem, hR]
        have h2 : wtU a (twoProc κ B z (z + D) (σ ω) ω) * rsTest κ r (rsProc κ B (z + D) (σ ω) ω) ≤
          Cp * X * rsTest κ r (rsProc κ B z (σ ω) ω) := hmem
        have hc0 : 0 ≤ 96 ^ a * C₀ * (Cp * X) := by positivity
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by
          have := im_pos' (h.dc κ ω) (show z ∈ H from hz) (σ ω).coe_nonneg
          have : 0 ≤ wtU a (twoProc κ B z (z + D) (σ ω) ω) :=
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg this.le _)
          positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = 96 ^ a * C₀ * (wtU a (twoProc κ B z (z + D) (σ ω) ω) *
              rsTest κ r (rsProc κ B (z + D) (σ ω) ω)) := by ring
          _ ≤ 96 ^ a * C₀ * (Cp * X * rsTest κ r (rsProc κ B z (σ ω) ω)) := by gcongr
          _ = _ := by ring
      · simp only [hψ, indicator_of_notMem hmem, zero_mul]; exact zero_le
    · have hm : Measurable fun ω => R z (σ ω) ω := ((measurable_rsTest κ r).comp
        ((h.dyn_one κ hz).stop_meas' hσ)).ennreal_ofReal
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl b2
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ ((hRm z hz N).const_mul _), lintegral_const_mul _ (hRm z hz N)]
  refine (add_le_add b3 (mul_le_mul' le_rfl b1)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [cUp, ← hgd, ← ha, ← hC₀, ← hCp]
  ring

end IGBlueprint.Lib.ExtMillerWu
