import MoT.S04B1G

/-!
# B1, part H: (a), (b), and (a) for `d ≥ 0` without additional randomness
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {γ v d x₀ : ℝ}

/-- The motion, zero at time zero without exception. -/
theorem exists_zeroed (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t)) :
    ∃ B' : ℝ≥0 → Ω → ℝ, IsPreBrownianReal B' P ∧ (∀ ω, Continuous (B' · ω)) ∧ (∀ t, Measurable (B' t)) ∧ (∀ ω, B' 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  have h0 := hB.eval_zero_ae_eq_zero
  refine ⟨fun t ω => B t ω - B 0 ω, hB.congr fun t => ?_, fun ω => (hBc ω).sub continuous_const, fun t => (hBm t).sub (hBm 0),
    fun ω => sub_self _, ?_⟩
  · filter_upwards [h0] with ω h; simp [h]
  · filter_upwards [h0] with ω h t; simp [h]

theorem clk_congr {X Y : ℝ → ℝ} {y : ℝ≥0} (h : ∀ r : ℝ, 0 ≤ r → r ≤ y → X r = Y r) : clk γ v X y = clk γ v Y y := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le y.coe_nonneg] at hr
  simp only [speed, h r hr.1 hr.2]

theorem mgf_congr {X Y : ℝ → ℝ} {y : ℝ≥0} (h : ∀ r : ℝ, 0 ≤ r → r ≤ y → X r = Y r) : mgf γ v d X y = mgf γ v d Y y := by
  have h1 : ∀ r : ℝ, 0 ≤ r → r ≤ y → uu γ X r = uu γ Y r := fun r h0 h1 => by simp only [uu, h r h0 h1]
  rw [mgf, mgf, h1 y y.coe_nonneg le_rfl, h1 0 le_rfl y.coe_nonneg]
  congr 2
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le y.coe_nonneg] at hr
  simp only [h1 r hr.1 hr.2]

theorem ae_good_of (hγ : 0 < γ) (hv : 0 < v) (d x₀ : ℝ) (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, (0 ≤ d → Tendsto (clk γ v (driftPath v d x₀ (B · ω))) atTop atTop) ∧
      (d < 0 → Tendsto (uu γ (driftPath v d x₀ (B · ω))) atTop (𝓝 0) ∧ IntegrableOn (uu γ (driftPath v d x₀ (B · ω))) (Ici 0) ∧
        IntegrableOn (speed γ v (driftPath v d x₀ (B · ω))) (Ici 0)) :=
  ae_of_ae_wiener hB hBc hBm (ae_good hγ hv d x₀)

theorem bessel_clock_aux (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hγ : 0 < γ) (hv : 0 < v) (d x₀ : ℝ) :
    ∃ β : ℝ≥0 → Ω × HalfPath → ℝ, IsPreBrownianReal β (P.prod wiener) ∧ (∀ p, Continuous (β · p)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ p ∂P.prod wiener,
        (∀ (X : ℝ → ℝ) (T : ℝ≥0∞), Continuous X → (∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → X x = driftPath v d x₀ (B · p.1) x) →
          ∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → SolvesUpTo (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · p) (inClock γ v (Ici 0) X)
            (clock γ v (Ici 0) X x)) ∧
        (d < 0 → ∀ X, X = driftPath v d x₀ (B · p.1) → ∀ ζ, ζ = ∫ y in Ici 0, speed γ v X y →
          IntegrableOn (speed γ v X) (Ici 0) ∧ 0 < ζ ∧ Tendsto (fun x => Real.exp (γ / 2 * X x)) atTop (𝓝 0) ∧
          Continuous (inClock γ v (Ici 0) X) ∧ (∀ s : ℝ≥0, (s : ℝ) < ζ → 0 < inClock γ v (Ici 0) X s) ∧
          (∀ s : ℝ≥0, ζ ≤ s → inClock γ v (Ici 0) X s = 0) ∧
          SolvesUpTo (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · p) (inClock γ v (Ici 0) X) ζ) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hB', hBc', hBm', hB0, hBB⟩ := exists_zeroed hB hBc hBm
  have hg := ae_good_of hγ hv d x₀ hB' hBc' hBm'
  have hG : ∀ᵐ ω ∂P, Good γ v (driftPath v d x₀ (B' · ω)) := by
    filter_upwards [hg] with ω h
    rcases le_or_gt 0 d with hd | hd
    · exact Or.inl (h.1 hd)
    · exact Or.inr (h.2 hd)
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_good_version (isPreBrownianReal_drv hγ hv hB' hBc' hBm' hB0 hG) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG] with p hp
    exact continuous_drv hγ hv (continuous_driftPath (hBc' p.1)) hp p.2)
  refine ⟨β, h1, h2, h3, ?_⟩
  filter_upwards [h4, Measure.quasiMeasurePreserving_fst.ae hBB, Measure.quasiMeasurePreserving_fst.ae hg] with p hp hBp hgp
  have hBe : (B · p.1) = (B' · p.1) := funext fun t => (hBp t).symm
  rw [hBe]
  set Y := driftPath v d x₀ (B' · p.1) with hYd
  have hY : Continuous Y := continuous_driftPath (hBc' p.1)
  have hY0 : uu γ Y 0 = Real.exp (γ / 2 * x₀) := uu_zero (hB0 p.1)
  have hmain : ∀ (X : ℝ → ℝ) (T : ℝ≥0∞), Continuous X → (∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → X x = Y x) →
      ∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → SolvesUpTo (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · p) (inClock γ v (Ici 0) X)
        (clock γ v (Ici 0) X x) := fun X T hX hXY x hx => by
    have hag : ∀ y ≤ x, ∀ r : ℝ, 0 ≤ r → r ≤ y → X r = Y r := fun y hy r h0 hr =>
      hXY ⟨r, h0⟩ ((ENNReal.coe_le_coe.2 ((show (⟨r, h0⟩ : ℝ≥0) ≤ y from hr).trans hy)).trans hx)
    have hX0 : uu γ X 0 = Real.exp (γ / 2 * x₀) := by rw [← hY0]; simp only [uu, hag x le_rfl 0 le_rfl x.coe_nonneg]
    rw [clock_eq_clk, ← hX0]
    refine solvesUpTo_of_mgf hγ hv hX x fun y hy s hs => ?_
    rw [hp, drv_clk hγ hv hY p.2 y s (by rw [← hs]; exact (clk_congr (hag y hy)).symm)]
    exact (mgf_congr (hag y hy)).symm
  refine ⟨hmain, ?_⟩
  rintro hd X rfl ζ rfl
  obtain ⟨g1, g2, g3⟩ := hgp.2 hd
  have hζ := tendsto_total g3
  have hlt := lt_of_tendsto_clock (strictMono_clk hγ hv hY) hζ
  have hVζ : ∀ s : ℝ≥0, (∫ y in Ici 0, speed γ v Y y) ≤ s → inClock γ v (Ici 0) Y s = 0 := fun s hs =>
    inClock_of_forall_lt fun x hx => by
      have := clock_eq_clk (γ := γ) (v := v) (X := Y) ⟨x, hx⟩
      exact (this.trans_lt (hlt _)).trans_le hs
  have hVc : Continuous (inClock γ v (Ici 0) Y) :=
    continuous_read (continuous_clk hY) (strictMono_clk hγ hv hY) clk_zero ((continuous_uu (γ := γ) hY).comp NNReal.continuous_coe)
      (fun y u h => inClock_clk hγ hv hY y u h) hζ (g1.comp tendsto_coe_top) (k := fun _ => 0) continuous_const (fun _ _ => rfl)
      fun u hu => by rw [hVζ u hu, add_zero]
  refine ⟨g3, ?_, g1, hVc, fun s hs => ?_, hVζ, ?_⟩
  · have := hlt 0; rwa [clk_zero] at this
  · obtain ⟨y, hy⟩ := ((tendsto_order.1 hζ).1 _ hs).exists
    exact inClock_pos hγ hv hY y hy.le
  · rw [← hY0]
    refine solvesUpTo_total hγ hv hY (h2 p) hVc hζ g2 fun x => ?_
    rw [hY0, ← clock_eq_clk]
    exact hmain Y ⊤ hY (fun _ _ => rfl) x le_top

/-- A process of the first coordinate which is a Brownian motion on the product is one on the first space. -/
theorem isPreBrownianReal_of_fst {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal (fun t (p : Ω × Ω') => X t p.1) (P.prod Q)) : IsPreBrownianReal X P := by
  have hm : ∀ t, AEMeasurable (X t) P := fun t => by
    obtain ⟨g, hg, hgX⟩ := h.aemeasurable t
    have h1 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap (μ := Q) (ν := P) |>.quasiMeasurePreserving.ae hgX)
    obtain ⟨w, hw⟩ := h1.exists
    exact ⟨fun ω => g (ω, w), hg.comp (measurable_id.prodMk measurable_const), hw⟩
  refine ⟨fun I => ⟨aemeasurable_pi_iff.2 fun i => hm i, ?_⟩⟩
  have h2 := (h.hasLaw I).map_eq
  rw [← h2]
  have h3 : AEMeasurable (fun ω => I.restrict (X · ω)) ((P.prod Q).map Prod.fst) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]; exact aemeasurable_pi_iff.2 fun i => hm i
  have h4 := AEMeasurable.map_map_of_aemeasurable h3 measurable_fst.aemeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h4
  exact h4

theorem bessel_clock_forward_aux (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) (x₀ : ℝ) :
    ∃ β : ℝ≥0 → Ω → ℝ, IsPreBrownianReal β P ∧ (∀ ω, Continuous (β · ω)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ ω ∂P, Tendsto (clock γ v (Ici 0) (driftPath v d x₀ (B · ω))) atTop atTop ∧
        InteractingSLE.Bessel.IsBesselPath (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · ω)
          (inClock γ v (Ici 0) (driftPath v d x₀ (B · ω))) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hB', hBc', hBm', hB0, hBB⟩ := exists_zeroed hB hBc hBm
  have hg : ∀ᵐ ω ∂P, Tendsto (clk γ v (driftPath v d x₀ (B' · ω))) atTop atTop := by
    filter_upwards [ae_good_of hγ hv d x₀ hB' hBc' hBm'] with ω h using h.1 hd
  have hG : ∀ᵐ ω ∂P, Good γ v (driftPath v d x₀ (B' · ω)) := hg.mono fun ω h => Or.inl h
  have hpre : IsPreBrownianReal (fun u ω => drv γ v d (driftPath v d x₀ (B' · ω)) 0 u) P := by
    refine isPreBrownianReal_of_fst (Q := wiener) ((isPreBrownianReal_drv hγ hv hB' hBc' hBm' hB0 hG).congr fun u => ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg] with p hp
    obtain ⟨y₁, h₁⟩ := (hp.eventually_ge_atTop (u : ℝ)).exists
    have hY := continuous_driftPath (v := v) (d := d) (x₀ := x₀) (hBc' p.1)
    obtain ⟨y, -, hy⟩ := surj_clock (continuous_clk hY) clk_zero h₁
    rw [drv_clk hγ hv hY p.2 y u hy, drv_clk hγ hv hY 0 y u hy]
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_good_version hpre (by
    filter_upwards [hG] with ω hω
    exact continuous_drv hγ hv (continuous_driftPath (hBc' ω)) hω 0)
  refine ⟨β, h1, h2, h3, ?_⟩
  filter_upwards [h4, hBB, hg] with ω hp hBp hgp
  have hBe : (B · ω) = (B' · ω) := funext fun t => (hBp t).symm
  rw [hBe]
  set Y := driftPath v d x₀ (B' · ω) with hYd
  have hY : Continuous Y := continuous_driftPath (hBc' ω)
  have hY0 : uu γ Y 0 = Real.exp (γ / 2 * x₀) := uu_zero (hB0 ω)
  have hS : ∀ x, SolvesUpTo (coef γ v d) (uu γ Y 0) (β · ω) (inClock γ v (Ici 0) Y) (clk γ v Y x) := fun x =>
    solvesUpTo_of_mgf hγ hv hY x fun y _ s hs => by rw [hp, drv_clk hγ hv hY 0 y s hs]
  have hex : ∀ u : ℝ≥0, ∃ y, (u : ℝ) < clk γ v Y y := fun u => (hgp.eventually_gt_atTop (u : ℝ)).exists
  have hpos : ∀ u, 0 < inClock γ v (Ici 0) Y u := fun u => let ⟨y, hy⟩ := hex u; inClock_pos hγ hv hY y hy.le
  refine ⟨?_, continuous_iff_continuousAt.2 fun u => ?_, fun u => (hpos u).le, ?_, fun u => ?_, fun u => ?_⟩
  · refine (hgp.comp tendsto_real_toNNReal_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Function.comp, ← clock_eq_clk, Real.coe_toNNReal x hx]
  · obtain ⟨y, hy⟩ := hex u
    exact continuousAt_read (continuous_clk hY) (strictMono_clk hγ hv hY) clk_zero
      ((continuous_uu (γ := γ) hY).comp NNReal.continuous_coe) (fun y u h => inClock_clk hγ hv hY y u h) hy
  · have : {s : ℝ | 0 ≤ s ∧ inClock γ v (Ici 0) Y s.toNNReal = 0} = ∅ := eq_empty_of_forall_notMem fun s hs => (hpos _).ne' hs.2
    rw [this, measure_empty]
  · obtain ⟨y, hy⟩ := hex u; exact (hS y u hy.le).1
  · obtain ⟨y, hy⟩ := hex u; rw [← hY0]; exact (hS y u hy.le).2

end MoT.S04B1
