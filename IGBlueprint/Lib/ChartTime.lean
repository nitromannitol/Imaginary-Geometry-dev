import IGBlueprint.Lib.ChartExpB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The time change of the chart coordinate

The coordinate `Xlim`, run on the clock `Clim`, is a Brownian motion of the time-changed
filtration (`isFilteredBrownianReal_chart`, Leo's `ZhanGT4.isFilteredBrownianReal_timeChange`). -/

namespace IGBlueprint.Lib.ChartIto

open IGBlueprint.Lib.ChartGen InteractingSLE
open scoped Classical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
variable {q : ℝ} {Θ A K U Bt I : ℝ≥0 → Ω → ℝ} {G : Set Ω} {S : Ω → ℝ≥0}

/-- The clock with the arguments in the order of Leo's time change. -/
def clk (Θ A K U : ℝ≥0 → Ω → ℝ) (G : Set Ω) (S : Ω → ℝ≥0) (ω : Ω) (r : ℝ≥0) : ℝ :=
  Clim Θ A K U G S r ω

theorem measurable_Xlim (hB : Adapted 𝓗 Bt) (hBc : ∀ ω, Continuous (Bt · ω))
    (hG : MeasurableSet[𝓗 0] G)
    (hΘm : ∀ t, Measurable[𝓗 t] (Θ t)) (hAm : ∀ t, Measurable[𝓗 t] (A t))
    (hKm : ∀ t, Measurable[𝓗 t] (K t)) (hUm : ∀ t, Measurable[𝓗 t] (U t))
    (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω)) (hUc : ∀ ω ∈ G, Continuous (U · ω))
    (hS : IsStoppingTime 𝓗 fun ω => (S ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓗 t] (Xlim q Θ A K U Bt G S t) := by
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
  have hst := measurable_stopped (measurable_stateG hG hΘm hAm hKm hUm)
    (continuous_stateG hΘc hAc hKc hUc) hS t
  have hbs := measurable_stopped hB hBc hS t
  exact Measurable.ite hGt (((measurable_mOf q).comp (hst.prodMk hbs)).add ((hB t).sub hbs))
    (hB t)

theorem measurable_Clim (hG : MeasurableSet[𝓗 0] G)
    (hΘm : ∀ t, Measurable[𝓗 t] (Θ t)) (hAm : ∀ t, Measurable[𝓗 t] (A t))
    (hKm : ∀ t, Measurable[𝓗 t] (K t)) (hUm : ∀ t, Measurable[𝓗 t] (U t))
    (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω)) (hUc : ∀ ω ∈ G, Continuous (U · ω))
    (hS : IsStoppingTime 𝓗 fun ω => (S ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓗 t] (Clim Θ A K U G S t) := by
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
  have hst := measurable_stopped (measurable_stateG hG hΘm hAm hKm hUm)
    (continuous_stateG hΘc hAc hKc hUc) hS t
  have hts := measurable_stopped (X := fun t _ => (t : ℝ)) (fun _ => measurable_const)
    (fun _ => NNReal.continuous_coe) hS t
  have hu : Measurable fun p : St => p.2.2.2 := by fun_prop
  exact Measurable.ite hGt ((hu.comp hst).add (measurable_const.sub hts)) measurable_const

theorem continuous_Xlim {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hBc : ∀ ω, Continuous (Bt · ω))
    (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω))
    (hcl : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → Θ t ω - Real.sqrt q * Bt t ω ∈ Icc ε₁ (2 * π - ε₁))
    (ω : Ω) : Continuous (Xlim q Θ A K U Bt G S · ω) := by
  by_cases h : ω ∈ G
  · have hs := continuous_min_stop S ω
    have hΘs := (hΘc ω h).comp hs
    have hAs := (hAc ω h).comp hs
    have hKs := (hKc ω h).comp hs
    have hBs := (hBc ω).comp hs
    have hcot : Continuous fun t => Real.cot ((Θ (min t (S ω)) ω -
        Real.sqrt q * Bt (min t (S ω)) ω) / 2) :=
      (continuousOn_cot_half hε₁).comp_continuous (hΘs.sub (continuous_const.mul hBs))
        fun t => hcl ω h _ (min_le_right _ _)
    simp only [Xlim, stateG, h, if_true, mOf]
    exact ((((hAs.mul hcot).add hKs).div_const _)).add ((hBc ω).sub hBs)
  · simp only [Xlim, h, if_false]
    exact hBc ω

theorem continuous_clk (hUc : ∀ ω ∈ G, Continuous (U · ω)) (ω : Ω) :
    Continuous (clk Θ A K U G S ω) := by
  show Continuous fun r => Clim Θ A K U G S r ω
  by_cases h : ω ∈ G
  · have hs := continuous_min_stop S ω
    simp only [Clim, stateG, h, if_true]
    exact ((hUc ω h).comp hs).add (NNReal.continuous_coe.sub
      (NNReal.continuous_coe.min continuous_const))
  · simp only [Clim, h, if_false]
    exact NNReal.continuous_coe

/-- The clock grows at rate at least `c`. -/
theorem clk_sub_ge {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hUlb : ∀ ω ∈ G, ∀ s t : ℝ≥0, s ≤ t → t ≤ S ω → c * ((t : ℝ) - s) ≤ U t ω - U s ω)
    (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    c * ((t : ℝ) - s) ≤ clk Θ A K U G S ω t - clk Θ A K U G S ω s := by
  have hst' : (s : ℝ) ≤ t := hst
  by_cases h : ω ∈ G
  · simp only [clk, Clim, stateG, h, if_true]
    have hm : min s (S ω) ≤ min t (S ω) := min_le_min_right _ hst
    have hU := hUlb ω h _ _ hm (min_le_right _ _)
    have hm' : ((min s (S ω) : ℝ≥0) : ℝ) ≤ (min t (S ω) : ℝ≥0) := hm
    simp only [NNReal.coe_min] at hm' hU ⊢
    -- the linear part is nondecreasing
    have hlin : (s : ℝ) - min (s : ℝ) (S ω) ≤ (t : ℝ) - min (t : ℝ) (S ω) := by
      rcases le_total (t : ℝ) (S ω) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (hst'.trans h1)]; simp
      · rw [min_eq_right h1]
        rcases le_total (s : ℝ) (S ω) with h2 | h2
        · rw [min_eq_left h2]; linarith
        · rw [min_eq_right h2]; linarith
    nlinarith
  · simp only [clk, Clim, h, if_false]
    nlinarith

/-- **The chart coordinate on its clock is a Brownian motion.** -/
theorem isFilteredBrownianReal_chart {P : Measure Ω} {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁π : ε₁ ≤ π)
    (hB : IsFilteredBrownianReal 𝓗 Bt P) (hBc : ∀ ω, Continuous (Bt · ω))
    (hB0 : ∀ ω, Bt 0 ω = 0) (hG : MeasurableSet[𝓗 0] G)
    (hΘm : ∀ t, Measurable[𝓗 t] (Θ t)) (hAm : ∀ t, Measurable[𝓗 t] (A t))
    (hKm : ∀ t, Measurable[𝓗 t] (K t)) (hUm : ∀ t, Measurable[𝓗 t] (U t))
    (hIm : ∀ t, Measurable[𝓗 t] (I t))
    (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω)) (hUc : ∀ ω ∈ G, Continuous (U · ω))
    (hIc : ∀ ω ∈ G, Continuous (I · ω))
    (hS : IsStoppingTime 𝓗 fun ω => (S ω : WithTop ℝ≥0)) {lam : ℝ → Ω → St}
    (hli : ∀ ω ∈ G, ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (lam · ω) volume 0 t)
    (hΛ : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → ((Θ t ω, A t ω, K t ω, U t ω) : St) =
      (Θ 0 ω, A 0 ω, K 0 ω, U 0 ω) + ∫ s in (0 : ℝ)..t, lam s ω)
    (hI : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → I t ω = ∫ s in (0 : ℝ)..t, ‖lam s ω‖)
    (hgen : ∀ ν : ℝ, ∀ ω ∈ G, ∀ s : ℝ, 0 ≤ s → s ≤ S ω →
      Ito.itoGen (chartΦ q ν) ((Θ s.toNNReal ω, A s.toNNReal ω, K s.toNNReal ω, U s.toNNReal ω),
        Bt s.toNNReal ω) (lam s ω) = 0)
    (hcl : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → Θ t ω - Real.sqrt q * Bt t ω ∈ Icc ε₁ (2 * π - ε₁))
    (hM0 : ∀ ω ∈ G, mOf q ((Θ 0 ω, A 0 ω, K 0 ω, U 0 ω), Bt 0 ω) = 0)
    (hU0 : ∀ ω ∈ G, U 0 ω = 0) {Ub : ℝ} (hUb : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → |U t ω| ≤ Ub)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hUlb : ∀ ω ∈ G, ∀ s t : ℝ≥0, s ≤ t → t ≤ S ω → c * ((t : ℝ) - s) ≤ U t ω - U s ω)
    (hτ : ∀ u, IsStoppingTime 𝓗 (ZhanGT4.invClock (clk Θ A K U G S) u))
    (hmono : ∀ u v, u ≤ v → ∀ ω, ZhanGT4.invClock (clk Θ A K U G S) u ω ≤
      ZhanGT4.invClock (clk Θ A K U G S) v ω) :
    IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓗 hτ hmono)
      (fun u ω => Xlim q Θ A K U Bt G S (ZhanGT4.invClockT (clk Θ A K U G S) u ω) ω) P := by
  have hP := hB.isProbabilityMeasure'
  have hCc := continuous_clk (Θ := Θ) (A := A) (K := K) (S := S) hUc
  have hC0 : ∀ ω, clk Θ A K U G S ω 0 = 0 := fun ω => by
    by_cases h : ω ∈ G
    · simp [clk, Clim, stateG, h, hU0 ω h]
    · simp [clk, Clim, h]
  have hlb : ∀ ω r, c * r ≤ clk Θ A K U G S ω r := fun ω r => by
    have := clk_sub_ge (Θ := Θ) (A := A) (K := K) (s := 0) hc.le hc1 hUlb ω
      (bot_le : (0 : ℝ≥0) ≤ r)
    rw [hC0, NNReal.coe_zero, sub_zero, sub_zero] at this
    exact this
  have hCs : ∀ ω, StrictMono (clk Θ A K U G S ω) := fun ω s t hst => by
    have := clk_sub_ge (Θ := Θ) (A := A) (K := K) hc.le hc1 hUlb ω hst.le
    have hst' : (s : ℝ) < t := hst
    nlinarith
  have hCm : ∀ r : ℝ≥0, Measurable[𝓗 r] fun ω => clk Θ A K U G S ω r := fun r =>
    measurable_Clim hG hΘm hAm hKm hUm hΘc hAc hKc hUc hS r
  have hX0 : ∀ ω, Xlim q Θ A K U Bt G S 0 ω = 0 := fun ω => by
    by_cases h : ω ∈ G
    · simp only [Xlim, h, if_true, zero_min', sub_self, add_zero, stateG]
      exact hM0 ω h
    · simp only [Xlim, h, if_false, hB0]
  exact ZhanGT4.isFilteredBrownianReal_timeChange (Q := P)
    (continuous_Xlim hε₁ hBc hΘc hAc hKc hcl)
    (measurable_Xlim hB.2.1 hBc hG hΘm hAm hKm hUm hΘc hAc hKc hUc hS) hX0 hCc hCs hC0 hc hlb
    hCm (fun ν => martingale_ex_chart hε₁ hε₁π hB hBc hB0 hG hΘm hAm hKm hUm hIm hΘc hAc hKc
      hUc hIc hS hli hΛ hI hgen hcl hM0 hU0 hUb ν)

end IGBlueprint.Lib.ChartIto
