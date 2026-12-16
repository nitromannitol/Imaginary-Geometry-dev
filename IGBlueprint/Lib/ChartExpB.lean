import IGBlueprint.Lib.ChartExp

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The exponential martingales of the chart coordinate: assembly -/

namespace IGBlueprint.Lib.ChartIto

open IGBlueprint.Lib.ChartGen InteractingSLE
open scoped Classical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
variable {q : ℝ} {Θ A K U Bt I : ℝ≥0 → Ω → ℝ} {G : Set Ω} {S : Ω → ℝ≥0}

theorem measurable_stateG (hG : MeasurableSet[𝓗 0] G) (hΘm : ∀ t, Measurable[𝓗 t] (Θ t))
    (hAm : ∀ t, Measurable[𝓗 t] (A t)) (hKm : ∀ t, Measurable[𝓗 t] (K t))
    (hUm : ∀ t, Measurable[𝓗 t] (U t)) (t : ℝ≥0) :
    Measurable[𝓗 t] (stateG Θ A K U G t) :=
  Measurable.ite (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG)
    ((hΘm t).prodMk ((hAm t).prodMk ((hKm t).prodMk (hUm t)))) measurable_const

theorem continuous_stateG (hΘc : ∀ ω ∈ G, Continuous (Θ · ω))
    (hAc : ∀ ω ∈ G, Continuous (A · ω)) (hKc : ∀ ω ∈ G, Continuous (K · ω))
    (hUc : ∀ ω ∈ G, Continuous (U · ω)) (ω : Ω) : Continuous (stateG Θ A K U G · ω) := by
  by_cases h : ω ∈ G
  · simp only [stateG, h, if_true]
    exact (hΘc ω h).prodMk ((hAc ω h).prodMk ((hKc ω h).prodMk (hUc ω h)))
  · simp only [stateG, h, if_false]
    exact continuous_const

theorem continuous_fsz (hΘc : ∀ ω ∈ G, Continuous (Θ · ω))
    (hAc : ∀ ω ∈ G, Continuous (A · ω)) (hKc : ∀ ω ∈ G, Continuous (K · ω))
    (hUc : ∀ ω ∈ G, Continuous (U · ω)) (hBc : ∀ ω, Continuous (Bt · ω))
    (hIc : ∀ ω ∈ G, Continuous (I · ω)) {ω : Ω} (h : ω ∈ G) :
    Continuous (fsz Θ A K U Bt I · ω) :=
  (((hΘc ω h).abs.max (hAc ω h).abs).max ((hKc ω h).abs.max (hUc ω h).abs)).max
    ((hBc ω).abs.max (hIc ω h))

theorem mOf_fallback (q : ℝ) (b : ℝ) : mOf q (((π, 0, 0, 0) : St), b) = 0 := by
  simp [mOf]

theorem zero_min' (x : ℝ≥0) : min 0 x = 0 := min_eq_left bot_le

theorem zero_min_coe (x : ℝ≥0) : min (0 : ℝ) x = 0 := min_eq_left x.coe_nonneg

/-- **The exponential martingales of the chart coordinate.** -/
theorem martingale_ex_chart {P : Measure Ω} {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁π : ε₁ ≤ π)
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
    (ν : ℝ) :
    Martingale (ex ν (Xlim q Θ A K U Bt G S) (Clim Θ A K U G S)) 𝓗 P := by
  have hP := hB.isProbabilityMeasure'
  have hBm : ∀ t, Measurable[𝓗 t] (Bt t) := hB.2.1
  obtain ⟨cb, hcb0, hcb⟩ := exists_cot_bound hε₁
  -- the localized martingales
  have hMn : ∀ (n : ℕ) (ν : ℝ), Martingale (ex ν (Xn q Θ A K U Bt I G S n)
      (Cn Θ A K U Bt I G S n)) 𝓗 P := by
    intro n ν
    set Gn' := Gn Θ A K U Bt I G n with hGn'
    have hsub : Gn' ⊆ G := inter_subset_left
    have hGn : MeasurableSet[𝓗 0] Gn' :=
      hG.inter (measurableSet_le (measurable_phi hG hΘm hAm hKm hUm hBm hIm n 0)
        measurable_const)
    have h0 : ∀ ω ∈ Gn', phi Θ A K U Bt I Gn' n 0 ω ≤ 0 := fun ω h => by
      have h2 : phi Θ A K U Bt I G n 0 ω ≤ 0 := h.2
      rw [phi_of_mem h.1] at h2
      rw [phi_of_mem h]
      exact h2
    have hpc := continuous_phi (G := Gn') (fun ω h => hΘc ω (hsub h)) (fun ω h => hAc ω (hsub h))
      (fun ω h => hKc ω (hsub h)) (fun ω h => hUc ω (hsub h)) hBc (fun ω h => hIc ω (hsub h)) n
    have hσ := isStoppingTime_sig hGn hS n
      (measurable_phi hGn hΘm hAm hKm hUm hBm hIm n) hpc
    set σ := sig Θ A K U Bt I Gn' S n with hσdef
    have hIto := martingale_chartΦ_stopped (q := q) (S := S) ν hε₁ hε₁π hB hBc hB0 hGn hΘm hAm
      hKm hUm hIm (fun ω h => hΘc ω (hsub h)) (fun ω h => hAc ω (hsub h))
      (fun ω h => hKc ω (hsub h)) (fun ω h => hUc ω (hsub h)) (fun ω h => hIc ω (hsub h)) hS
      (fun ω h => hli ω (hsub h)) (fun ω h => hΛ ω (hsub h)) (fun ω h => hI ω (hsub h))
      (fun ω h => hgen ν ω (hsub h)) (fun ω h => hcl ω (hsub h)) n h0
    set pp : ℝ≥0 → Ω → St × ℝ := fun t ω =>
      (stateG Θ A K U Gn' (min t (σ ω)) ω, Bt (min t (σ ω)) ω) with hpp
    have hppm : ∀ t, Measurable[𝓗 t] (pp t) := fun t =>
      (measurable_stopped (measurable_stateG hGn hΘm hAm hKm hUm)
        (continuous_stateG (fun ω h => hΘc ω (hsub h)) (fun ω h => hAc ω (hsub h))
          (fun ω h => hKc ω (hsub h)) (fun ω h => hUc ω (hsub h))) hσ t).prodMk
        (measurable_stopped hBm hBc hσ t)
    have hσ0 : ∀ ω, ω ∉ Gn' → σ ω = 0 := fun ω h => sig_of_not_mem h
    have hHb : ∀ t ω, |(ν * mOf q (pp t ω) - ν ^ 2 / 2 * uOf (pp t ω)) -
        ν * Bt (min t (σ ω)) ω + ν ^ 2 * (min t (σ ω) : ℝ) / 2| ≤
        |ν| * (((n : ℝ) * cb + n) / Real.sqrt q) + ν ^ 2 / 2 * n + |ν| * n + ν ^ 2 * n / 2 := by
      intro t ω
      by_cases h : ω ∈ Gn'
      · have hs : min t (σ ω) ≤ σ ω := min_le_right _ _
        obtain ⟨a, b, c, d, e, -⟩ := phi_bounds h (phi_le_of_le_sig h (hpc ω) (h0 ω h) hs)
        have hsn : ((min t (σ ω) : ℝ≥0) : ℝ) ≤ n := by
          have := hs.trans (sig_le_n (S := S) h)
          exact_mod_cast this
        have hcot := hcb _ (hcl ω (hsub h) _ (hs.trans (sig_le_S h)))
        set s := min t (σ ω)
        have hm : |mOf q (pp t ω)| ≤ ((n : ℝ) * cb + n) / Real.sqrt q := by
          simp only [hpp, mOf, stateG, h, if_true]
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg q)]
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg q)
          calc |A s ω * Real.cot ((Θ s ω - Real.sqrt q * Bt s ω) / 2) + K s ω|
              ≤ |A s ω| * |Real.cot ((Θ s ω - Real.sqrt q * Bt s ω) / 2)| + |K s ω| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ n * cb + n := by
                gcongr
        have hu : |uOf (pp t ω)| ≤ n := by
          simp only [hpp, uOf, stateG, h, if_true]; exact d
        have hsn' : min (t : ℝ) (σ ω) ≤ n :=
          (min_le_right _ _).trans (by exact_mod_cast (sig_le_n (S := S) h))
        have hmin0 : 0 ≤ min (t : ℝ) (σ ω) := le_min t.coe_nonneg (σ ω).coe_nonneg
        refine (abs4 _ _ _ _).trans ?_
        simp only [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ν), abs_two,
          abs_of_nonneg hmin0]
        have hν := abs_nonneg ν
        gcongr
      · have hz : (ν * mOf q (pp t ω) - ν ^ 2 / 2 * uOf (pp t ω)) -
            ν * Bt (min t (σ ω)) ω + ν ^ 2 * (min (t : ℝ) (σ ω)) / 2 = 0 := by
          simp only [hpp, hσ0 ω h, min_zero', stateG, h, if_false, mOf_fallback, uOf, hB0,
            NNReal.coe_zero, min_eq_right t.coe_nonneg]
          ring
        rw [hz, abs_zero]
        positivity
    have hsp := martingale_splice hB hBc hσ ν
      (H := fun t ω => ν * mOf q (pp t ω) - ν ^ 2 / 2 * uOf (pp t ω))
      (fun t => (measurable_const.mul ((measurable_mOf q).comp (hppm t))).sub
        (measurable_const.mul (measurable_uOf.comp (hppm t))))
      (fun ω => by
        by_cases h : ω ∈ Gn'
        · have hs := continuous_min_stop σ ω
          have hΘs := (hΘc ω (hsub h)).comp hs
          have hAs := (hAc ω (hsub h)).comp hs
          have hKs := (hKc ω (hsub h)).comp hs
          have hUs := (hUc ω (hsub h)).comp hs
          have hBs := (hBc ω).comp hs
          have hcot : Continuous fun t => Real.cot ((Θ (min t (σ ω)) ω -
              Real.sqrt q * Bt (min t (σ ω)) ω) / 2) :=
            (continuousOn_cot_half hε₁).comp_continuous (hΘs.sub (continuous_const.mul hBs))
              fun t => hcl ω (hsub h) _ ((min_le_right _ _).trans (sig_le_S h))
          simp only [hpp, stateG, h, if_true, mOf, uOf]
          exact (continuous_const.mul (((hAs.mul hcot).add hKs).div_const _)).sub
            (continuous_const.mul hUs)
        · simp only [hpp, hσ0 ω h, min_zero']
          exact continuous_const)
      (fun t ω => by simp only [hpp, min_assoc, min_self]) hHb
      (by
        convert hIto using 1
        funext t ω
        simp only [chartΦ, chartH_eq_mOf, hpp, hσdef])
    convert hsp using 1
    funext t ω
    simp only [ex, Xn, Cn, hpp, uOf]
    congr 1
    ring
  -- the limit
  refine martingale_exp_limit (Xn := Xn q Θ A K U Bt I G S) (Cn := Cn Θ A K U Bt I G S) hMn
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ν
  · intro n ω
    simp only [Xn, zero_min', sub_self, add_zero]
    by_cases h : ω ∈ Gn Θ A K U Bt I G n
    · simp only [stateG, h, if_true]
      exact hM0 ω h.1
    · simp only [stateG, h, if_false, mOf_fallback]
  · intro n ω
    simp only [Cn, zero_min', NNReal.coe_zero, zero_min_coe, sub_self, add_zero, uOf]
    by_cases h : ω ∈ Gn Θ A K U Bt I G n
    · simp only [stateG, h, if_true]
      exact hU0 ω h.1
    · simp only [stateG, h, if_false]
  · intro t
    refine ⟨max Ub 0 + t, fun n ω => ?_⟩
    set σ' := sig Θ A K U Bt I (Gn Θ A K U Bt I G n) S n ω
    have hst : min (t : ℝ) σ' ≤ t := min_le_left _ _
    have hs0 : 0 ≤ min (t : ℝ) σ' := le_min t.coe_nonneg σ'.coe_nonneg
    simp only [Cn, uOf]
    by_cases h : ω ∈ Gn Θ A K U Bt I G n
    · simp only [stateG, h, if_true]
      have hU := hUb ω h.1 (min t σ') ((min_le_right _ _).trans (sig_le_S h))
      calc |U (min t σ') ω + ((t : ℝ) - min (t : ℝ) σ')|
          ≤ |U (min t σ') ω| + |(t : ℝ) - min (t : ℝ) σ'| := abs_add_le _ _
        _ ≤ max Ub 0 + t := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ) - min (t : ℝ) σ')]
          linarith [le_max_left Ub 0]
    · simp only [stateG, h, if_false]
      rw [zero_add, abs_of_nonneg (by linarith)]
      linarith [le_max_right Ub 0]
  · intro t
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ G
    · have hev := eventually_sig (S := S) h (continuous_fsz hΘc hAc hKc hUc hBc hIc h)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp only [Xn, Xlim, hn.2, stateG, hn.1, h, if_true]
    · have hn : ∀ n, ω ∉ Gn Θ A K U Bt I G n := fun n hn => h hn.1
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      simp only [Xn, Xlim, sig_of_not_mem (hn n), min_zero', stateG, hn n, h, if_false,
        mOf_fallback, hB0, sub_zero, zero_add]
  · intro t
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ G
    · have hev := eventually_sig (S := S) h (continuous_fsz hΘc hAc hKc hUc hBc hIc h)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp only [Cn, Clim, uOf, hn.2, stateG, hn.1, h, if_true]
    · have hn : ∀ n, ω ∉ Gn Θ A K U Bt I G n := fun n hn => h hn.1
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      simp only [Cn, Clim, uOf, sig_of_not_mem (hn n), min_zero', stateG, hn n, h, if_false,
        NNReal.coe_zero, min_eq_right t.coe_nonneg, sub_zero, zero_add]
  · intro t
    have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
    have hst := measurable_stopped (measurable_stateG hG hΘm hAm hKm hUm)
      (continuous_stateG hΘc hAc hKc hUc) hS t
    have hbs := measurable_stopped hBm hBc hS t
    exact Measurable.ite hGt (((measurable_mOf q).comp (hst.prodMk hbs)).add ((hBm t).sub hbs))
      (hBm t)
  · intro t
    have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
    have hst := measurable_stopped (measurable_stateG hG hΘm hAm hKm hUm)
      (continuous_stateG hΘc hAc hKc hUc) hS t
    have hts := measurable_stopped (X := fun t _ => (t : ℝ)) (fun _ => measurable_const)
      (fun _ => NNReal.continuous_coe) hS t
    have hu : Measurable fun p : St => p.2.2.2 := by fun_prop
    exact Measurable.ite hGt ((hu.comp hst).add (measurable_const.sub hts)) measurable_const

end IGBlueprint.Lib.ChartIto
