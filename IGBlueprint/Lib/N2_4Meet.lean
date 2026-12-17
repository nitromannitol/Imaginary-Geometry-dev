import IGBlueprint.Lib.N2_4
import IGBlueprint.Lib.BesselAe
import IGBlueprint.Lib.BesselRec

/-!
# Node 2.4: the force point meets the driver when `ρ < q/2 - 2`

First part of conjunct 2 of node 2.4 (IG.tex 898-909). For one right force mark at `x > 0` of
weight `ρ < q/2 - 2`, the gap `A = V - W` vanishes up to the lifetime almost surely.

* A finite lifetime ends at the threshold, which for one right mark is a meeting
  (`eq_of_threshold`).
* With infinite lifetime and no meeting, `A > 0` obeys
  `A t = x - √q B t + ∫₀ᵗ (2+ρ)/A` (`gap_eq`).
  - If `2 + ρ > 0`, then `√(2/(2+ρ)) A` is a real forward Loewner flow driven by `√κ' B` with
    `κ' = 2q/(2+ρ) > 4` (`forwardFlow_gap`). Leo's `ae_exists_not_alive` says such a flow
    dies.
  - If `2 + ρ ≤ 0`, then `A ≤ x - √q B`. The Bessel path of drift `1/4` from `x/√q` driven by
    `-B` has a zero, where `B ≥ x/√q`.
* `ae_meet_evol`: the meeting on an integrated evolution. `ae_meet`: on an experiment.
* `measurableSet_meetSet`, `ae_contact`: transfer to the stage law, with a first contact.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Bessel
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4Meet

open IGBlueprint IGBlueprint.Lib.N2_4

/-- For one right mark, the threshold condition is a meeting of the mark and the driver. -/
theorem eq_of_threshold {ρL vL : Fin 0 → ℝ} {ρR vR : Fin 1 → ℝ} {w : ℝ}
    (h : InteractingSLE.ForceWord.ThresholdCondition ρL ρR w vL vR) : vR 0 = w := by
  rcases h with h | h
  · norm_num at h
  · by_contra hne
    have he : (Finset.univ.filter fun i : Fin 1 => vR i = w) = ∅ := by
      ext i
      fin_cases i
      simp [hne]
    rw [he, Finset.sum_empty] at h
    norm_num at h

/-- The integrated equations of the driver and the mark give the equation of the gap. -/
theorem gap_eq {q ρ x : ℝ} {W V b : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hW : W t = √q * b t + ∫ s in (0 : ℝ)..t, ρ / (W s.toNNReal - V s.toNNReal))
    (hV : V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)) :
    V t - W t = x - √q * b t + ∫ s in (0 : ℝ)..t, (2 + ρ) / (V s.toNNReal - W s.toNNReal) := by
  have key : ∀ (c a d : ℝ), c / (a - d) = -c * (d - a)⁻¹ := fun c a d => by
    rw [← neg_sub d a, div_neg, div_eq_mul_inv]
    ring
  have e1 : (∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)) =
      -2 * ∫ s in (0 : ℝ)..t, (W s.toNNReal - V s.toNNReal)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => key 2 _ _
  have e2 : (∫ s in (0 : ℝ)..t, ρ / (W s.toNNReal - V s.toNNReal)) =
      ρ * ∫ s in (0 : ℝ)..t, (W s.toNNReal - V s.toNNReal)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => div_eq_mul_inv _ _
  have e3 : (∫ s in (0 : ℝ)..t, (2 + ρ) / (V s.toNNReal - W s.toNNReal)) =
      -(2 + ρ) * ∫ s in (0 : ℝ)..t, (W s.toNNReal - V s.toNNReal)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => key (2 + ρ) _ _
  rw [e3]
  rw [e1] at hV
  rw [e2] at hW
  linear_combination hV - hW

/-- A positive gap with `2 + ρ > 0` gives, after scaling by `√(2/(2+ρ))`, a real path of the
forward Loewner flow driven by `√(2q/(2+ρ)) b`. -/
theorem forwardFlow_gap {q ρ x : ℝ} (hρ : 0 < 2 + ρ) {A b : ℝ≥0 → ℝ} (hA : Continuous A)
    (hpos : ∀ t, 0 < A t)
    (heq : ∀ t : ℝ≥0, A t = x - √q * b t + ∫ s in (0 : ℝ)..t, (2 + ρ) / A s.toNNReal) (n : ℝ) :
    QuantumZipper.IsForwardSol (fun r => √(2 / (2 + ρ) * q) * b r.toNNReal)
      ((√(2 / (2 + ρ)) * x : ℝ) : ℂ) n (fun r => ((√(2 / (2 + ρ)) * A r.toNNReal : ℝ) : ℂ)) := by
  have hsq : √(2 / (2 + ρ) * q) = √(2 / (2 + ρ)) * √q := Real.sqrt_mul (div_pos two_pos hρ).le q
  set l := √(2 / (2 + ρ)) with hl
  have hl2 : l * l = 2 / (2 + ρ) := Real.mul_self_sqrt (div_pos two_pos hρ).le
  have hl0 : 0 < l := Real.sqrt_pos.2 (div_pos two_pos hρ)
  refine ⟨(Complex.continuous_ofReal.comp (continuous_const.mul
    (hA.comp continuous_real_toNNReal))).continuousOn, fun t ht => ⟨?_, ?_⟩⟩
  · exact Complex.ofReal_ne_zero.2 (mul_pos hl0 (hpos _)).ne'
  · have hI : ∫ s in (0 : ℝ)..t, (2 : ℂ) / ((l * A s.toNNReal : ℝ) : ℂ) =
        ((l * ∫ s in (0 : ℝ)..t, (2 + ρ) / A s.toNNReal : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show (2 : ℂ) / ((l * A s.toNNReal : ℝ) : ℂ) = ((l * ((2 + ρ) / A s.toNNReal) : ℝ) : ℂ)
      rw [← BesselRec.two_div_eq hρ hl2]
      push_cast
      ring
    rw [hI]
    show ((l * A t.toNNReal : ℝ) : ℂ) = ((l * x : ℝ) : ℂ) -
      ((√(2 / (2 + ρ) * q) * b t.toNNReal : ℝ) : ℂ) +
        ((l * ∫ s in (0 : ℝ)..t, (2 + ρ) / A s.toNNReal : ℝ) : ℂ)
    rw [heq t.toNNReal, Real.coe_toNNReal t ht.1, hsq]
    push_cast
    ring

/-- **Meeting on an integrated evolution.** One right mark at `x > 0` with weight
`ρ < q/2 - 2`: almost surely the mark meets the driver up to the lifetime. -/
theorem ae_meet_evol {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < q / 2 - 2)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {xL ρL : Fin 0 → ℝ} {xR ρR : Fin 1 → ℝ}
    (hxR : xR 0 = x) (hρR : ρR 0 = ρ) {W : ℝ≥0 → Ω → ℝ} {VL : Fin 0 → ℝ≥0 → Ω → ℝ}
    {VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) ∧ ∀ i, Continuous (fun t => VR i t ω)) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω ∧ VR 0 t ω = W t ω := by
  obtain ⟨hBF, -, -, -, hpath⟩ := hE
  have hBr : IsBrownianReal B P := hBF.1
  have hBm : ∀ t, Measurable (B t) := fun t => (hBF.2.1 t).mono (F.le t) le_rfl
  have hsq0 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  -- the Brownian motion starts at `0`
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [hpath] with ω hp
    obtain ⟨hW0, -, hV0, -, -, -, -, -, -, -, -, -, hWeq, -, -, -, -, -, hth0, -⟩ := hp
    have hζ : (0 : ℝ≥0∞) < ζ ω := by
      rcases eq_zero_or_pos (ζ ω) with h | h
      · have h' := eq_of_threshold (hth0 h)
        rw [hxR] at h'
        exact absurd h' hx.ne'
      · exact h
    have h := hWeq 0 (by exact_mod_cast hζ)
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero,
      add_zero] at h
    have hW0' : W 0 ω = 0 := hW0
    rw [hW0'] at h
    exact (mul_eq_zero.1 h.symm).elim (fun h0 => absurd h0 hsq0) id
  -- a version of `B` with every path continuous and starting at `0`
  obtain ⟨M, -, hMc, hMm, hMB⟩ := BesselAe.exists_cont_version hBr.toIsPreBrownianReal hBr.cont hBm
  set N : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω with hNdef
  have hNB : ∀ᵐ ω ∂P, ∀ t, N t ω = B t ω := by
    filter_upwards [hMB, hB0] with ω h1 h2 t
    simp only [hNdef, h1, h2, sub_zero]
  have hNpre : IsPreBrownianReal N P := hBr.toIsPreBrownianReal.congr fun t => by
    filter_upwards [hNB] with ω hω using (hω t).symm
  have hNc : ∀ ω, Continuous (N · ω) := fun ω => (hMc ω).sub continuous_const
  have hNm : ∀ t, Measurable (N t) := fun t => (hMm t).sub (hMm 0)
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω => sub_self _
  have hNbr : IsBrownianReal N P := ⟨hNpre, ae_of_all _ hNc⟩
  -- no positive path obeys the gap equation driven by `N`
  have hkill : ∀ᵐ ω ∂P, ¬ ∃ A : ℝ≥0 → ℝ, Continuous A ∧ (∀ t, 0 < A t) ∧
      ∀ t : ℝ≥0, A t = x - √q * N t ω + ∫ s in (0 : ℝ)..t, (2 + ρ) / A s.toNNReal := by
    rcases lt_or_ge 0 (2 + ρ) with h2 | h2
    · have hκ : 4 < 2 / (2 + ρ) * q := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ h2]
        linarith
      have hz : 0 < √(2 / (2 + ρ)) * x := mul_pos (Real.sqrt_pos.2 (div_pos two_pos h2)) hx
      filter_upwards [InteractingSLE.ae_exists_not_alive hNbr hNm hNc hN0 hκ hz] with ω hω
        ⟨A, hA, hApos, heq⟩
      obtain ⟨n, hn⟩ := hω
      exact hn ⟨_, forwardFlow_gap h2 hA hApos heq n⟩
    · have hNneg : IsPreBrownianReal (-N) P := hNpre.neg
      have hc1 : ∀ ω, Continuous ((-N) · ω) := fun ω => (hNc ω).neg
      have hm1 : ∀ r, Measurable ((-N) r) := fun r => (hNm r).neg
      have h01 : ∀ ω, (-N) 0 ω = 0 := fun ω => by simp [hN0]
      have hxq : 0 < x / √q := div_pos hx (Real.sqrt_pos.2 hq)
      have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
      have hc2 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
      filter_upwards [BesselRec.ae_exists_zero_of_pos hNneg hc1 hm1 h01 hc0 hc2 hxq,
        ae_isBesselPath hNneg hc1 hm1 hc0 hxq.le] with ω hω hX ⟨A, hA, hApos, heq⟩
      obtain ⟨t, -, hz⟩ := hω
      have hY : besselProc (1 / 4) (x / √q) (-N) t ω = x / √q + -(N t ω) +
          ∫ s in (0 : ℝ)..(t : ℝ), (1 / 4 : ℝ) / besselProc (1 / 4) (x / √q) (-N) s.toNNReal ω :=
        hX.2.2.2.2 t
      have hI1 : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          (1 / 4 : ℝ) / besselProc (1 / 4) (x / √q) (-N) s.toNNReal ω :=
        intervalIntegral.integral_nonneg t.coe_nonneg fun s _ => div_nonneg hc0.le (hX.2.1 _)
      rw [hz] at hY
      have hNt : x / √q ≤ N t ω := by linarith
      have hxN : x ≤ √q * N t ω := by
        have h1 := mul_le_mul_of_nonneg_left hNt (Real.sqrt_nonneg q)
        have h2' : √q * (x / √q) = x := by field_simp
        linarith
      have hI2 : ∫ s in (0 : ℝ)..(t : ℝ), (2 + ρ) / A s.toNNReal ≤ 0 := by
        have h := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
          (f := fun s : ℝ => -((2 + ρ) / A s.toNNReal))
          fun s _ => neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h2 (hApos _).le)
        rw [intervalIntegral.integral_neg] at h
        linarith
      have h3 := heq t
      have h4 := hApos t
      linarith
  filter_upwards [hpath, hc, hNB, hkill] with ω hp hcω hNω hk
  obtain ⟨hWc, hVc⟩ := hcω
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -, -, hWeq, -, hVeq, -, -, -, hth0, hthT⟩ := hp
  by_cases hζ : ζ ω = ⊤
  · by_contra hno
    push Not at hno
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω := fun t => by rw [hζ]; exact ENNReal.coe_lt_top
    have hApos : ∀ t, 0 < VR 0 t ω - W t ω := fun t =>
      sub_pos.2 (lt_of_le_of_ne (hle t (hlt t) 0) (hno t (by rw [hζ]; exact le_top)).symm)
    refine hk ⟨fun t => VR 0 t ω - W t ω, (hVc 0).sub hWc, hApos, fun t => ?_⟩
    have hw := hWeq t (hlt t)
    have hv := hVeq t (hlt t) 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, add_zero, hρR] at hw
    rw [hxR] at hv
    rw [← hNω t] at hw
    exact gap_eq (W := fun t => W t ω) (V := fun t => VR 0 t ω) (b := fun t => N t ω) hw hv
  · set T := (ζ ω).toNNReal with hT
    have hTζ : (T : ℝ≥0∞) = ζ ω := ENNReal.coe_toNNReal hζ
    have hT0 : 0 < T := by
      rcases eq_zero_or_pos T with h | h
      · have hz : ζ ω = 0 := by rw [← hTζ, h, ENNReal.coe_zero]
        have h' := eq_of_threshold (hth0 hz)
        rw [hxR] at h'
        exact absurd h' hx.ne'
      · exact h
    have hlim : Tendsto (fun t => (W t ω, fun i => VL i t ω, fun i => VR i t ω)) (𝓝[<] T)
        (𝓝 (W T ω, fun i => VL i T ω, fun i => VR i T ω)) :=
      ((hWc.tendsto T).prodMk_nhds ((tendsto_pi_nhds.2 fun i => i.elim0).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => (hVc i).tendsto T))).mono_left nhdsWithin_le_nhds
    exact ⟨T, hTζ.le, eq_of_threshold (hthT T hT0 hTζ _ _ _ hlim)⟩

/-- **Meeting on an experiment.** -/
theorem ae_meet {q x ρ : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life ∧ (X ω).V .right 0 t = (X ω).W t := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfr⟩ := hR
  have := hP
  have hc : ∀ᵐ ω ∂e.law, Continuous (fun t => (X ω).W t) ∧
      ∀ i : Fin 1, Continuous (fun t => (X ω).V .right i.val t) := by
    filter_upwards [hfr] with ω hω
    exact ⟨hω.1.1, fun i => hω.1.2.1 _ _⟩
  exact ae_meet_evol (xR := (w1 x ρ).xR) (ρR := (w1 x ρ).ρR) hq hx hρ rfl rfl hE hc

/-- Stages with continuous drive whose first right force point meets the driver up to the
lifetime. -/
def meetSet : Set Stage :=
  {a | (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) ∧
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.V .right 0 t = a.W t}

theorem measurableSet_meetSet : MeasurableSet meetSet := by
  obtain ⟨mW, mV, mc⟩ := measurable_drive_obs
  obtain ⟨-, -, ml⟩ := N2_5.measurable_stage_obs
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀ with hD
  have hDc : D.Countable := hD₀c.insert 0
  have hDd : Dense D := hD₀d.mono (subset_insert _ _)
  have mg : ∀ d : ℝ≥0, Measurable (fun a : Stage => a.V .right 0 d - a.W d) := fun d =>
    ((measurable_pi_apply d).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply Side.right).comp mV))).sub ((measurable_pi_apply d).comp mW)
  have hmeas : MeasurableSet
      ({a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩
      ⋃ n : ℕ, ⋂ m : ℕ, ⋃ d ∈ D ∩ Iic (n : ℝ≥0),
        ({a : Stage | (d : ℝ≥0∞) ≤ a.life} ∩
          (fun a : Stage => a.V .right 0 d - a.W d) ⁻¹'
            Metric.ball (0 : ℝ) (1 / ((m : ℝ) + 1)))) := by
    refine (mc (measurableSet_singleton true)).inter (MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun m => MeasurableSet.biUnion (hDc.mono inter_subset_left)
        fun d _ => ?_)
    exact (ml measurableSet_Ici).inter ((mg d) Metric.isOpen_ball.measurableSet)
  convert hmeas using 1
  ext a
  constructor
  · rintro ⟨hc, t, ht, he⟩
    have hgc : Continuous (fun u => a.V .right 0 u - a.W u) := (hc.2 _ _).sub hc.1
    refine ⟨decide_eq_true hc, mem_iUnion.2 ⟨⌈t⌉₊, mem_iInter.2 fun m => ?_⟩⟩
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hgc t _ hm
    obtain ⟨d, hdD, hdt, hdist⟩ : ∃ d ∈ D, d ≤ t ∧ dist d t < δ := by
      rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h0 | h0
      · refine ⟨0, mem_insert _ _, (zero_le : (0 : ℝ≥0) ≤ t), ?_⟩
        rw [← h0, dist_self]
        exact hδ
      · set c : ℝ≥0 := (δ / 2).toNNReal with hc'
        have hc0 : 0 < c := Real.toNNReal_pos.2 (by linarith)
        obtain ⟨d, hdD, hd1, hd2⟩ := hDd.exists_between (tsub_lt_self h0 hc0)
        refine ⟨d, hdD, hd2.le, ?_⟩
        have h1 : (t : ℝ) ≤ ((t - c : ℝ≥0) : ℝ) + (c : ℝ) := by
          exact_mod_cast (le_tsub_add : t ≤ t - c + c)
        have h2 : ((t - c : ℝ≥0) : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have h3 : (d : ℝ) < t := by exact_mod_cast hd2
        have hcδ : (c : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
        rw [NNReal.dist_eq, abs_of_neg (by linarith)]
        linarith
    refine mem_biUnion ⟨hdD, hdt.trans (Nat.le_ceil t)⟩ ⟨(ENNReal.coe_le_coe.2 hdt).trans ht, ?_⟩
    have h4 : dist (a.V .right 0 d - a.W d) (a.V .right 0 t - a.W t) < 1 / ((m : ℝ) + 1) :=
      hball d hdist
    rw [he, sub_self] at h4
    exact h4
  · rintro ⟨h1, h2⟩
    have hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := of_decide_eq_true h1
    have hgc : Continuous (fun u => a.V .right 0 u - a.W u) := (hc.2 _ _).sub hc.1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    have hch : ∀ m : ℕ, ∃ d : ℝ≥0, d ∈ Icc 0 (n : ℝ≥0) ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} ∧
        dist (a.V .right 0 d - a.W d) 0 < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨d, ⟨-, hdn⟩, hdl, hdb⟩ := mem_iUnion₂.1 (mem_iInter.1 hn m)
      exact ⟨d, ⟨⟨(zero_le : (0 : ℝ≥0) ≤ d), hdn⟩, hdl⟩, hdb⟩
    choose f hfK hfd using hch
    have hK : IsCompact (Icc 0 (n : ℝ≥0) ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) :=
      isCompact_Icc.inter_right (isClosed_le ENNReal.continuous_coe continuous_const)
    obtain ⟨t, htK, φ, hφ, hlim⟩ := hK.tendsto_subseq hfK
    have hA : Tendsto (fun m => a.V .right 0 (f (φ m)) - a.W (f (φ m))) atTop
        (𝓝 (a.V .right 0 t - a.W t)) := (hgc.tendsto t).comp hlim
    have hB : Tendsto (fun m => a.V .right 0 (f (φ m)) - a.W (f (φ m))) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun m => dist_nonneg) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hfd (φ m)).le.trans ?_
      have hle : (m : ℝ) ≤ φ m := by exact_mod_cast hφ.id_le m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h0 : a.V .right 0 t - a.W t = 0 := tendsto_nhds_unique hA hB
    exact ⟨hc, t, htK.2, sub_eq_zero.1 h0⟩

/-- **A first contact under the stage law** when `ρ < q/2 - 2` (first part of conjunct 2). -/
theorem ae_contact (q ρ x : ℝ) (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q) :
    ∀ᵐ a ∂stageLaw q (.one .right x ρ), ∃ t, a.toDrive.contact .right 0 t := by
  rw [one_right]
  have hμ : IsStageLaw q (w1 x ρ) (stageLaw q (w1 x ρ)) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq (ordered_one hx.le))
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  have hXm : Measurable X := hR.1
  rw [← hmap]
  have h1 : ∀ᵐ a ∂(e.law.map X), a ∈ meetSet := by
    rw [ae_map_iff (p := fun a : Stage => a ∈ meetSet) hXm.aemeasurable measurableSet_meetSet]
    filter_upwards [ae_meet hq hx hρ hR, hR.2.2] with ω hω hfr
    exact ⟨⟨hfr.1.1, hfr.1.2.1⟩, hω⟩
  filter_upwards [h1] with a ha
  exact exists_contact ha.1.1 (ha.1.2 _ _) ha.2

end IGBlueprint.Lib.N2_4Meet
