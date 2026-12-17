import IGBlueprint.Lib.N1_1SIto

/-!
# Node 1.1, step 5b: the gap equation in physical time

"Itô and the inverse clock give the interior generator" (IG.tex 315-318), in the case without
zeros. Let `Y` be an `s`-clock process as in `martingale_sN_stopped`, with `σ > 0`, `x > 0`, and
physical time `T s = ∫₀ˢ (x e^Y)²` tending to `∞`. The inverse clock `τ` consists of stopping
times, and `B = N ∘ τ` (with `N` built from `−σ`) satisfies the Brownian clauses of `GapData` for
the filtration `𝓖_{τ t}`. Also
`x e^{Y(τ t)} = x − σ B t + ∫₀ᵗ b / (x e^{Y(τ v)}) dv`, with `b = m + σ²/2`
(`gap_of_sclock`). The drift is turned into physical time by the change of clock
`integral_clock_change_nn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N1_1

/-- A primitive of a continuous function is continuous. -/
theorem continuous_primitive0 {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun b => ∫ u in (0 : ℝ)..b, f u :=
  continuous_iff_continuousAt.2 fun b =>
    (hf.integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt

theorem continuous_physT {g : ℝ → ℝ} (hg : Continuous g) : Continuous (physT g) :=
  continuous_primitive0 (hg.pow 2)

theorem strictMono_physT {g : ℝ → ℝ} (hg : Continuous g) (hgp : ∀ u, 0 < g u) :
    StrictMono (physT g) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_physT hg u).deriv]
    exact pow_pos (hgp u) 2

/-- **Change of clock** with a clock inverse defined on `ℝ≥0`. -/
theorem integral_clock_change_nn {g : ℝ → ℝ} (hg : Continuous g) (hgp : ∀ u, 0 < g u) (c : ℝ)
    {τ : ℝ≥0 → ℝ≥0} (hτc : Continuous τ) (hτT : ∀ s : ℝ≥0, τ (physT g s).toNNReal = s)
    (a : ℝ≥0) :
    ∫ u in (0 : ℝ)..a, c * g u = ∫ v in (0 : ℝ)..physT g a, c / g (τ v.toNNReal) := by
  have hτ' : Continuous fun v : ℝ => (τ v.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp (hτc.comp continuous_real_toNNReal)
  have hG : Continuous fun v : ℝ => c / g (τ v.toNNReal) :=
    continuous_const.div (hg.comp hτ') fun v => (hgp _).ne'
  have key := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a) (f := physT g)
    (f' := fun u => g u ^ 2) (fun u _ => hasDerivAt_physT hg u) (hg.pow 2).continuousOn hG
  rw [physT_zero] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (NNReal.coe_nonneg a)] at hu
  have hu0 : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  have e : (τ (physT g u).toNNReal : ℝ) = u := by
    have := hτT u.toNNReal
    rw [hu0] at this
    rw [this, hu0]
  simp only [Function.comp, e]
  have := (hgp u).ne'
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : Filtration ℝ≥0 mΩ}

/-- A process whose stopped versions at times tending to `∞` are adapted is adapted. -/
theorem measurable_of_stopped {f : ℝ≥0 → Ω → ℝ} {R : ℕ → Ω → ℝ≥0}
    (hRt : ∀ ω, Tendsto (R · ω) atTop atTop)
    (hf : ∀ k s, Measurable[𝓖 s] (stoppedProcess f (fun ω => (R k ω : WithTop ℝ≥0)) s))
    (s : ℝ≥0) : Measurable[𝓖 s] (f s) := by
  refine @measurable_of_tendsto_metrizable Ω ℝ (𝓖 s) _ _ _ _ _ _
    (fun k => hf k s) (tendsto_pi_nhds.2 fun ω => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hRt ω).eventually (eventually_ge_atTop s)] with k hk
  rw [stoppedProcess_coe, min_eq_left hk]

theorem continuous_sGap {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) (x : ℝ) (ω : Ω) :
    Continuous (sGap Y x ω) :=
  continuous_const.mul (Real.continuous_exp.comp ((hc ω).comp continuous_real_toNNReal))

theorem sGap_pos {Y : ℝ≥0 → Ω → ℝ} {x : ℝ} (hx : 0 < x) (ω : Ω) (u : ℝ) : 0 < sGap Y x ω u :=
  mul_pos hx (Real.exp_pos _)

/-- **The gap equation from the `s`-clock.** -/
theorem gap_of_sclock {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓖 Y)
    (hc : ∀ ω, Continuous (Y · ω)) (h0 : ∀ ω, Y 0 ω = 0) {m σ x : ℝ} (hσ : 0 < σ)
    (hx : 0 < x) (hM : Martingale (fun s ω => Y s ω - m * s) 𝓖 P)
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓖 P)
    (hTt : ∀ ω, Tendsto (fun s => sTphys Y x s ω) atTop atTop) :
    ∃ (τ : ℝ≥0 → Ω → ℝ≥0) (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
      (hmono : ∀ ω, Monotone fun t => τ t ω) (B : ℝ≥0 → Ω → ℝ),
      (∀ t ω, sTphys Y x (τ t ω) ω = t) ∧ (∀ ω, Continuous fun t => τ t ω) ∧
      StronglyAdapted (tcFilt hτ hmono) B ∧ (∀ ω, Continuous fun t => B t ω) ∧
      (∀ ω, B 0 ω = 0) ∧ IsLocalMartingale B (tcFilt hτ hmono) P ∧
      IsLocalMartingale (fun t ω => B t ω ^ 2 - (t : ℝ)) (tcFilt hτ hmono) P ∧
      ∀ ω (t : ℝ≥0), x * Real.exp (Y (τ t ω) ω) = x - σ * B t ω +
        ∫ v in (0 : ℝ)..t, (m + σ ^ 2 / 2) / (x * Real.exp (Y (τ v.toNNReal ω) ω)) := by
  set N := sN Y m (-σ) x with hNdef
  set T := sTphys Y x with hTdef
  have hQ' : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - (-σ) ^ 2 * s) 𝓖 P := by
    rw [neg_sq]
    exact hQ
  have hσ' : -σ ≠ 0 := neg_ne_zero.2 hσ.ne'
  set R : ℕ → Ω → ℝ≥0 := fun k => exitT Y (k : ℝ≥0) with hRdef
  have hS := fun k : ℕ => martingale_sN_stopped hY hc h0 hσ' x hM hQ' (k : ℝ≥0)
  have hR : ∀ k, IsStoppingTime 𝓖 (fun ω => (R k ω : WithTop ℝ≥0)) := fun k =>
    isStoppingTime_exitT (fun s => (hY s).measurable) hc (k : ℝ≥0)
  have hRm : ∀ ω, Monotone (R · ω) := fun ω => (exitT_mono Y ω).comp Nat.mono_cast
  have hRt : ∀ ω, Tendsto (R · ω) atTop atTop := fun ω => tendsto_exitT hc ω
  have hg : ∀ ω, Continuous (sGap Y x ω) := continuous_sGap hc x
  have hgp : ∀ ω u, 0 < sGap Y x ω u := sGap_pos hx
  -- `N` and `T` are adapted, continuous, from `0`
  have hNm : ∀ s, Measurable[𝓖 s] (N s) := measurable_of_stopped hRt
    (fun k s => ((hS k).1.stronglyAdapted s).measurable)
  have hTm' : ∀ s, Measurable[𝓖 s] fun ω => (T s ω : ℝ) := by
    refine measurable_of_stopped (f := fun s ω => (T s ω : ℝ)) hRt fun k s => ?_
    have e : stoppedProcess (fun s ω => (T s ω : ℝ)) (fun ω => (R k ω : WithTop ℝ≥0)) s =
        fun ω => stoppedProcess N (fun ω => (R k ω : WithTop ℝ≥0)) s ω ^ 2 -
          stoppedProcess (fun s ω => N s ω ^ 2 - (T s ω : ℝ))
            (fun ω => (R k ω : WithTop ℝ≥0)) s ω := by
      funext ω
      simp only [stoppedProcess_coe]
      ring
    rw [e]
    exact (((hS k).1.stronglyAdapted s).measurable.pow_const 2).sub
      ((hS k).2.stronglyAdapted s).measurable
  have hTm : ∀ s, Measurable[𝓖 s] (T s) := fun s =>
    measurable_coe_nnreal_real_iff.1 (hTm' s)
  have hNc : ∀ ω, Continuous (N · ω) := fun ω => by
    simp only [hNdef, sN]
    refine Continuous.div_const (((continuous_const.mul (Real.continuous_exp.comp (hc ω))).sub
      continuous_const).sub ((continuous_primitive0 (continuous_const.mul (hg ω))).comp
        NNReal.continuous_coe)) _
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω => by simp [hNdef, sN, h0]
  have hTsm : ∀ ω, StrictMono (T · ω) := fun ω s s' hss' => by
    simp only [hTdef, sTphys]
    have h1 := strictMono_physT (hg ω) (hgp ω) (NNReal.coe_lt_coe.2 hss')
    have h2 := physT_nonneg (sGap Y x ω) s.2
    exact (Real.toNNReal_lt_toNNReal_iff (h2.trans_lt h1)).2 h1
  have hTc : ∀ ω, Continuous (T · ω) := fun ω =>
    continuous_real_toNNReal.comp ((continuous_physT (hg ω)).comp NNReal.continuous_coe)
  have hT0 : ∀ ω, T 0 ω = 0 := fun ω => by simp [hTdef, sTphys, physT_zero]
  obtain ⟨τ, hτ, hmono, hTτ, hτc, hBa, hBc, hB0, hBl, hB2⟩ :=
    brownian_of_timeChange (P := P) (fun s => (hNm s).stronglyMeasurable) hNc hN0 hTm hTsm hTc
      hT0 hTt hR hRm hRt (fun k => (hS k).1) (fun k => (hS k).2)
  refine ⟨τ, hτ, hmono, tcProc N τ, hTτ, hτc, hBa, hBc, hB0, hBl, hB2, fun ω t => ?_⟩
  -- the inverse clock inverts `T`
  have hτT : ∀ s : ℝ≥0, τ (physT (sGap Y x ω) s).toNNReal ω = s := fun s =>
    (hTsm ω).injective (hTτ (T s ω) ω)
  have hphys : physT (sGap Y x ω) (τ t ω) = t := by
    have h := congrArg NNReal.toReal (hTτ t ω)
    simp only [hTdef, sTphys] at h
    rw [Real.coe_toNNReal _ (physT_nonneg _ (NNReal.coe_nonneg (τ t ω)))] at h
    exact h
  have hcl := integral_clock_change_nn (hg ω) (hgp ω) (m + σ ^ 2 / 2) (τ := (τ · ω)) (hτc ω)
    hτT (τ t ω)
  rw [hphys] at hcl
  have hN : x * Real.exp (Y (τ t ω) ω) = x - σ * N (τ t ω) ω +
      ∫ u in (0 : ℝ)..(τ t ω : ℝ), (m + σ ^ 2 / 2) * sGap Y x ω u := by
    simp only [hNdef, sN, neg_sq]
    field_simp
    ring
  rw [hN, hcl]
  simp only [tcProc, sGap, Real.toNNReal_coe]

end IGBlueprint.Lib.N1_1
