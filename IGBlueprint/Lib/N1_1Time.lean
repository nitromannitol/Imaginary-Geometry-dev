import IGBlueprint.Lib.MathlibAll
import BrownianMotion.StochasticIntegral.LocalMartingale

/-!
# Node 1.1, step 5: time change of a martingale

"Itô and the inverse clock give the interior generator" (IG.tex 315-318). The inverse clock is a
nondecreasing family of stopping times. If `N` is a right-continuous martingale for `𝓖` and
`τ t` are `𝓖`-stopping times, nondecreasing in `t` and each bounded by a constant, then
`t ↦ N (τ t)` is a martingale for the filtration of the stopped σ-algebras `𝓖_{τ t}`
(`martingale_timeChange`). This is optional sampling (`stoppedValue_min_ae_eq_condExp'`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}

/-- The filtration of the stopped σ-algebras along a nondecreasing family of stopping times. -/
def tcFilt {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone fun t => τ t ω) : Filtration ℝ≥0 mΩ where
  seq t := (hτ t).measurableSpace
  mono' s t hst := (hτ s).measurableSpace_mono (hτ t) fun ω => by
    exact WithTop.coe_le_coe.2 (hmono ω hst)
  le' t := (hτ t).measurableSpace_le

/-- The martingale sampled at the stopping times. -/
def tcProc (N : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0 → Ω → ℝ≥0) : ℝ≥0 → Ω → ℝ := fun t ω => N (τ t ω) ω

theorem tcProc_eq (N : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) :
    tcProc N τ t = stoppedValue N (fun ω => (τ t ω : WithTop ℝ≥0)) := by
  funext ω
  simp only [tcProc, stoppedValue]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- **Time change of a martingale by bounded stopping times.** -/
theorem martingale_timeChange [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓖 P)
    (hRC : ∀ ω, IsRightContinuous (N · ω)) {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone fun t => τ t ω) (hbdd : ∀ t, ∃ K : ℝ≥0, ∀ ω, τ t ω ≤ K) :
    Martingale (tcProc N τ) (tcFilt hτ hmono) P := by
  have hprog : IsStronglyProgressive 𝓖 N :=
    hN.stronglyAdapted.isStronglyProgressive_of_rightContinuous hRC
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · rw [tcProc_eq]
    exact (measurable_stoppedValue hprog (hτ t)).stronglyMeasurable
  · obtain ⟨K, hK⟩ := hbdd t
    have hle : ∀ ω, (τ t ω : WithTop ℝ≥0) ≤ (K : WithTop ℝ≥0) := fun ω => by
      exact_mod_cast hK ω
    have h := hN.stoppedValue_min_ae_eq_condExp' hRC (hτ t) (hτ s) hle
    have hmin : (fun ω => min (τ t ω : WithTop ℝ≥0) (τ s ω)) =
        fun ω => (τ s ω : WithTop ℝ≥0) := by
      funext ω
      exact min_eq_right (by exact_mod_cast hmono ω hst)
    rw [hmin] at h
    show P[tcProc N τ t|(hτ s).measurableSpace] =ᵐ[P] tcProc N τ s
    rw [tcProc_eq, tcProc_eq]
    exact h.symm

/-- **Time change capped at a level.** For any nondecreasing family of stopping times `τ t`
(not necessarily bounded) and a level `n`, `t ↦ N (min (τ t) n)` is a martingale for the
filtration of the stopped σ-algebras `𝓖_{τ t}` (not only `𝓖_{τ t ∧ n}`). -/
theorem martingale_timeChange_min [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓖 P) (hRC : ∀ ω, IsRightContinuous (N · ω)) {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone fun t => τ t ω) (n : ℝ≥0) :
    Martingale (tcProc N fun t ω => min (τ t ω) n) (tcFilt hτ hmono) P := by
  have hprog : IsStronglyProgressive 𝓖 N :=
    hN.stronglyAdapted.isStronglyProgressive_of_rightContinuous hRC
  have hτn : ∀ t, IsStoppingTime 𝓖 (fun ω => ((min (τ t ω) n : ℝ≥0) : WithTop ℝ≥0)) := by
    intro t
    have := (hτ t).min_const n
    convert this using 2 with ω
    exact WithTop.coe_min _ _
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · rw [tcProc_eq]
    have hm := measurable_stoppedValue hprog (hτn t)
    have hle : (hτn t).measurableSpace ≤ (hτ t).measurableSpace :=
      (hτn t).measurableSpace_mono (hτ t) fun ω => WithTop.coe_le_coe.2 (min_le_left _ _)
    exact (hm.mono hle le_rfl).stronglyMeasurable
  · have hle : ∀ ω, ((min (τ t ω) n : ℝ≥0) : WithTop ℝ≥0) ≤ (n : WithTop ℝ≥0) := fun ω =>
      WithTop.coe_le_coe.2 (min_le_right _ _)
    have h := hN.stoppedValue_min_ae_eq_condExp' hRC (hτn t) (hτ s) hle
    have hmin : (fun ω => min ((min (τ t ω) n : ℝ≥0) : WithTop ℝ≥0) (τ s ω)) =
        fun ω => ((min (τ s ω) n : ℝ≥0) : WithTop ℝ≥0) := by
      funext ω
      rw [← WithTop.coe_min]
      congr 1
      have := hmono ω hst
      simp only at this
      rw [min_right_comm, min_eq_right this]
    rw [hmin] at h
    show P[tcProc N (fun t ω => min (τ t ω) n) t|(hτ s).measurableSpace] =ᵐ[P]
      tcProc N (fun t ω => min (τ t ω) n) s
    rw [tcProc_eq, tcProc_eq]
    exact h.symm

/-! ### Localization through the forward clock -/

/-- `τ` is a continuous strictly increasing clock from `0`, inverted by the forward clock `T`. -/
structure ClockInv (τ T : ℝ≥0 → Ω → ℝ≥0) : Prop where
  smono : ∀ ω, StrictMono fun t => τ t ω
  cont : ∀ ω, Continuous fun t => τ t ω
  zero : ∀ ω, τ 0 ω = 0
  inv : ∀ r ω, τ (T r ω) ω = r

namespace ClockInv

variable {τ T : ℝ≥0 → Ω → ℝ≥0}

theorem le_T_iff (h : ClockInv τ T) (r t : ℝ≥0) (ω : Ω) : t ≤ T r ω ↔ τ t ω ≤ r :=
  calc t ≤ T r ω ↔ τ t ω ≤ τ (T r ω) ω := ((h.smono ω).le_iff_le).symm
    _ ↔ τ t ω ≤ r := by rw [h.inv]

theorem T_le_iff (h : ClockInv τ T) (r t : ℝ≥0) (ω : Ω) : T r ω ≤ t ↔ r ≤ τ t ω :=
  calc T r ω ≤ t ↔ τ (T r ω) ω ≤ τ t ω := ((h.smono ω).le_iff_le).symm
    _ ↔ r ≤ τ t ω := by rw [h.inv]

theorem T_mono (h : ClockInv τ T) (ω : Ω) : Monotone fun r => T r ω := fun r r' hrr' => by
  simp only
  rw [h.le_T_iff, h.inv]
  exact hrr'

theorem tendsto_T (h : ClockInv τ T) (ω : Ω) : Tendsto (fun r => T r ω) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  filter_upwards [eventually_ge_atTop (τ C ω)] with r hr
  rw [h.le_T_iff]
  exact hr

theorem T_zero (h : ClockInv τ T) (ω : Ω) : T 0 ω = 0 := by
  have := h.T_le_iff 0 0 ω
  exact le_antisymm (this.2 (by simp)) (by simp)

theorem tau_min (h : ClockInv τ T) (t r : ℝ≥0) (ω : Ω) :
    τ (min t (T r ω)) ω = min (τ t ω) r := by
  rw [(h.smono ω).monotone.map_min, h.inv]

end ClockInv

/-! ### The inverse clock -/

/-- A continuous clock from `0` that tends to infinity is onto. -/
theorem surjective_of_clock {T : ℝ≥0 → ℝ≥0} (hc : Continuous T) (h0 : T 0 = 0)
    (ht : Tendsto T atTop atTop) : Function.Surjective T := by
  intro t
  obtain ⟨S, hS⟩ := eventually_atTop.1 (tendsto_atTop.1 ht t)
  have hsub := intermediate_value_Icc (show (0 : ℝ≥0) ≤ S by simp) hc.continuousOn
  obtain ⟨s, -, hs⟩ := hsub ⟨by rw [h0]; simp, hS S le_rfl⟩
  exact ⟨s, hs⟩

/-- The inverse of a strictly increasing onto clock, as an order isomorphism. -/
def clockIso {T : ℝ≥0 → ℝ≥0} (hm : StrictMono T) (hs : Function.Surjective T) : ℝ≥0 ≃o ℝ≥0 :=
  hm.orderIsoOfSurjective T hs

/-- The inverse clock of a process of clocks. -/
def invClock (T : ℝ≥0 → Ω → ℝ≥0) (hm : ∀ ω, StrictMono (T · ω))
    (hs : ∀ ω, Function.Surjective (T · ω)) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (clockIso (hm ω) (hs ω)).symm t

theorem invClock_le_iff {T : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ ω, StrictMono (T · ω))
    (hs : ∀ ω, Function.Surjective (T · ω)) (t s : ℝ≥0) (ω : Ω) :
    invClock T hm hs t ω ≤ s ↔ t ≤ T s ω :=
  (clockIso (hm ω) (hs ω)).symm_apply_le

/-- **The inverse clock inverts the clock.** -/
theorem clockInv_invClock {T : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ ω, StrictMono (T · ω))
    (hs : ∀ ω, Function.Surjective (T · ω)) (h0 : ∀ ω, T 0 ω = 0) :
    ClockInv (invClock T hm hs) T where
  smono ω := (clockIso (hm ω) (hs ω)).symm.strictMono
  cont ω := (clockIso (hm ω) (hs ω)).symm.continuous
  zero ω := by
    show (clockIso (hm ω) (hs ω)).symm 0 = 0
    rw [OrderIso.symm_apply_eq]
    exact (h0 ω).symm
  inv r ω := (clockIso (hm ω) (hs ω)).symm_apply_apply r

/-- **The inverse clock of an adapted clock consists of stopping times.** -/
theorem isStoppingTime_invClock {T : ℝ≥0 → Ω → ℝ≥0} (hT : ∀ s, Measurable[𝓖 s] (T s))
    (hm : ∀ ω, StrictMono (T · ω)) (hs : ∀ ω, Function.Surjective (T · ω)) (t : ℝ≥0) :
    IsStoppingTime 𝓖 (fun ω => (invClock T hm hs t ω : WithTop ℝ≥0)) := by
  intro s
  have hset : {ω | (invClock T hm hs t ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      {ω | t ≤ T s ω} := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe]
    exact invClock_le_iff hm hs t s ω
  rw [hset]
  exact measurableSet_le measurable_const (hT s)

/-- The localizing times in the forward clock: `T (min k (R k))`. -/
def locT (T : ℝ≥0 → Ω → ℝ≥0) (R : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  (T (min (k : ℝ≥0) (R k ω)) ω : ℝ≥0)

/-- **Time change of a local martingale.** Let `N` be continuous with `N 0 = 0`, and let the
processes `N` stopped at the `𝓖`-stopping times `R k` be martingales, with `R k` nondecreasing in
`k` and tending to infinity. Let `τ t` be `𝓖`-stopping times forming a continuous strictly
increasing clock from `0` with inverse `T`. Then `t ↦ N (τ t)` is a local martingale for the
filtration `𝓖_{τ t}`. Its localizing times are `T (min k (R k))`. -/
theorem isLocalMartingale_timeChange [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ ω, Continuous (N · ω)) (hN0 : ∀ ω, N 0 ω = 0) {R : ℕ → Ω → ℝ≥0}
    (hR : ∀ k, IsStoppingTime 𝓖 (fun ω => (R k ω : WithTop ℝ≥0)))
    (hRm : ∀ ω, Monotone (R · ω)) (hRt : ∀ ω, Tendsto (R · ω) atTop atTop)
    (hNR : ∀ k, Martingale (stoppedProcess N fun ω => (R k ω : WithTop ℝ≥0)) 𝓖 P)
    {τ T : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
    (hC : ClockInv τ T) :
    IsLocalMartingale (tcProc N τ) (tcFilt hτ fun ω => (hC.smono ω).monotone) P := by
  set 𝓕 := tcFilt hτ fun ω => (hC.smono ω).monotone with h𝓕
  -- the stopped `N` along `R k`
  set M : ℕ → ℝ≥0 → Ω → ℝ := fun k => stoppedProcess N fun ω => (R k ω : WithTop ℝ≥0)
  have hM : ∀ k s ω, M k s ω = N (min s (R k ω)) ω := fun k s ω => by
    show N (min (s : WithTop ℝ≥0) (R k ω)).untopA ω = _
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hMc : ∀ k ω, Continuous (M k · ω) := fun k ω => by
    simp_rw [hM]
    exact (hNc ω).comp (continuous_id.min continuous_const)
  have hmin : ∀ k : ℕ, IsStoppingTime 𝓖 (fun ω => ((min (k : ℝ≥0) (R k ω) : ℝ≥0) : WithTop ℝ≥0)) := by
    intro k
    have := (isStoppingTime_const 𝓖 (k : ℝ≥0)).min (hR k)
    convert this using 2 with ω
    exact WithTop.coe_min _ _
  refine ⟨locT T R, ⟨⟨fun k => ?_, ?_⟩, ?_⟩, fun k => ?_⟩
  · -- stopping times
    intro t
    have hset : {ω | locT T R k ω ≤ (t : WithTop ℝ≥0)} =
        {ω | ((min (k : ℝ≥0) (R k ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (τ t ω : WithTop ℝ≥0)} := by
      ext ω
      simp only [locT, mem_setOf_eq, WithTop.coe_le_coe]
      exact hC.T_le_iff _ _ ω
    rw [hset]
    exact (hmin k).measurableSet_stopping_time_le (hτ t)
  · -- tends to infinity
    refine ae_of_all _ fun ω => ?_
    have h1 : Tendsto (fun k : ℕ => min (k : ℝ≥0) (R k ω)) atTop atTop := by
      rw [tendsto_atTop]
      intro C
      filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop C,
        tendsto_atTop.1 (hRt ω) C] with k h1 h2
      exact le_min h1 h2
    exact WithTop.tendsto_coe_atTop.comp ((hC.tendsto_T ω).comp h1)
  · -- nondecreasing
    refine ae_of_all _ fun ω k l hkl => ?_
    simp only [locT, WithTop.coe_le_coe]
    exact hC.T_mono ω (min_le_min (by exact_mod_cast hkl) (hRm ω hkl))
  · -- the stopped process is the capped time change of `M k`
    have heq : stoppedProcess (fun i => {ω | ⊥ < locT T R k ω}.indicator (tcProc N τ i))
        (locT T R k) = tcProc (M k) fun t ω => min (τ t ω) k := by
      funext t ω
      simp only [stoppedProcess, locT, tcProc]
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, hM]
      have hτm : min (min (τ t ω) (k : ℝ≥0)) (R k ω) = τ (min t (T (min (k : ℝ≥0) (R k ω)) ω)) ω := by
        rw [hC.tau_min, min_assoc]
      rw [hτm]
      by_cases hpos : (⊥ : WithTop ℝ≥0) < ((T (min (k : ℝ≥0) (R k ω)) ω : ℝ≥0) : WithTop ℝ≥0)
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < ((T (min (k : ℝ≥0) (R k ω)) ω : ℝ≥0) :
          WithTop ℝ≥0)} from hpos)]
        rfl
      · rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < ((T (min (k : ℝ≥0) (R k ω)) ω : ℝ≥0) :
          WithTop ℝ≥0)} from hpos)]
        have h0 : T (min (k : ℝ≥0) (R k ω)) ω = 0 := by
          rw [not_lt, le_bot_iff] at hpos
          exact_mod_cast hpos
        rw [h0, min_eq_right (by simp), hC.zero, hN0]
    rw [heq]
    refine ⟨martingale_timeChange_min (hNR k) (fun ω => (hMc k ω).isRightContinuous) hτ
      (fun ω => (hC.smono ω).monotone) k, fun ω => ?_⟩
    exact Continuous.isCadlag ((hMc k ω).comp ((hC.cont ω).min continuous_const))

/-- **The Brownian clauses in the physical clock.** Let `T` be an adapted physical clock
(continuous, strictly increasing, from `0`, unbounded) and `N` a continuous adapted process from
`0` such that `N` and `N² − T`, stopped at the localizing times `R k`, are martingales. Then in the
inverse clock `τ`, with the filtration `𝓖_{τ t}`, `B = N ∘ τ` is adapted and continuous, and `B`
and `B² − t` are local martingales. -/
theorem brownian_of_timeChange [IsFiniteMeasure P] {N : ℝ≥0 → Ω → ℝ}
    (hNa : StronglyAdapted 𝓖 N) (hNc : ∀ ω, Continuous (N · ω)) (hN0 : ∀ ω, N 0 ω = 0)
    {T : ℝ≥0 → Ω → ℝ≥0} (hT : ∀ s, Measurable[𝓖 s] (T s)) (hTm : ∀ ω, StrictMono (T · ω))
    (hTc : ∀ ω, Continuous (T · ω)) (hT0 : ∀ ω, T 0 ω = 0)
    (hTt : ∀ ω, Tendsto (T · ω) atTop atTop) {R : ℕ → Ω → ℝ≥0}
    (hR : ∀ k, IsStoppingTime 𝓖 (fun ω => (R k ω : WithTop ℝ≥0)))
    (hRm : ∀ ω, Monotone (R · ω)) (hRt : ∀ ω, Tendsto (R · ω) atTop atTop)
    (hNR : ∀ k, Martingale (stoppedProcess N fun ω => (R k ω : WithTop ℝ≥0)) 𝓖 P)
    (hQR : ∀ k, Martingale (stoppedProcess (fun s ω => N s ω ^ 2 - (T s ω : ℝ))
      fun ω => (R k ω : WithTop ℝ≥0)) 𝓖 P) :
    ∃ (τ : ℝ≥0 → Ω → ℝ≥0) (hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)))
      (hmono : ∀ ω, Monotone fun t => τ t ω),
      (∀ t ω, T (τ t ω) ω = t) ∧ (∀ ω, Continuous fun t => τ t ω) ∧
      StronglyAdapted (tcFilt hτ hmono) (tcProc N τ) ∧
      (∀ ω, Continuous fun t => tcProc N τ t ω) ∧ (∀ ω, tcProc N τ 0 ω = 0) ∧
      IsLocalMartingale (tcProc N τ) (tcFilt hτ hmono) P ∧
      IsLocalMartingale (fun t ω => tcProc N τ t ω ^ 2 - (t : ℝ)) (tcFilt hτ hmono) P := by
  have hs : ∀ ω, Function.Surjective (T · ω) := fun ω =>
    surjective_of_clock (hTc ω) (hT0 ω) (hTt ω)
  set τ := invClock T hTm hs with hτdef
  have hC : ClockInv τ T := clockInv_invClock hTm hs hT0
  have hτ : ∀ t, IsStoppingTime 𝓖 (fun ω => (τ t ω : WithTop ℝ≥0)) :=
    isStoppingTime_invClock hT hTm hs
  have hTτ : ∀ t ω, T (τ t ω) ω = t := fun t ω =>
    (clockIso (hTm ω) (hs ω)).apply_symm_apply t
  -- the second process
  set Q : ℝ≥0 → Ω → ℝ := fun s ω => N s ω ^ 2 - (T s ω : ℝ)
  have hQc : ∀ ω, Continuous (Q · ω) := fun ω =>
    ((hNc ω).pow 2).sub (NNReal.continuous_coe.comp (hTc ω))
  have hQ0 : ∀ ω, Q 0 ω = 0 := fun ω => by simp [Q, hN0, hT0]
  have hQτ : (fun t ω => tcProc N τ t ω ^ 2 - (t : ℝ)) = tcProc Q τ := by
    funext t ω
    simp only [tcProc, Q, hTτ]
  have hprog : IsStronglyProgressive 𝓖 N :=
    hNa.isStronglyProgressive_of_rightContinuous fun ω => (hNc ω).isRightContinuous
  refine ⟨τ, hτ, fun ω => (hC.smono ω).monotone, hTτ, hC.cont, fun t => ?_, fun ω => ?_,
    fun ω => ?_, isLocalMartingale_timeChange hNc hN0 hR hRm hRt hNR hτ hC, ?_⟩
  · rw [tcProc_eq]
    exact (measurable_stoppedValue hprog (hτ t)).stronglyMeasurable
  · exact (hNc ω).comp (hC.cont ω)
  · simp only [tcProc, hC.zero, hN0]
  · rw [hQτ]
    exact isLocalMartingale_timeChange hQc hQ0 hR hRm hRt hQR hτ hC

end IGBlueprint.Lib.N1_1
