import IGBlueprint.Lib.SemimartComp
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import MathFin.Probability.Brownian.ExitTime

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Stopping Itô data at a bounded stopping time

`ItoData.stopE`: if `τ` is a finite stopping time, the process `X_{· ∧ τ}` carries the stopped
data `(M_{· ∧ τ}, b 1_{u ≤ τ}, a 1_{u ≤ τ})`. The martingale and bracket properties come from
the continuous-time optional stopping theorem of Leo's library
(`InteractingSLE.Martingale.stoppedProcess_of_rightContinuous`); adaptedness from progressive
measurability of continuous adapted processes.

`hitTime g X T`: the first time `g(X)` reaches `1`, capped at `T`, for a continuous `g`. It is a
stopping time (`isStoppingTime_hitTime`, through MathFin's `exitTime`). Taking `g` with
`{g ≥ 1}` the complement of a chart gives the exit time from the chart. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A stopped process at a finite time. -/
theorem stoppedProcess_coe {β : Type*} (f : ℝ≥0 → Ω → β) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess f (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) t ω = f (min t (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- A continuous martingale stopped at a finite stopping time is a martingale. -/
theorem martingale_stopE {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P)
    (hc : ∀ ω, Continuous fun t => f t ω) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) :
    Martingale (fun t ω => f (min t (τ ω)) ω) 𝓕 P := by
  have := InteractingSLE.Martingale.stoppedProcess_of_rightContinuous hf
    (fun ω t => (hc ω).continuousWithinAt) hτ
  rwa [show stoppedProcess f (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) =
    fun t ω => f (min t (τ ω)) ω from funext fun t => funext fun ω => stoppedProcess_coe f τ t ω]
    at this

/-- A continuous adapted process stopped at a finite stopping time is adapted. -/
theorem stronglyAdapted_stop {f : ℝ≥0 → Ω → ℝ} (hf : StronglyAdapted 𝓕 f)
    (hc : ∀ ω, Continuous fun t => f t ω) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) :
    StronglyAdapted 𝓕 (fun t ω => f (min t (τ ω)) ω) := by
  have := (InteractingSLE.isStronglyProgressive_of_rightContinuous hf
    (fun ω t => (hc ω).continuousWithinAt)).stronglyAdapted_stoppedProcess hτ
  rwa [show stoppedProcess f (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) =
    fun t ω => f (min t (τ ω)) ω from funext fun t => funext fun ω => stoppedProcess_coe f τ t ω]
    at this

namespace ItoData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}

theorem continuous_AbE (h : ItoData P 𝓕 X M b a K) (i j : ι) (ω : Ω) :
    Continuous fun t : ℝ≥0 => Ab a i j t ω :=
  (intervalIntegral.continuous_primitive
    (fun p q => intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) p q)
      0).comp NNReal.continuous_coe

/-- **Stopping.** The process stopped at a finite stopping time carries the stopped Itô data. -/
theorem stopE (h : ItoData P 𝓕 X M b a K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) :
    ItoData P 𝓕 (fun t ω => X (min t (τ ω)) ω) (fun i t ω => M i (min t (τ ω)) ω)
      (fun i u ω => trunc (τ ω) (fun v => b i v ω) u)
      (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u) K where
  K_nonneg := h.K_nonneg
  mart i := martingale_stopE (h.mart i) (h.cont i) hτ
  bdd i t ω := h.bdd i _ ω
  cont i ω := (h.cont i ω).comp (continuous_id.min continuous_const)
  bracket i j := by
    have heq : ∀ t ω, Ab (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u) i j t ω =
        Ab a i j (min t (τ ω)) ω := fun t ω => by
      unfold Ab
      exact integral_trunc (τ ω) (h.a_meas i j ω) h.K_nonneg (fun u => h.a_bdd i j u ω) t
    simp only [heq]
    exact martingale_stopE (h.bracket i j)
      (fun ω => (((h.cont i ω).mul (h.cont j ω)).sub (h.continuous_AbE i j ω))) hτ
  a_bdd i j u ω := abs_trunc_le (τ ω) h.K_nonneg (fun v => h.a_bdd i j v ω) u
  a_nonneg i u ω := by
    show 0 ≤ trunc (τ ω) _ u
    unfold trunc; split_ifs
    · exact h.a_nonneg i u ω
    · exact le_rfl
  a_meas i j ω := measurable_trunc (τ ω) (h.a_meas i j ω)
  b_bdd i u ω := abs_trunc_le (τ ω) h.K_nonneg (fun v => h.b_bdd i v ω) u
  b_meas i ω := measurable_trunc (τ ω) (h.b_meas i ω)
  eq t ω := by
    rw [h.eq (min t (τ ω)) ω]
    congr 1
    funext i
    unfold Dv
    rw [integral_trunc (τ ω) (h.b_meas i ω) h.K_nonneg (fun u => h.b_bdd i u ω) t]
  adapted t := by
    have hco : ∀ i, StronglyMeasurable[𝓕 t] fun ω => X (min t (τ ω)) ω i := fun i =>
      stronglyAdapted_stop (f := fun s ω => X s ω i)
        (fun s => (continuous_apply i).comp_stronglyMeasurable (h.adapted s))
        (fun ω => (continuous_apply i).comp (h.continuous_X ω)) hτ t
    have hm : Measurable[𝓕 t] fun ω => X (min t (τ ω)) ω :=
      @measurable_pi_lambda Ω ι (fun _ => ℝ) (𝓕 t) _ _ fun i => (hco i).measurable
    exact hm.stronglyMeasurable

/-- **Smooth images of a stopped process.** -/
theorem comp_stop (h : ItoData P 𝓕 X M b a K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) {T : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T)
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k, ContDiff ℝ 3 (F k)) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ k x, |F k x| ≤ C)
    (hD1 : ∀ k x, ‖fderiv ℝ (F k) x‖ ≤ C) (hD2 : ∀ k x, ‖fderiv ℝ (fderiv ℝ (F k)) x‖ ≤ C)
    (hLip : ∀ k x y, ‖iteratedFDeriv ℝ 2 (F k) x - iteratedFDeriv ℝ 2 (F k) y‖ ≤ C * ‖x - y‖) :
    ∃ K', ItoData P 𝓕 (fun t ω k => F k (X (min t (τ ω)) ω))
      (fun k => itoProc (F k) (fun t ω => X (min t (τ ω)) ω)
        (fun i u ω => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u))
      (fun k u ω => itoGen (F k) (X (min u.toNNReal (τ ω)) ω)
        (fun i => trunc (τ ω) (fun v => b i v ω) u) (fun i j => trunc (τ ω) (fun v => a i j v ω) u))
      (fun k l u ω => brGen (F k) (F l) (X (min u.toNNReal (τ ω)) ω)
        (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) K' :=
  (h.stopE hτ).comp (T := T)
    (fun i u ω hu => if_neg (not_le.2 ((NNReal.coe_le_coe.2 (hτT ω)).trans_lt hu)))
    (fun i j u ω hu => if_neg (not_le.2 ((NNReal.coe_le_coe.2 (hτT ω)).trans_lt hu)))
    (fun u ω v => psd_trunc hpsd (τ ω) u ω v) hF hC hF0 hD1 hD2 hLip

end ItoData

/-! ### Hitting times of closed sets, capped -/

/-- The first time the real process `Y` reaches `|Y| ≥ 1`, capped at `T`. -/
def hitTime (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (MathFin.exitTime Y 1 ω) (T : WithTop ℝ≥0)).untopA

theorem coe_hitTime (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ((hitTime Y T ω : ℝ≥0) : WithTop ℝ≥0) = min (MathFin.exitTime Y 1 ω) (T : WithTop ℝ≥0) := by
  unfold hitTime
  have hne : min (MathFin.exitTime Y 1 ω) (T : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]

theorem hitTime_le (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : hitTime Y T ω ≤ T := by
  have := coe_hitTime Y T ω
  exact WithTop.coe_le_coe.1 (this ▸ min_le_right _ _)

/-- The capped hitting time of a continuous adapted process is a stopping time. -/
theorem isStoppingTime_hitTime {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable[𝓕 t] (Y t))
    (hc : ∀ ω, Continuous fun t => Y t ω) (T : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => ((hitTime Y T ω : ℝ≥0) : WithTop ℝ≥0)) := by
  simp only [coe_hitTime]
  exact (MathFin.isStoppingTime_exitTime_of_measurable hY hc 1).min
    (isStoppingTime_const 𝓕 T)

/-- Before the hitting time, `|Y| < 1`. -/
theorem abs_lt_of_lt_hitTime {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => Y t ω)
    {T : ℝ≥0} {ω : Ω} {t : ℝ≥0} (ht : t < hitTime Y T ω) : |Y t ω| < 1 := by
  by_contra hle
  push Not at hle
  have h1 : MathFin.exitTime Y 1 ω ≤ (t : WithTop ℝ≥0) :=
    (MathFin.exitTime_le_iff hc 1 t ω).2 ⟨t, ⟨bot_le, le_rfl⟩, by exact_mod_cast hle⟩
  have h2 : ((hitTime Y T ω : ℝ≥0) : WithTop ℝ≥0) ≤ t := by
    rw [coe_hitTime]; exact (min_le_left _ _).trans h1
  exact absurd (WithTop.coe_le_coe.1 h2) (not_le.2 ht)

end IGBlueprint.Lib.Semimart
