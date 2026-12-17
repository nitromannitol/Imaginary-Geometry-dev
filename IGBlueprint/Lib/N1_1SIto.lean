import IGBlueprint.Lib.SemimartBrD
import IGBlueprint.Lib.N1_1ItoCpt
import IGBlueprint.Lib.N1_1Exit
import IGBlueprint.Lib.N1_1Clock
import IGBlueprint.Lib.N1_1Time

/-!
# Node 1.1, step 5a: Itô in the `s`-clock

"Itô and the inverse clock give the interior generator `Lf = ½σ²f'' + b f'/x`, `b = m + ½σ²`"
(IG.tex 315-318). In the `s`-clock, let `Y` be continuous and adapted with `Y 0 = 0`, such that
`Y − m s` and `(Y − m s)² − σ² s` are martingales. Put `X̃ = x eʸ`,
`N = (X̃ − x − ∫₀ˢ b X̃)/σ` (`sN`) and `T = ∫₀ˢ X̃²` (`sTphys`). Then `N` and `N² − T`, stopped at the
exit times `exitT Y k`, are martingales (`martingale_sN_stopped`): these are the hypotheses
`hNR`, `hQR` of `brownian_of_timeChange`.

The proof applies `Semimart.ItoData` on `Fin 1 → ℝ` to the stopped `Y` (`itoData_stopped`), with
drift `m 1_{u ≤ R}` and bracket density `σ² 1_{u ≤ R}`, and the test function `ψ · x e^{v 0}`
where `ψ` is a cutoff equal to `1` on the range of the stopped path: `martingale_itoProc` gives
`N`, and `martingale_bracket` gives `N² − T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint.Lib.Semimart

/-! ### Integrals cut at a time -/

theorem integral_ite_le (g : ℝ → ℝ) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R) :
    ∫ u in (0 : ℝ)..s, (if u ≤ R then g u else 0) = ∫ u in (0 : ℝ)..min s R, g u := by
  rcases le_total s R with h | h
  · rw [min_eq_left h]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs] at hu
    simp only [if_pos (hu.2.trans h)]
  · rw [min_eq_right h]
    have e : ∫ u in (0 : ℝ)..s, (if u ≤ R then g u else 0) =
        ∫ u in (0 : ℝ)..s, indicator {u | u ≤ R} g u :=
      intervalIntegral.integral_congr fun u _ => by
        by_cases hu : u ≤ R
        · simp [hu]
        · simp [hu]
    rw [e, intervalIntegral.integral_indicator ⟨hR, h⟩]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The stopped process at a finite random time. -/
theorem stoppedProcess_coe {β : Type*} (f : ℝ≥0 → Ω → β) (R : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    stoppedProcess f (fun ω => (R ω : WithTop ℝ≥0)) s ω = f (min s (R ω)) ω := by
  simp only [stoppedProcess]
  rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- A constant cut at the random time `R`. -/
def cutF (R : Ω → ℝ≥0) (c : ℝ) (u : ℝ) (ω : Ω) : ℝ := if u ≤ (R ω : ℝ) then c else 0

theorem integral_cutF (R : Ω → ℝ≥0) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    ∫ u in (0 : ℝ)..t, cutF R c u ω = c * ((min t (R ω) : ℝ≥0) : ℝ) := by
  simp only [cutF]
  refine (integral_ite_le (fun _ => c) t.2 (R ω).2).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, NNReal.coe_min, mul_comm]
  rfl

theorem abs_cutF_le (R : Ω → ℝ≥0) (c : ℝ) (u : ℝ) (ω : Ω) : |cutF R c u ω| ≤ |c| := by
  simp only [cutF]
  split_ifs
  · exact le_rfl
  · simp

theorem measurable_cutF (R : Ω → ℝ≥0) (c : ℝ) (ω : Ω) : Measurable fun u => cutF R c u ω :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

/-! ### The test function `x e^{v 0}` on `Fin 1 → ℝ` -/

/-- `x e^{v 0}`. -/
def expF (x : ℝ) (v : Fin 1 → ℝ) : ℝ := x * Real.exp (v 0)

theorem contDiff_expF (x : ℝ) : ContDiff ℝ 3 (expF x) := by
  unfold expF
  fun_prop

theorem hasFDerivAt_expF (x : ℝ) (v : Fin 1 → ℝ) :
    HasFDerivAt (expF x)
      (expF x v • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) v := by
  have h : HasFDerivAt (fun y : Fin 1 → ℝ => x * Real.exp (y 0))
      (x • (Real.exp (v 0) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ))) v :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) v).exp).const_mul x
  rw [smul_smul] at h
  exact h

theorem fderiv_expF (x : ℝ) :
    fderiv ℝ (expF x) =
      fun v => expF x v • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) :=
  funext fun v => (hasFDerivAt_expF x v).fderiv

theorem fderiv_fderiv_expF (x : ℝ) (v : Fin 1 → ℝ) :
    fderiv ℝ (fderiv ℝ (expF x)) v =
      (expF x v • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)).smulRight
        (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) := by
  rw [fderiv_expF]
  exact ((hasFDerivAt_expF x v).smul_const
    (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)).fderiv

theorem D1_expF (x : ℝ) (v : Fin 1 → ℝ) (i : Fin 1) : D1 (expF x) v i = expF x v := by
  fin_cases i
  simp [D1, fderiv_expF]

theorem itoGen_expF (x : ℝ) (v β : Fin 1 → ℝ) (α : Fin 1 → Fin 1 → ℝ) :
    itoGen (expF x) v β α = expF x v * β 0 + 1 / 2 * (α 0 0 * expF x v) := by
  simp only [itoGen, D2, fderiv_fderiv_expF]
  rw [fderiv_expF]
  simp

theorem itoGen_congr {F G : (Fin 1 → ℝ) → ℝ} {v : Fin 1 → ℝ} (h : F =ᶠ[𝓝 v] G)
    (β : Fin 1 → ℝ) (α : Fin 1 → Fin 1 → ℝ) : itoGen F v β α = itoGen G v β α := by
  obtain ⟨h1, h2⟩ := fderiv2_congr h
  simp only [itoGen, D2, h1, h2]

theorem brGen_congr {F G : (Fin 1 → ℝ) → ℝ} {v : Fin 1 → ℝ} (h : F =ᶠ[𝓝 v] G)
    (α : Fin 1 → Fin 1 → ℝ) : brGen F F v α = brGen G G v α := by
  obtain ⟨h1, -⟩ := fderiv2_congr h
  simp only [brGen, D1, h1]

theorem brGen_expF (x : ℝ) (v : Fin 1 → ℝ) (α : Fin 1 → Fin 1 → ℝ) :
    brGen (expF x) (expF x) v α = α 0 0 * expF x v ^ 2 := by
  simp [brGen, D1_expF, sq]

/-! ### The stopped `s`-clock process as Itô data -/

/-- The stopped path, as a process in `Fin 1 → ℝ`. -/
def stX (Y : ℝ≥0 → Ω → ℝ) (R : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : Fin 1 → ℝ :=
  fun _ => Y (min s (R ω)) ω

/-- The stopped martingale part `Y − m s`. -/
def stM (Y : ℝ≥0 → Ω → ℝ) (R : Ω → ℝ≥0) (m : ℝ) : Fin 1 → ℝ≥0 → Ω → ℝ :=
  fun _ s ω => Y (min s (R ω)) ω - m * ((min s (R ω) : ℝ≥0) : ℝ)

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ}

theorem itoData_stopped {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓖 Y)
    (hc : ∀ ω, Continuous (Y · ω)) (h0 : ∀ ω, Y 0 ω = 0) {m σ : ℝ}
    (hM : Martingale (fun s ω => Y s ω - m * s) 𝓖 P)
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓖 P) (k : ℝ≥0) :
    ItoData P 𝓖 (stX Y (exitT Y k)) (stM Y (exitT Y k) m) (fun _ => cutF (exitT Y k) m)
      (fun _ _ => cutF (exitT Y k) (σ ^ 2)) (k + |m| * k + σ ^ 2 + |m|) := by
  set R := exitT Y k with hRdef
  have hYm : ∀ s, Measurable[𝓖 s] (Y s) := fun s => (hY s).measurable
  have hR : IsStoppingTime 𝓖 (fun ω => (R ω : WithTop ℝ≥0)) := isStoppingTime_exitT hYm hc k
  have hRk : ∀ ω, R ω ≤ k := fun ω => exitT_le Y k ω
  have hYb : ∀ s ω, |Y (min s (R ω)) ω| ≤ k := fun s ω =>
    abs_le_of_le_exitT hc (by simp [h0]) (min_le_right _ _)
  have hM' := hM.stoppedProcess
    (fun ω => ((hc ω).sub (continuous_const.mul NNReal.continuous_coe)).isRightContinuous) hR
  have hQ' := hQ.stoppedProcess
    (fun ω => ((((hc ω).sub (continuous_const.mul NNReal.continuous_coe)).pow 2).sub
      (continuous_const.mul NNReal.continuous_coe)).isRightContinuous) hR
  have hYs : StronglyAdapted 𝓖 (stoppedProcess Y fun ω => (R ω : WithTop ℝ≥0)) :=
    (hY.isStronglyProgressive_of_rightContinuous
      fun ω => (hc ω).isRightContinuous).stronglyAdapted_stoppedProcess hR
  have hcm : ∀ ω, Continuous fun s : ℝ≥0 => min s (R ω) := fun ω =>
    continuous_id.min continuous_const
  refine
    { K_nonneg := by positivity
      mart := fun _ => ?_
      bdd := fun _ s ω => ?_
      cont := fun _ ω => ?_
      bracket := fun _ _ => ?_
      a_bdd := fun _ _ u ω => ?_
      a_nonneg := fun _ u ω => ?_
      a_meas := fun _ _ ω => measurable_cutF R _ ω
      b_bdd := fun _ u ω => ?_
      b_meas := fun _ ω => measurable_cutF R _ ω
      eq := fun t ω => ?_
      adapted := fun t => ?_ }
  · convert hM' using 1
    funext s ω
    rw [stoppedProcess_coe]
    rfl
  · simp only [stM]
    have h2 : |m * ((min s (R ω) : ℝ≥0) : ℝ)| ≤ |m| * k := by
      rw [abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hRk ω))) (abs_nonneg m)
    have h3 := abs_sub (Y (min s (R ω)) ω) (m * ((min s (R ω) : ℝ≥0) : ℝ))
    linarith [hYb s ω, sq_nonneg σ, abs_nonneg m]
  · exact ((hc ω).comp (hcm ω)).sub (continuous_const.mul
      (NNReal.continuous_coe.comp (hcm ω)))
  · convert hQ' using 1
    funext t ω
    rw [stoppedProcess_coe]
    simp only [stM, Semimart.Ab]
    rw [integral_cutF]
    ring
  · exact (abs_cutF_le R _ u ω).trans (by
      rw [abs_of_nonneg (sq_nonneg σ)]
      linarith [abs_nonneg m, NNReal.coe_nonneg k, mul_nonneg (abs_nonneg m) (NNReal.coe_nonneg k)])
  · simp only [cutF]
    split_ifs
    · positivity
    · exact le_rfl
  · exact (abs_cutF_le R _ u ω).trans (by
      linarith [sq_nonneg σ, NNReal.coe_nonneg k, mul_nonneg (abs_nonneg m) (NNReal.coe_nonneg k)])
  · funext i
    simp only [stX, Mv, stM, Dv, Pi.add_apply]
    rw [integral_cutF]
    ring
  · have e : stX Y R t = (fun y : ℝ => fun _ : Fin 1 => y) ∘
        (stoppedProcess Y fun ω => (R ω : WithTop ℝ≥0)) t := by
      funext ω
      rw [Function.comp_apply, stoppedProcess_coe]
      rfl
    rw [e]
    exact (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hYs t)

/-! ### The martingales of the `s`-clock -/

/-- The gap `x e^Y` in the `s`-clock, as a function of real time. -/
def sGap (Y : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (u : ℝ) : ℝ := x * Real.exp (Y u.toNNReal ω)

/-- `N = (X̃ − x − ∫₀ˢ b X̃)/σ`, with `X̃ = x eʸ` and `b = m + σ²/2`. -/
def sN (Y : ℝ≥0 → Ω → ℝ) (m σ x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (x * Real.exp (Y s ω) - x - ∫ u in (0 : ℝ)..s, (m + σ ^ 2 / 2) * sGap Y x ω u) / σ

/-- The physical time `T = ∫₀ˢ X̃²`. -/
def sTphys (Y : ℝ≥0 → Ω → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 := (physT (sGap Y x ω) s).toNNReal

theorem physT_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ physT g u :=
  intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _

theorem coe_sT (Y : ℝ≥0 → Ω → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    (sTphys Y x s ω : ℝ) = physT (sGap Y x ω) s :=
  Real.coe_toNNReal _ (physT_nonneg _ s.2)

/-- **Itô in the `s`-clock.** `N` and `N² − T`, stopped at the exit times of `Y`, are martingales. -/
theorem martingale_sN_stopped {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓖 Y)
    (hc : ∀ ω, Continuous (Y · ω)) (h0 : ∀ ω, Y 0 ω = 0) {m σ : ℝ} (hσ : σ ≠ 0) (x : ℝ)
    (hM : Martingale (fun s ω => Y s ω - m * s) 𝓖 P)
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓖 P) (k : ℝ≥0) :
    Martingale (stoppedProcess (sN Y m σ x) fun ω => (exitT Y k ω : WithTop ℝ≥0)) 𝓖 P ∧
    Martingale (stoppedProcess (fun s ω => sN Y m σ x s ω ^ 2 - (sTphys Y x s ω : ℝ))
      fun ω => (exitT Y k ω : WithTop ℝ≥0)) 𝓖 P := by
  have hId := itoData_stopped hY hc h0 hM hQ k
  set R := exitT Y k with hRdef
  have hYb : ∀ s ω, |Y (min s (R ω)) ω| ≤ k := fun s ω =>
    abs_le_of_le_exitT hc (by simp [h0]) (min_le_right _ _)
  have hXn : ∀ s ω, ‖stX Y R s ω‖ ≤ k := fun s ω =>
    (pi_norm_le_iff_of_nonneg k.2).2 fun _ => by rw [Real.norm_eq_abs]; exact hYb s ω
  obtain ⟨ψ, hψ, hψs, hψ1⟩ := exists_cutoff (E := Fin 1 → ℝ) ((k : ℝ) + 1)
  set F : (Fin 1 → ℝ) → ℝ := ψ * expF x with hFdef
  have hF : ContDiff ℝ 3 F := hψ.mul (contDiff_expF x)
  have hFs : HasCompactSupport F := hψs.mul_right
  obtain ⟨C, hC, hF0, hD1, hD2, hLip⟩ := ito_bounds_of_compactSupport hF hFs
  have hloc : ∀ v : Fin 1 → ℝ, ‖v‖ ≤ k → F =ᶠ[𝓝 v] expF x := by
    intro v hv
    have hvb : v ∈ Metric.ball (0 : Fin 1 → ℝ) ((k : ℝ) + 1) := by
      rw [mem_ball_zero_iff]
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hvb] with w hw
    simp only [hFdef, Pi.mul_apply, hψ1 w (Metric.ball_subset_closedBall hw), one_mul]
  have hFX : ∀ s ω, F (stX Y R s ω) = x * Real.exp (Y (min s (R ω)) ω) := fun s ω =>
    (hloc _ (hXn s ω)).eq_of_nhds
  have hmin : ∀ ω (u : ℝ), u ≤ (R ω : ℝ) → min u.toNNReal (R ω) = u.toNNReal := fun ω u hu =>
    min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu)
  -- the generator and the bracket density along the stopped path
  have hgen : ∀ (s : ℝ≥0) ω, genInt F (stX Y R) (fun _ => cutF R m) (fun _ _ => cutF R (σ ^ 2))
      0 s ω = ∫ u in (0 : ℝ)..((min s (R ω) : ℝ≥0) : ℝ), (m + σ ^ 2 / 2) * sGap Y x ω u := by
    intro s ω
    unfold genInt
    have e1 : ∀ u : ℝ, itoGen F (stX Y R u.toNNReal ω) (fun _ => cutF R m u ω)
        (fun _ _ => cutF R (σ ^ 2) u ω) = if u ≤ (R ω : ℝ) then
          (m + σ ^ 2 / 2) * (x * Real.exp (Y (min u.toNNReal (R ω)) ω)) else 0 := by
      intro u
      rw [itoGen_congr (hloc _ (hXn _ ω)), itoGen_expF]
      simp only [cutF, expF, stX]
      split_ifs <;> ring
    rw [NNReal.coe_zero, intervalIntegral.integral_congr fun u _ => e1 u, NNReal.coe_min]
    refine (integral_ite_le (fun u => (m + σ ^ 2 / 2) *
      (x * Real.exp (Y (min u.toNNReal (R ω)) ω))) s.2 (R ω).2).trans ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (le_min s.2 (R ω).2)] at hu
    have hu2 : u ≤ (R ω : ℝ) := hu.2.trans (min_le_right _ _)
    simp only [sGap, hmin ω u hu2]
  have hbr : ∀ (s : ℝ≥0) ω, brInt F F (stX Y R) (fun _ _ => cutF R (σ ^ 2)) 0 s ω =
      σ ^ 2 * physT (sGap Y x ω) ((min s (R ω) : ℝ≥0) : ℝ) := by
    intro s ω
    unfold brInt physT
    have e1 : ∀ u : ℝ, brGen F F (stX Y R u.toNNReal ω) (fun _ _ => cutF R (σ ^ 2) u ω) =
        if u ≤ (R ω : ℝ) then
          σ ^ 2 * (x * Real.exp (Y (min u.toNNReal (R ω)) ω)) ^ 2 else 0 := by
      intro u
      rw [brGen_congr (hloc _ (hXn _ ω)), brGen_expF]
      simp only [cutF, expF, stX]
      split_ifs <;> ring
    rw [NNReal.coe_zero, intervalIntegral.integral_congr fun u _ => e1 u, NNReal.coe_min,
      ← intervalIntegral.integral_const_mul]
    refine (integral_ite_le (fun u => σ ^ 2 *
      (x * Real.exp (Y (min u.toNNReal (R ω)) ω)) ^ 2) s.2 (R ω).2).trans ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (le_min s.2 (R ω).2)] at hu
    have hu2 : u ≤ (R ω : ℝ) := hu.2.trans (min_le_right _ _)
    simp only [sGap, hmin ω u hu2]
  set U := itoProc F (stX Y R) (fun _ => cutF R m) (fun _ _ => cutF R (σ ^ 2)) with hUdef
  have hU : ∀ s ω, stoppedProcess (sN Y m σ x) (fun ω => (R ω : WithTop ℝ≥0)) s ω =
      (U s ω - x) / σ := by
    intro s ω
    rw [stoppedProcess_coe, hUdef]
    simp only [itoProc, sN, hFX, hgen]
    ring
  have hUm : Martingale U 𝓖 P := hId.martingale_itoProc hF hC hF0 hD1 hD2 hLip
  have hB := hId.martingale_bracket hF hF hC hF0 hD1 hD2 hLip hF0 hD1 hD2 hLip
  refine ⟨?_, ?_⟩
  · have h1 := (hUm.sub (martingale_const 𝓖 P x)).smul σ⁻¹
    convert h1 using 1
    funext s ω
    rw [hU]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  · have h2 := ((hB.smul (σ⁻¹ ^ 2)).sub (hUm.smul (2 * x * σ⁻¹ ^ 2))).add
      (martingale_const 𝓖 P (x ^ 2 * σ⁻¹ ^ 2))
    convert h2 using 1
    funext s ω
    have e := hU s ω
    rw [stoppedProcess_coe] at e
    rw [stoppedProcess_coe, e, coe_sT]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hbr]
    field_simp
    ring

end IGBlueprint.Lib.N1_1
