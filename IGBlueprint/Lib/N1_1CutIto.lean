import IGBlueprint.Lib.N1_1Cutoff
import IGBlueprint.Lib.N1_1SIto

/-! Smooth tests in the logarithmic gap clock, allowing either sign of the log drift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint.Lib.Semimart

theorem scalar_generators {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (v β : Fin 1 → ℝ) (α : Fin 1 → Fin 1 → ℝ) :
    itoGen (fun w => f (w 0)) v β α = deriv f (v 0) * β 0 +
      1 / 2 * (α 0 0 * deriv (deriv f) (v 0)) ∧
    brGen (fun w => f (w 0)) (fun w => f (w 0)) v α = α 0 0 * deriv f (v 0)^2 := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he : fderiv ℝ (fun w : Fin 1 → ℝ => f (w 0)) =
      fun w => deriv f (w 0) • L := by
    funext w
    exact (((hf.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt w
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) w)).fderiv
  have hd : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have he' : fderiv ℝ (fun w : Fin 1 → ℝ => deriv f (w 0) • L) v =
      (deriv (deriv f) (v 0) • L).smulRight L :=
    ((((hd.differentiable (by decide) _).hasDerivAt).comp_hasFDerivAt v
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) v)).smul_const L).fderiv
  simp only [itoGen,brGen,D1,D2,he,he']
  simp [L,sq]

def logTest (n : ℕ) (x u : ℝ) : ℝ := test n (x * Real.exp u)

theorem smooth_logTest (n : ℕ) (x : ℝ) : ContDiff ℝ 3 (logTest n x) :=
  (smooth_test n).comp (contDiff_const.mul Real.contDiff_exp)

theorem deriv_logTest (n : ℕ) (x : ℝ) :
    deriv (logTest n x) = fun u => deriv (test n) (x * Real.exp u) * (x * Real.exp u) := by
  funext u
  exact (((smooth_test n).differentiable (by decide) _).hasDerivAt.comp u
    ((Real.hasDerivAt_exp u).const_mul x)).deriv

theorem logTest_generators (n : ℕ) (x m σ : ℝ) (v : Fin 1 → ℝ) :
    let z := expF x v
    let F := fun w : Fin 1 → ℝ => logTest n x (w 0)
    itoGen F v (fun _ => m) (fun _ _ => σ^2) =
      drift (m + σ^2/2) σ ((n + 1 : ℝ) * z) * z ∧
    brGen F F v (fun _ _ => σ^2) = bracket σ ((n + 1 : ℝ) * z) * z^2 := by
  have h := scalar_generators (smooth_logTest n x) v (fun _ => m) (fun _ _ => σ^2)
  have hd : ContDiff ℝ 2 (deriv (test n)) := (smooth_test n).deriv'
  have h1 := (Real.hasDerivAt_exp (v 0)).const_mul x
  have h2 := ((hd.differentiable (by decide) _).hasDerivAt.comp (v 0) h1).mul h1
  have hd2 := h2.deriv
  simp only [Function.comp_def] at hd2
  erw [deriv_logTest,hd2,first] at h
  have hd3 : ContDiff ℝ 2 (deriv profile) := smooth.deriv'
  have h3 := ((hd3.differentiable (by decide) _).hasDerivAt.comp (x * Real.exp (v 0))
    ((hasDerivAt_id' _).const_mul (n + 1 : ℝ))).deriv
  simp only [Function.comp_def] at h3
  dsimp only
  erw [h.1,h.2,h3]
  unfold drift bracket expF
  constructor <;> ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ}

def logM (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (x m σ : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  test n (x * Real.exp (Y s ω)) - test n x - ∫ u in (0 : ℝ)..s,
    drift (m + σ^2/2) σ ((n + 1 : ℝ) * sGap Y x ω u) * sGap Y x ω u

def logA (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (x σ : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..s, bracket σ ((n + 1 : ℝ) * sGap Y x ω u) * sGap Y x ω u ^ 2

theorem log_martingales {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓖 Y)
    (hc : ∀ ω, Continuous (Y · ω)) (h0 : ∀ ω, Y 0 ω = 0) {m σ : ℝ}
    (hM : Martingale (fun s ω => Y s ω - m * s) 𝓖 P)
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓖 P)
    (x : ℝ) (n : ℕ) (k : ℝ≥0) :
    Martingale (fun s ω => logM Y n x m σ (min s (exitT Y k ω)) ω) 𝓖 P ∧
    Martingale (fun s ω => logM Y n x m σ (min s (exitT Y k ω)) ω ^ 2 -
      logA Y n x σ (min s (exitT Y k ω)) ω) 𝓖 P := by
  have hId := itoData_stopped hY hc h0 hM hQ k
  let R := exitT Y k
  let G := fun v : Fin 1 → ℝ => logTest n x (v 0)
  have hXn (s) (ω) : ‖stX Y R s ω‖ ≤ k :=
    (pi_norm_le_iff_of_nonneg k.2).mpr fun _ => by
      rw [Real.norm_eq_abs]
      exact abs_le_of_le_exitT hc (by simp [h0]) (min_le_right _ _)
  obtain ⟨ψ,hψ,hψs,hψ1⟩ := exists_cutoff (E := Fin 1 → ℝ) ((k : ℝ) + 1)
  let F := ψ * G
  have hF : ContDiff ℝ 3 F := hψ.mul ((smooth_logTest n x).comp (contDiff_apply ℝ ℝ 0))
  have hFs : HasCompactSupport F := hψs.mul_right
  obtain ⟨C,hC,hF0,hD1,hD2,hLip⟩ := ito_bounds_of_compactSupport hF hFs
  have hloc (s) (ω) : F =ᶠ[𝓝 (stX Y R s ω)] G := by
    have hin : stX Y R s ω ∈ Metric.ball (0 : Fin 1 → ℝ) ((k : ℝ) + 1) := by
      rw [mem_ball_zero_iff]
      linarith [hXn s ω]
    filter_upwards [Metric.isOpen_ball.mem_nhds hin] with v hv
    simp only [F,Pi.mul_apply,hψ1 v (Metric.ball_subset_closedBall hv),one_mul]
  let B := fun (_ : Fin 1) => cutF R m
  let A := fun (_ _ : Fin 1) => cutF R (σ^2)
  have hgen (s : ℝ≥0) (ω) : genInt F (stX Y R) B A 0 s ω =
      ∫ u in (0 : ℝ)..((min s (R ω) : ℝ≥0) : ℝ),
        drift (m + σ^2/2) σ ((n + 1 : ℝ) * sGap Y x ω u) * sGap Y x ω u := by
    unfold genInt
    rw [NNReal.coe_zero,NNReal.coe_min]
    refine Eq.trans ?_ (integral_ite_le (fun u => drift (m + σ^2/2) σ ((n + 1 : ℝ) * sGap Y x ω u) * sGap Y x ω u) s.2 (R ω).2)
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [itoGen_congr (hloc _ _)]
    by_cases hu : u ≤ (R ω : ℝ)
    · simp only [A,B,cutF,if_pos hu]
      rw [(logTest_generators n x m σ _).1]
      simp only [expF,stX,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu),sGap]
    · simp [A,B,cutF,hu,itoGen]
      exact map_zero (fderiv ℝ G (stX Y R u.toNNReal ω))
  have hbr (s : ℝ≥0) (ω) : brInt F F (stX Y R) A 0 s ω = logA Y n x σ (min s (R ω)) ω := by
    unfold brInt logA
    rw [NNReal.coe_zero,NNReal.coe_min]
    refine Eq.trans ?_ (integral_ite_le (fun u => bracket σ ((n + 1 : ℝ) * sGap Y x ω u) * sGap Y x ω u ^ 2) s.2 (R ω).2)
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [brGen_congr (hloc _ _)]
    by_cases hu : u ≤ (R ω : ℝ)
    · simp only [A,cutF,if_pos hu]
      rw [(logTest_generators n x m σ _).2]
      simp only [expF,stX,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu),sGap]
    · simp [A,cutF,hu,brGen]
  let U := itoProc F (stX Y R) B A
  have hu (s : ℝ≥0) (ω) : logM Y n x m σ (min s (R ω)) ω = U s ω - test n x := by
    unfold U itoProc
    rw [(hloc s ω).eq_of_nhds,hgen]
    unfold logM G logTest stX
    ring
  have hUm : Martingale U 𝓖 P := hId.martingale_itoProc hF hC hF0 hD1 hD2 hLip
  have hB := hId.martingale_bracket hF hF hC hF0 hD1 hD2 hLip hF0 hD1 hD2 hLip
  constructor
  · exact (show (fun s ω => logM Y n x m σ (min s (R ω)) ω) =
      U - (fun _ _ => test n x) from funext fun s => funext (hu s)).symm ▸
      hUm.sub (martingale_const 𝓖 P (test n x))
  · have h := (hB.sub (hUm.smul (2 * test n x))).add (martingale_const 𝓖 P ((test n x)^2))
    convert h using 1
    funext s ω
    change logM Y n x m σ (min s (R ω)) ω ^ 2 - logA Y n x σ (min s (R ω)) ω =
      U s ω * U s ω - brInt F F (stX Y R) A 0 s ω - 2 * test n x * U s ω + (test n x)^2
    rw [hu,hbr]
    ring

end IGBlueprint.Lib.N1_1.GapCutoff
