import InteractingSLE.Spec.Zhan.WordsSublinear
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

/-!
# Node 10.6, part A: two estimates for Brownian motion

* `scales_le`: the event that `B` exceeds `3 √t` at each of the times `4^n t₀`, `n ≤ N`, has
  probability at most `exp (-N)`. The quantity `Φ N = ∑_{n ≤ N} B(4^n t₀)/√(4^n t₀) +
  B(4^N t₀)/√(4^N t₀)` is a sum of independent Gaussian variables.
* `max_le`: the event that `|B|` reaches `lam` before the rational time `q` has probability at most
  `√q / lam` (Doob).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open InteractingSLE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The times `4^n t₀`. -/
def tm (t₀ : ℝ≥0) (n : ℕ) : ℝ≥0 := 4 ^ n * t₀

theorem tm_succ (t₀ : ℝ≥0) (n : ℕ) : tm t₀ (n + 1) = 4 * tm t₀ n := by
  unfold tm; ring

theorem tm_pos {t₀ : ℝ≥0} (h : 0 < t₀) (n : ℕ) : 0 < tm t₀ n := by unfold tm; positivity

theorem sqrt_tm_succ (t₀ : ℝ≥0) (n : ℕ) :
    Real.sqrt (tm t₀ (n + 1)) = 2 * Real.sqrt (tm t₀ n) := by
  rw [tm_succ]
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The normalized values. -/
def nv (B : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ := B (tm t₀ n) ω / Real.sqrt (tm t₀ n)

/-- The sum of the normalized values, with the last one counted twice. -/
def Phi (B : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) : ℕ → Ω → ℝ
  | 0 => fun ω => 2 * nv B t₀ 0 ω
  | n + 1 => fun ω => Phi B t₀ n ω + 2 / Real.sqrt (tm t₀ (n + 1)) * (B (tm t₀ (n + 1)) ω - B (tm t₀ n) ω)

theorem Phi_eq (B : ℝ≥0 → Ω → ℝ) {t₀ : ℝ≥0} (h : 0 < t₀) (n : ℕ) (ω : Ω) :
    Phi B t₀ n ω = ∑ i ∈ Finset.range (n + 1), nv B t₀ i ω + nv B t₀ n ω := by
  induction n with
  | zero => simp [Phi, two_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show Phi B t₀ n ω + _ = _
    rw [ih]
    have h1 : 0 < Real.sqrt (tm t₀ n) := Real.sqrt_pos.2 (by exact_mod_cast tm_pos h n)
    have h2 : nv B t₀ n ω = 2 / Real.sqrt (tm t₀ (n + 1)) * B (tm t₀ n) ω := by
      unfold nv
      rw [sqrt_tm_succ]
      field_simp
    have h3 : 2 / Real.sqrt (tm t₀ (n + 1)) * B (tm t₀ (n + 1)) ω = 2 * nv B t₀ (n + 1) ω := by
      unfold nv; ring
    rw [mul_sub, h3, ← h2]
    ring

theorem measurable_Phi (hB : IsFilteredBrownianReal 𝓕 B P) (t₀ : ℝ≥0) (n : ℕ) :
    Measurable[𝓕 (tm t₀ n)] (Phi B t₀ n) := by
  induction n with
  | zero =>
    have h : Measurable[𝓕 (tm t₀ 0)] (B (tm t₀ 0)) := hB.2.1 _
    have e : Phi B t₀ 0 = fun ω => 2 / Real.sqrt (tm t₀ 0) * B (tm t₀ 0) ω := by
      funext ω; simp only [Phi, nv]; ring
    rw [e]
    exact Measurable.const_mul (m := 𝓕 (tm t₀ 0)) h _
  | succ n ih =>
    have hle : tm t₀ n ≤ tm t₀ (n + 1) := by
      rw [tm_succ]; exact le_mul_of_one_le_left (zero_le) (by norm_num)
    exact (ih.mono (𝓕.mono hle) le_rfl).add
      (((hB.2.1 _).sub ((hB.2.1 _).mono (𝓕.mono hle) le_rfl)).const_mul _)

/-- **The exponential moment.** -/
theorem mgf_Phi [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) {t₀ : ℝ≥0}
    (h : 0 < t₀) (n : ℕ) :
    Integrable (fun ω => Real.exp (1 * Phi B t₀ n ω)) P ∧
      mgf (Phi B t₀ n) P 1 = Real.exp (2 + 3 / 2 * n) := by
  have hpre := hB.1.toIsPreBrownianReal
  induction n with
  | zero =>
    have hl : HasLaw (B (tm t₀ 0)) (gaussianReal 0 (tm t₀ 0)) P := hpre.hasLaw_eval _
    have hs : 0 < Real.sqrt (tm t₀ 0) := Real.sqrt_pos.2 (by exact_mod_cast tm_pos h 0)
    have e : (fun ω => Real.exp (1 * Phi B t₀ 0 ω)) =
        fun ω => Real.exp (2 / Real.sqrt (tm t₀ 0) * B (tm t₀ 0) ω) := by
      funext ω
      simp only [Phi, nv]
      congr 1
      ring
    have hv : mgf (Phi B t₀ 0) P 1 = Real.exp (2 + 3 / 2 * ((0 : ℕ) : ℝ)) := by
      show ∫ ω, Real.exp (1 * Phi B t₀ 0 ω) ∂P = _
      rw [e]
      have := mgf_gaussianReal hl (2 / Real.sqrt (tm t₀ 0))
      unfold mgf at this
      rw [this]
      congr 1
      have h2 : Real.sqrt (tm t₀ 0) ^ 2 = tm t₀ 0 := Real.sq_sqrt (NNReal.coe_nonneg _)
      have h3 : ((tm t₀ 0 : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast (tm_pos h 0).ne'
      rw [div_pow, h2]
      have h4 : ((tm t₀ 0 : ℝ≥0) : ℝ) * (2 ^ 2 / ((tm t₀ 0 : ℝ≥0) : ℝ)) = 4 := by
        rw [mul_div_cancel₀ _ h3]; norm_num
      rw [h4]
      norm_num
    refine ⟨?_, hv⟩
    by_contra hn
    have h0 : mgf (Phi B t₀ 0) P 1 = 0 := integral_undef hn
    rw [hv] at h0
    exact (Real.exp_pos _).ne' h0
  | succ n ih =>
    set s := tm t₀ n with hs
    set t := tm t₀ (n + 1) with ht
    set c := 2 / Real.sqrt t with hc
    have hst : t = 4 * s := tm_succ t₀ n
    have hle : s ≤ t := by rw [hst]; exact le_mul_of_one_le_left zero_le (by norm_num)
    have hl : HasLaw (B t - B s) (gaussianReal 0 (nndist (t : ℝ) s)) P := hpre.hasLaw_sub t s
    have hBt : Measurable (B t) := (hB.2.1 t).mono (𝓕.le _) le_rfl
    have hBs : Measurable (B s) := (hB.2.1 s).mono (𝓕.le _) le_rfl
    set Y : Ω → ℝ := fun ω => c * (B t ω - B s ω) with hY
    have hYm : Measurable Y := (hBt.sub hBs).const_mul _
    have hX := measurable_Phi hB t₀ n
    have hXm : Measurable (Phi B t₀ n) := hX.mono (𝓕.le _) le_rfl
    have hind : IndepFun (Phi B t₀ n) Y P := by
      rw [IndepFun_iff_Indep]
      refine (indep_of_indep_of_le_left (indep_of_indep_of_le_right (hB.2.2 s t hle) hX.comap_le)
        ?_).symm
      have : Y = (fun x : ℝ => c * x) ∘ fun ω => B t ω - B s ω := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_const_mul c).comap_le
    have hYv : mgf Y P 1 = Real.exp (3 / 2) := by
      show ∫ ω, Real.exp (1 * (c * (B t ω - B s ω))) ∂P = _
      have := mgf_gaussianReal hl c
      unfold mgf at this
      simp only [one_mul]
      refine this.trans ?_
      congr 1
      have hs0 : (0 : ℝ) < s := by exact_mod_cast tm_pos h n
      have hv : ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = 3 * s := by
        rw [coe_nndist, Real.dist_eq, hst]
        push_cast
        rw [show (4 : ℝ) * s - s = 3 * s by ring, abs_of_pos (by positivity)]
      have h2 : Real.sqrt t ^ 2 = 4 * s := by
        rw [Real.sq_sqrt (NNReal.coe_nonneg _), hst]; push_cast; rfl
      rw [hv, hc, div_pow, h2]
      field_simp
      norm_num
    have hYi : Integrable (fun ω => Real.exp (1 * Y ω)) P := by
      by_contra hn
      have h0 : mgf Y P 1 = 0 := integral_undef hn
      rw [hYv] at h0
      exact (Real.exp_pos _).ne' h0
    have e : Phi B t₀ (n + 1) = Phi B t₀ n + Y := rfl
    refine ⟨?_, ?_⟩
    · have := hind.integrable_exp_mul_add ih.1 hYi
      rw [e]
      exact this
    · rw [e, hind.mgf_add ih.1.aestronglyMeasurable hYi.aestronglyMeasurable, ih.2, hYv,
        ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- **A Brownian motion is rarely above `3 √t` at many scales.** -/
theorem scales_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) {t₀ : ℝ≥0}
    (h : 0 < t₀) (N : ℕ) :
    P {ω | ∀ n ≤ N, 3 * Real.sqrt (tm t₀ n) ≤ B (tm t₀ n) ω} ≤ ENNReal.ofReal (Real.exp (-N)) := by
  obtain ⟨hi, hm⟩ := mgf_Phi hB h N
  have h1 := measure_ge_le_exp_mul_mgf (X := Phi B t₀ N) (3 * (N + 2)) zero_le_one hi
  have h2 : {ω | ∀ n ≤ N, 3 * Real.sqrt (tm t₀ n) ≤ B (tm t₀ n) ω} ⊆
      {ω | 3 * ((N : ℝ) + 2) ≤ Phi B t₀ N ω} := by
    intro ω hω
    have h3 : ∀ n ≤ N, 3 ≤ nv B t₀ n ω := fun n hn => by
      unfold nv
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast tm_pos h n))]
      exact hω n hn
    show 3 * ((N : ℝ) + 2) ≤ Phi B t₀ N ω
    rw [Phi_eq B h]
    have h4 : ∑ i ∈ Finset.range (N + 1), (3 : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), nv B t₀ i ω :=
      Finset.sum_le_sum fun i hi => h3 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
    push_cast at h4
    linarith [h3 N le_rfl]
  refine (measure_mono h2).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  rw [hm, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

local instance : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

/-- **Doob's inequality up to a rational time.** -/
theorem max_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) {q : ℚ≥0}
    (hq : 0 < q) {lam : ℝ} (hlam : 0 < lam) :
    P {ω | Continuous (fun t => B t ω) ∧ ∃ t : ℝ≥0, t < q ∧ lam < |B t ω|} ≤
      ENNReal.ofReal (Real.sqrt (q : ℝ≥0) / lam) := by
  have hmar := Zhan.martingale_ratFiltration hB
  set ε' : ℝ≥0 := ⟨lam, hlam.le⟩
  have h := maximal_ineq_norm_countable hmar ε' q
  set S : Set Ω := {ω | (ε' : ℝ) ≤ ⨆ i : Set.Iic q, ‖B (i : ℚ≥0) ω‖} with hS
  have hE : ∫ ω, ‖B (q : ℝ≥0) ω‖ ∂P ≤ Real.sqrt (q : ℝ≥0) := by
    simp only [Real.norm_eq_abs]
    exact Zhan.integral_abs_le_sqrt hB.1.toIsPreBrownianReal (by exact_mod_cast hq)
  have hset : ∫ ω in S, ‖B (q : ℝ≥0) ω‖ ∂P ≤ ∫ ω, ‖B (q : ℝ≥0) ω‖ ∂P :=
    setIntegral_le_integral ((hB.1.toIsPreBrownianReal.integrable_eval _).norm)
      (Eventually.of_forall fun _ => norm_nonneg _)
  have h2 : ε' • P.real S ≤ Real.sqrt (q : ℝ≥0) := (h.trans hset).trans hE
  rw [NNReal.smul_def, smul_eq_mul] at h2
  have h3 : P.real S ≤ Real.sqrt (q : ℝ≥0) / lam := by
    rw [le_div_iff₀ hlam, mul_comm]; exact h2
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (μ := P) (s := S)).symm.le.trans
    (ENNReal.ofReal_le_ofReal h3))
  rintro ω ⟨hc, u, hu, hgt⟩
  have hbdd : BddAbove (Set.range fun i : Set.Iic q => ‖B (i : ℚ≥0) ω‖) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := q)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hM _ ⟨zero_le, by exact_mod_cast i.2⟩
  have hU : ∀ᶠ s in 𝓝 u, lam < |B s ω| :=
    (continuous_abs.comp hc).continuousAt.eventually (lt_mem_nhds hgt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hU
  have hu' : (u : ℝ) < ((q : ℝ≥0) : ℝ) := by exact_mod_cast hu
  obtain ⟨p, hup, hpδ⟩ := Zhan.exists_nnrat_mem_Ico u
    (lt_min hδ (sub_pos.2 hu'))
  have hpq : p ≤ q := by
    have : ((p : ℝ≥0) : ℝ) < ((q : ℝ≥0) : ℝ) := by
      linarith [min_le_right δ (((q : ℝ≥0) : ℝ) - u)]
    have h5 : (p : ℝ≥0) ≤ (q : ℝ≥0) := by exact_mod_cast this.le
    exact_mod_cast h5
  have hd : dist (p : ℝ≥0) u < δ := by
    rw [NNReal.dist_eq, abs_lt]
    have : (u : ℝ) ≤ ((p : ℝ≥0) : ℝ) := by exact_mod_cast hup
    constructor <;> linarith [min_le_left δ (((q : ℝ≥0) : ℝ) - u)]
  have h1 := hball hd
  exact h1.le.trans (le_ciSup (f := fun i : Set.Iic q => ‖B (i : ℚ≥0) ω‖) hbdd ⟨p, hpq⟩)

end IGBlueprint.Lib.N10_6Fin
