import IGBlueprint.Lib.N78_MthLow
import IGBlueprint.Lib.N39_2FinAklDyn

/-!
# Node 78.1, thin seed lines: the state with a tamed mark

`Dat`: a filtered Brownian motion `B`, adapted continuous paths `W`, `V` (driver and mark) and the tamed state `U = (x, y, L, t)` of the point, driven
by `W`. For `n` the force of the mark is replaced by the bounded `ct n (V - W)`; the process `Z n = Zp z₀ (bb n) e B` has the height and the
radius of `U` for every `n` (`Z_h`, `Z_L`) and converges to the true angles (`Z_lim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open InteractingSLE
open IGBlueprint.Lib.ExtAlbertsKozdronLawler
open IGBlueprint.Lib.N39_2Fin (Cl Kr stays proj_eq)

/-! ### The bounded force -/

/-- `cot (x / 2)`, cut off near the collisions. -/
def ct (n : ℕ) (x : ℝ) : ℝ := Real.sin x * (max (1 / ((n : ℝ) + 1)) (1 - Real.cos x))⁻¹

theorem mx_pos (n : ℕ) (x : ℝ) : 0 < max (1 / ((n : ℝ) + 1)) (1 - Real.cos x) := lt_max_of_lt_left Nat.one_div_pos_of_nat

theorem continuous_ct (n : ℕ) : Continuous (ct n) :=
  Real.continuous_sin.mul ((continuous_const.max (continuous_const.sub Real.continuous_cos)).inv₀ fun x => (mx_pos n x).ne')

theorem cot_half (x : ℝ) : Real.cot (x / 2) = Real.sin x * (1 - Real.cos x)⁻¹ := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul]
  have h := Real.sin_sq_add_cos_sq y
  have e : 1 - (2 * Real.cos y ^ 2 - 1) = 2 * Real.sin y ^ 2 := by linarith
  rw [e]
  by_cases hs : Real.sin y = 0
  · simp [hs]
  · field_simp

theorem abs_ct_le (n : ℕ) (x : ℝ) : |ct n x| ≤ |Real.cot (x / 2)| := by
  rw [cot_half, ct, abs_mul, abs_mul]
  rcases (sub_nonneg.2 (Real.cos_le_one x)).eq_or_lt with h | h
  · have h1 : Real.cos x = 1 := by linarith
    have h2 : Real.sin x = 0 := by have := Real.sin_sq_add_cos_sq x; rw [h1] at this; nlinarith
    simp [h2]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_pos (inv_pos.2 (mx_pos n x)), abs_of_pos (inv_pos.2 h)]
    exact inv_anti₀ h (le_max_right _ _)

theorem abs_ct_bdd (n : ℕ) (x : ℝ) : |ct n x| ≤ (n : ℝ) + 1 := by
  rw [ct, abs_mul, abs_of_pos (inv_pos.2 (mx_pos n x))]
  have h1 : (max (1 / ((n : ℝ) + 1)) (1 - Real.cos x))⁻¹ ≤ (n : ℝ) + 1 := by
    rw [inv_le_comm₀ (mx_pos n x) (by positivity), ← one_div]
    exact le_max_left _ _
  have := mul_le_mul (Real.abs_sin_le_one x) h1 (inv_nonneg.2 (mx_pos n x).le) zero_le_one
  linarith

theorem ct_lim {x : ℝ} (h : Real.sin (x / 2) ≠ 0) : Tendsto (fun n => ct n x) atTop (𝓝 (Real.cot (x / 2))) := by
  have h1 : 0 < 1 - Real.cos x := by
    have e : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      have := Real.sin_sq_add_cos_sq (x / 2)
      rw [show x = 2 * (x / 2) by ring]
      simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      linarith
    have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h1)] with n hn
  rw [cot_half, ct, max_eq_right hn.le]

/-! ### The data -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The data of the estimate. -/
structure Dat (κ x₀ d η ε : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B W V : ℝ≥0 → Ω → ℝ) (u : St) (U : ℝ≥0 → Ω → St) : Prop where
  κ0 : 0 < κ
  κ4 : κ < 4
  hB : IsFilteredBrownianReal 𝓕 B P
  hBc : ∀ ω, Continuous (B · ω)
  hB0 : ∀ ω, B 0 ω = 0
  hWm : ∀ t, Measurable[𝓕 t] (W t)
  hVm : ∀ t, Measurable[𝓕 t] (V t)
  hWc : ∀ ω, Continuous (W · ω)
  hVc : ∀ ω, Continuous (V · ω)
  hW0 : ∀ ω, W 0 ω = 0
  hd : 0 < d
  hη : 0 < η
  hdη : d ≤ Real.cosh (2 * η) - 1
  hε : 0 < ε
  hε1 : ε ≤ 1
  hu : η ≤ u.2.1
  hu1 : u.2.1 ≤ 1
  huL : u.2.2.1 = 0
  hU : ∀ ω (t : ℝ≥0), U t ω = u + (∫ r in (0 : ℝ)..t, drift d (U r.toNNReal ω)) + (W t ω / Real.sqrt 2) • noise

/-- The closed set at which the state is stopped. -/
def Cc (η ε : ℝ) : Set St := {x | x.2.1 ≤ η} ∪ {x | x.2.2.1 ≤ Real.log ε}

theorem isClosed_Cc (η ε : ℝ) : IsClosed (Cc η ε) :=
  (isClosed_le (by fun_prop) continuous_const).union (isClosed_le (by fun_prop) continuous_const)

/-- The drift with the bounded force. -/
def bb (κ d : ℝ) (W V : ℝ≥0 → Ω → ℝ) (U : ℝ≥0 → Ω → St) (n : ℕ) (t : ℝ≥0) (ω : Ω) : Sz :=
  (2 * (drift d (U t ω)).1 + (2 - κ) / 2 * ct n (V t ω - W t ω), 2 * (drift d (U t ω)).1 - ct n (V t ω - W t ω),
    2 * (drift d (U t ω)).2.1, (drift d (U t ω)).2.2.1)

/-- The start. -/
def zs (x₀ : ℝ) (u : St) : Sz := (2 * u.1, 2 * u.1 - x₀, 2 * u.2.1, 0)

/-- The true state. -/
def Zt (W V : ℝ≥0 → Ω → ℝ) (U : ℝ≥0 → Ω → St) (t : ℝ≥0) (ω : Ω) : Sz :=
  (2 * (U t ω).1, 2 * (U t ω).1 + W t ω - V t ω, 2 * (U t ω).2.1, (U t ω).2.2.1)

/-- The good paths: the mark moves by the force. -/
def Gd (κ x₀ : ℝ) (B W V : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  (∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)) volume 0 t) ∧
  (∀ᵐ r : ℝ, 0 < r → Real.sin ((V r.toNNReal ω - W r.toNNReal ω) / 2) ≠ 0) ∧
  (∀ t : ℝ≥0, V t ω = x₀ + ∫ r in (0 : ℝ)..t, Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)) ∧
  ∀ t : ℝ≥0, W t ω = Real.sqrt κ * B t ω - (2 - κ) / 2 * (V t ω - x₀)

namespace Dat

variable {κ x₀ d η ε : ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B W V : ℝ≥0 → Ω → ℝ} {u : St} {U : ℝ≥0 → Ω → St}

theorem Uc (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (ω : Ω) : Continuous (U · ω) := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible H.hd
  exact QuantumZipper.Dynkin.continuous_of_integralEq (B := fun t ω => W t ω / Real.sqrt 2) (fun ω => (H.hWc ω).div_const _) hK.continuous hM H.hU ω

theorem Um (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (t : ℝ≥0) : Measurable[𝓕 t] (U t) := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible H.hd
  -- a filtration in which the driver is adapted
  exact QuantumZipper.Dynkin.measurable_of_integralEq (B := fun t ω => W t ω / Real.sqrt 2) 𝓕 (fun t => (H.hWm t).div_const _)
    (fun ω => (H.hWc ω).div_const _) hK hM H.hU H.Uc t

/-- The state before it is stopped. -/
theorem in_K (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {ω : Ω} {t : ℝ≥0} (ht : ∀ s < t, U s ω ∉ Cc η ε) :
    d ≤ Dt (U t ω) ∧ (U t ω).2.1 ∈ Icc η 1 ∧ (U t ω).2.2.1 ∈ Icc (Real.log ε) 0 := by
  have hD : ∀ y : St, η ≤ y.2.1 → d ≤ Dt y := fun y hy => by
    have h1 : Real.cosh (2 * η) ≤ Real.cosh (2 * y.2.1) := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos (by linarith [H.hη]), abs_of_pos (by linarith [H.hη])]; linarith)
    have h2 := Real.cos_le_one (2 * y.1)
    have h3 := H.hdη
    unfold Dt; linarith
  have hU0 : U 0 ω = u := by rw [H.hU ω 0]; simp [H.hW0]
  have hη := H.hη
  have hy : η ≤ (U t ω).2.1 := by
    rcases eq_or_ne t 0 with rfl | h0
    · rw [hU0]; exact H.hu
    · have h6 : Iic t ⊆ (U · ω) ⁻¹' {x : St | η ≤ x.2.1} := by
        rw [← closure_Iio' (a := t) ⟨0, pos_iff_ne_zero.2 h0⟩]
        refine closure_minimal (fun s hs => ?_) ((isClosed_le continuous_const (by fun_prop)).preimage (H.Uc ω))
        have := ht s hs
        simp only [Cc, mem_union, mem_ofPred_eq, not_or, not_le] at this
        exact this.1.le
      exact h6 self_mem_Iic
  have huK : u ∈ Kr d ε := ⟨hD u H.hu, hη.le.trans H.hu, H.hu1, by
    show Real.log ε ≤ u.2.2.1
    rw [H.huL]; exact Real.log_nonpos H.hε.le H.hε1, H.huL.le⟩
  obtain ⟨-, -, k3, k4, k5⟩ := stays (β := fun t => W t ω / Real.sqrt 2) (ε := ε) H.hd huK (by simp [H.hW0]) (H.Uc ω) (H.hU ω) (t := t) fun s hs hcl => by
    have h1 := ht s hs
    simp only [Cc, mem_union, mem_ofPred_eq, not_or, not_le] at h1
    rcases hcl with h | h | h
    · have h2 : Real.cosh (2 * η) < Real.cosh (2 * (U s ω).2.1) := Real.cosh_lt_cosh.2 (by
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
      have h3 := Real.cos_le_one (2 * (U s ω).1)
      have h4 := H.hdη
      simp only [mem_ofPred_eq, Dt] at h
      linarith
    · simp only [mem_ofPred_eq] at h; linarith
    · simp only [mem_ofPred_eq] at h; linarith
  exact ⟨hD _ hy, ⟨hy, k3⟩, k4, k5⟩

theorem dc (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (ω : Ω) : Continuous fun t => drift d (U t ω) := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible H.hd
  exact hK.continuous.comp (H.Uc ω)

theorem bc (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (ω : Ω) : Continuous (bb κ d W V U n · ω) := by
  have h1 := H.dc ω
  have h2 : Continuous fun t => ct n (V t ω - W t ω) := (continuous_ct n).comp ((H.hVc ω).sub (H.hWc ω))
  exact ((h1.fst.const_mul 2).add (h2.const_mul _)).prodMk (((h1.fst.const_mul 2).sub h2).prodMk ((h1.snd.fst.const_mul 2).prodMk h1.snd.snd.fst))

theorem bm (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (bb κ d W V U n t) := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible H.hd
  have h1 : Measurable[𝓕 t] fun ω => drift d (U t ω) := hK.continuous.measurable.comp (H.Um t)
  have h2 : Measurable[𝓕 t] fun ω => ct n (V t ω - W t ω) := (continuous_ct n).measurable.comp ((H.hVm t).sub (H.hWm t))
  exact ((h1.fst.const_mul 2).add (h2.const_mul _)).prodMk (((h1.fst.const_mul 2).sub h2).prodMk ((h1.snd.fst.const_mul 2).prodMk h1.snd.snd.fst))

/-- The size of the drift. -/
theorem bM (H : Dat κ x₀ d η ε P 𝓕 B W V u U) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n t ω, ‖bb κ d W V U n t ω‖ ≤ M + |ct n (V t ω - W t ω)| := by
  obtain ⟨-, M, hM⟩ := drift_admissible H.hd
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * M, by linarith, fun n t ω => ?_⟩
  have k := hM (U t ω)
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at k
  obtain ⟨k1, k2, k3, -⟩ := k
  set c := ct n (V t ω - W t ω)
  have hκ : |(2 - κ) / 2 * c| ≤ |c| := by
    rw [abs_mul]
    have : |(2 - κ) / 2| ≤ 1 := abs_le.2 ⟨by linarith [H.κ4], by linarith [H.κ0]⟩
    nlinarith [abs_nonneg c]
  have hc := abs_nonneg c
  have h2 : ∀ a : ℝ, |a| ≤ M → |2 * a| ≤ 2 * M := fun a ha => by rw [abs_mul, abs_two]; linarith
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, bb]
  exact ⟨(abs_add_le _ _).trans (add_le_add (h2 _ k1) hκ), (abs_sub _ _).trans (add_le_add (h2 _ k1) le_rfl), (h2 _ k2).trans (by linarith), k3.trans (by linarith)⟩

/-- A component of the process. -/
theorem Z_proj (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (p : Sz →L[ℝ] ℝ) (t : ℝ≥0) (ω : Ω) :
    p (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω) = p (zs x₀ u) + (∫ r in (0 : ℝ)..t, p (bb κ d W V U n r.toNNReal ω)) + B t ω * p (nz κ) := by
  have h1 : Continuous fun r : ℝ => bb κ d W V U n r.toNNReal ω := (H.bc n ω).comp continuous_real_toNNReal
  unfold Zp Zf
  rw [map_add, map_add, map_smul, smul_eq_mul, p.intervalIntegral_comp_comm (h1.intervalIntegrable _ _)]

theorem U_proj (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (p : St →L[ℝ] ℝ) (t : ℝ≥0) (ω : Ω) :
    p (U t ω) = p u + (∫ r in (0 : ℝ)..t, p (drift d (U r.toNNReal ω))) + W t ω / Real.sqrt 2 * p noise := by
  have h1 : Continuous fun r : ℝ => drift d (U r.toNNReal ω) := (H.dc ω).comp continuous_real_toNNReal
  rw [H.hU ω t, map_add, map_add, map_smul, smul_eq_mul, p.intervalIntegral_comp_comm (h1.intervalIntegrable _ _)]

theorem Z_h (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω).2.2.1 = 2 * (U t ω).2.1 := by
  have h1 := H.Z_proj n (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) t ω
  have h2 := H.U_proj ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) t ω
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', nz, zs, noise, bb, mul_zero, add_zero,
    intervalIntegral.integral_const_mul] at h1 h2
  refine h1.trans ?_
  rw [h2]; ring

theorem Z_L (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω).2.2.2 = (U t ω).2.2.1 := by
  have h1 := H.Z_proj n (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) t ω
  have h2 := H.U_proj (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) t ω
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', nz, zs, noise, bb, mul_zero, add_zero, zero_add,
    H.huL] at h1 h2
  exact h1.trans h2.symm

theorem Z_K (H : Dat κ x₀ d η ε P 𝓕 B W V u U) (n : ℕ) {ω : Ω} {t : ℝ≥0} (ht : ∀ s < t, U s ω ∉ Cc η ε) :
    Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω ∈ Kz (2 * η) (Real.log ε) := by
  obtain ⟨-, h1, h2⟩ := H.in_K ht
  refine ⟨?_, ?_⟩
  · rw [H.Z_h]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [H.Z_L]; exact h2

/-- The integrals of the bounded forces converge. -/
theorem ct_int (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {ω : Ω} (hG : Gd κ x₀ B W V ω) (t : ℝ≥0) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..t, ct n (V r.toNNReal ω - W r.toNNReal ω)) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun r => |Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)|)
    (.of_forall fun n => ?_) (.of_forall fun n => .of_forall fun r _ => abs_ct_le n _) (hG.1 t).abs ?_
  · exact (((continuous_ct n).comp ((H.hVc ω).sub (H.hWc ω))).comp continuous_real_toNNReal).aestronglyMeasurable
  · filter_upwards [hG.2.1] with r hr hrt
    rw [uIoc_of_le t.coe_nonneg] at hrt
    exact ct_lim (hr hrt.1)

/-- The process converges to the true state. -/
theorem Z_lim (H : Dat κ x₀ d η ε P 𝓕 B W V u U) {ω : Ω} (hG : Gd κ x₀ B W V ω) (t : ℝ≥0) :
    Tendsto (fun n => Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω) atTop (𝓝 (Zt W V U t ω)) := by
  have hI := H.ct_int hG t
  have hdr : Continuous fun r : ℝ => (drift d (U r.toNNReal ω)).1 := (H.dc ω).fst.comp continuous_real_toNNReal
  have hcc : ∀ n, Continuous fun r : ℝ => ct n (V r.toNNReal ω - W r.toNNReal ω) := fun n =>
    ((continuous_ct n).comp ((H.hVc ω).sub (H.hWc ω))).comp continuous_real_toNNReal
  have hx := H.U_proj (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) t ω
  simp only [ContinuousLinearMap.coe_fst', noise] at hx
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hx' : 2 * (U t ω).1 = 2 * u.1 + 2 * (∫ r in (0 : ℝ)..t, (drift d (U r.toNNReal ω)).1) - W t ω := by
    rw [hx]; field_simp; ring
  have hV := hG.2.2.1 t
  have hW := hG.2.2.2 t
  refine (Prod.tendsto_iff _ _).2 ⟨?_, (Prod.tendsto_iff _ _).2 ⟨?_, (Prod.tendsto_iff _ _).2 ⟨?_, ?_⟩⟩⟩
  · have e : ∀ n, (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω).1 = 2 * u.1 + 2 * (∫ r in (0 : ℝ)..t, (drift d (U r.toNNReal ω)).1) +
        (2 - κ) / 2 * (∫ r in (0 : ℝ)..t, ct n (V r.toNNReal ω - W r.toNNReal ω)) - Real.sqrt κ * B t ω := fun n => by
      have h1 := H.Z_proj n (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) t ω
      simp only [ContinuousLinearMap.coe_fst', nz, zs, bb] at h1
      refine h1.trans ?_
      rw [intervalIntegral.integral_add ((hdr.const_mul 2).intervalIntegrable _ _) (((hcc n).const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    simp only [e]
    have e2 : (Zt W V U t ω).1 = 2 * u.1 + 2 * (∫ r in (0 : ℝ)..t, (drift d (U r.toNNReal ω)).1) +
        (2 - κ) / 2 * (∫ r in (0 : ℝ)..t, Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)) - Real.sqrt κ * B t ω := by
      simp only [Zt]
      rw [hx', hW]
      rw [show V t ω - x₀ = ∫ r in (0 : ℝ)..t, Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2) by linarith]
      ring
    rw [e2]
    exact ((hI.const_mul _).const_add _).sub_const _
  · have e : ∀ n, (Zp (zs x₀ u) (bb κ d W V U n) (nz κ) B t ω).2.1 = 2 * u.1 - x₀ + 2 * (∫ r in (0 : ℝ)..t, (drift d (U r.toNNReal ω)).1) -
        (∫ r in (0 : ℝ)..t, ct n (V r.toNNReal ω - W r.toNNReal ω)) := fun n => by
      have h1 := H.Z_proj n ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) t ω
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', nz, zs, bb] at h1
      refine h1.trans ?_
      rw [intervalIntegral.integral_sub ((hdr.const_mul 2).intervalIntegrable _ _) ((hcc n).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      ring
    simp only [e]
    have e2 : (Zt W V U t ω).2.1 = 2 * u.1 - x₀ + 2 * (∫ r in (0 : ℝ)..t, (drift d (U r.toNNReal ω)).1) -
        (∫ r in (0 : ℝ)..t, Real.cot ((V r.toNNReal ω - W r.toNNReal ω) / 2)) := by
      simp only [Zt]
      rw [hx']
      linarith
    rw [e2]
    exact hI.const_sub _
  · simp only [H.Z_h]; exact tendsto_const_nhds
  · simp only [H.Z_L]; exact tendsto_const_nhds

end Dat

end IGBlueprint.Lib.N78_Mth
