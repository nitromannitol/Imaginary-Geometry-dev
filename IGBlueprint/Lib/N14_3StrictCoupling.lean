import InteractingSLE.Spec.Sec7.R7PocketCore
import InteractingSLE.Spec.Sec7.PocketCoupling
import IGBlueprint.Lib.N6_3Init

/-!
# Node 14.3 strict route: from pocket chart law (`IsCouplingCharFun`) to conditional SLE law (`κ > 0`)

Replays `InteractingSLE.Sec7.PocketMartLife`'s zero-phase chain (`R7PocketPhase.lean`) with the
exact `0 < k` hypothesis (the `4 < k` hypothesis in `R7PocketPhase.lean` was unused beyond
`0 < k`), combines it with `PocketPhaseMeans.hasPhaseMeansBefore_zero_of_charFun`,
`PocketWord.aux122_isRandomWordEvolution_zeroPhase`, and
`Aux122Disint.IsRandomWordEvolution.exists_ae_condExpKernel`, and packages the direct entry point
from `PocketCoupling.PocketChartLaw` via `PocketCoupling.pocketCouplingClause_of_chartLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open QuantumZipper (H fwdHull)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_3Strict

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketMartLife
open InteractingSLE.MartChar InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.PhaseSel
open InteractingSLE.Sec7.PhaseSelFull InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketAdapt

/-! ### Zero-phase `Aux. lemma 125` chain for every `0 < k` -/

section ZeroPhasePos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {nL nR : ℕ}
  {k : ℝ} {ρL : Fin (nL + 1) → ℝ} {ρR : Fin (nR + 1) → ℝ} {W : ℝ≥0 → Ω → ℝ} {T : Ω → WithTop ℝ≥0}
  {xL : Ω → Fin (nL + 1) → ℝ} {xR : Ω → Fin (nR + 1) → ℝ} {σ : Ω → ℝ≥0}

theorem martingale_martProc_stop_zeroPhase_pos [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (hk0 : 0 < k)
    (hW0 : ∀ ω, W 0 ω = 0) (hWc : ∀ ω, ContinuousOn (W · ω) {t | (t : WithTop ℝ≥0) < T ω})
    {Wk : ℝ≥0 → Ω → ℝ} (hWka : StronglyAdapted 𝓕 Wk)
    (hWk : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < T ω → Wk t ω = W t ω)
    (hxLm : Measurable[𝓕 0] xL) (hxRm : Measurable[𝓕 0] xR)
    (hM : HasPhaseMeansBefore k ρL ρR P 𝓕 W xL xR (fun _ _ => 0) T)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσT : ∀ ω, (σ ω : WithTop ℝ≥0) < T ω)
    {N : ℕ} (hσN : ∀ ω, σ ω ≤ N)
    (hbd : ∀ ω, 0 < σ ω → ∀ t ≤ σ ω, absSum W (jointV (geomLW W xL) (geomRW W xR)) t ω ≤ N) :
    Martingale (fun t ω => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR))
        (min t (σ ω)) ω) 𝓕 P ∧
      Martingale (fun t ω => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR))
        (min t (σ ω)) ω ^ 2 - k * ((min t (σ ω) : ℝ≥0) : ℝ)) 𝓕 P := by
  obtain ⟨A, hA0, hAae, hloc⟩ := exists_aux122_stop_zeroPhase (P := P) hk0 hWc hM hσ hσT
  have hA : MeasurableSet A := 𝓕.le 0 _ hA0
  set W' := stopW W σ with hW'def
  set VL' := geomLW W' xL with hVL'def
  set VR' := geomRW W' xR with hVR'def
  set ρ := jointρ ρL ρR with hρ
  set V' := jointV VL' VR' with hV'def
  have hWc' : ∀ ω, Continuous (W' · ω) := continuous_stopW hWc hσT
  have hW0' : ∀ ω, W' 0 ω = 0 := fun ω => (stopW_of_le zero_le).trans (hW0 ω)
  have hWa' : StronglyAdapted 𝓕 W' := stronglyAdapted_stopW hWka hWk hWc hσ hσT
  have hVLa' : ∀ i, StronglyAdapted 𝓕 (VL' i) := stronglyAdapted_geomLW hWa' hWc' hxLm
  have hVRa' : ∀ j, StronglyAdapted 𝓕 (VR' j) := stronglyAdapted_geomRW hWa' hWc' hxRm
  have hVc' : ∀ j ω, Continuous fun t => V' j t ω := fun j ω => by
    cases j with
    | inl i => exact (isForcePath_geomLW hWc' xL ω i).1
    | inr j => exact (isForcePath_geomRW hWc' xR ω j).1
  have hVa' : ∀ j, StronglyAdapted 𝓕 (V' j) := fun j => by
    cases j with
    | inl i => exact hVLa' i
    | inr j => exact hVRa' j
  have hbd' : ∀ ω, 0 < σ ω → ∀ t ≤ σ ω, absSum W' V' t ω ≤ N := fun ω h0 t ht => by
    have e : absSum W' V' t ω = absSum W (jointV (geomLW W xL) (geomRW W xR)) t ω := by
      simp only [absSum, hW'def, stopW_of_le ht]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases j with
      | inl i =>
        show |geomLW (stopW W σ) xL i t ω| = |geomLW W xL i t ω|
        rw [geomLW_stopW hWc hσT ht i]
      | inr j =>
        show |geomRW (stopW W σ) xR j t ω| = |geomRW W xR j t ω|
        rw [geomRW_stopW hWc hσT ht j]
    rw [e]; exact hbd ω h0 t ht
  have hll : ∀ ω, lifeLocN W' V' (fun ω => (σ ω : WithTop ℝ≥0)) (N + 1) ω = σ ω := fun ω => by
    have h := lifeLoc_eq_of_le hWc' hVc' hσN hbd' ω
    rw [← coe_lifeLocN] at h
    exact WithTop.coe_le_coe.1 h.le |>.antisymm (WithTop.coe_le_coe.1 h.ge)
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => martProc ρ W' V' (min t (σ ω)) ω with hYdef
  set Y2 : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω ^ 2 - k * ((min t (σ ω) : ℝ≥0) : ℝ) with hY2def
  have e1 : (fun t ω => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) (min t (σ ω)) ω) = Y :=
    funext fun t => funext fun ω => martProc_stopW hWc hσT (min_le_right _ _)
  have e2 : (fun t ω => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) (min t (σ ω)) ω ^ 2
      - k * ((min t (σ ω) : ℝ≥0) : ℝ)) = Y2 := by
    funext t ω
    exact congrArg (fun x => x ^ 2 - k * ((min t (σ ω) : ℝ≥0) : ℝ)) (martProc_stopW hWc hσT (min_le_right t (σ ω)))
  rw [e1, e2]
  have hMa : StronglyAdapted 𝓕 (martProc ρ W' V') := stronglyAdapted_martProc hWa' hVa'
  have hMc : ∀ ω, Continuous fun t => martProc ρ W' V' t ω := continuous_martProc hWc' hVc'
  have hYa : StronglyAdapted 𝓕 Y := fun t =>
    (PhaseSelAdapt.measurable_stopped_value hσ hMa (fun ω => (hMc ω).continuousOn) t).stronglyMeasurable
  have hmin := PhaseSelAdapt.measurable_min_coe hσ
  have hY2a : StronglyAdapted 𝓕 Y2 := fun t =>
    (((hYa t).measurable.pow_const 2).sub (measurable_const.mul (hmin t))).stronglyMeasurable
  have hYb : ∀ t ω, |Y t ω| ≤ 2 * (N + 1 : ℕ) + (∑ j, |ρ j|) * (N + 1 : ℕ) := fun t ω => by
    have h := abs_martProc_lifeLocN_le (ρ := ρ) (T := fun ω => (σ ω : WithTop ℝ≥0)) hWc' hVc' (N + 1) t ω
    rwa [hll ω] at h
  have hYi : ∀ t, Integrable (Y t) P := fun t =>
    Integrable.of_bound ((hYa t).mono (𝓕.le t)).aestronglyMeasurable _ (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hYb t ω)
  have hσb : ∀ t ω, |((min t (σ ω) : ℝ≥0) : ℝ)| ≤ N := fun t ω => by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast (min_le_right _ _).trans (hσN ω)
  have hY2i : ∀ t, Integrable (Y2 t) P := fun t => by
    refine Integrable.of_bound ((hY2a t).mono (𝓕.le t)).aestronglyMeasurable
      ((2 * (N + 1 : ℕ) + (∑ j, |ρ j|) * (N + 1 : ℕ)) ^ 2 + |k| * N) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hYb t ω) 2
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hσb t ω) (abs_nonneg _)
  have hY0 : ∀ ω, σ ω = 0 → ∀ t, Y t ω = 0 := fun ω h0 t => by
    simp only [hYdef, h0, min_eq_right (zero_le : (0 : ℝ≥0) ≤ t), martProc, martValue, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hY20 : ∀ ω, σ ω = 0 → ∀ t, Y2 t ω = 0 := fun ω h0 t => by
    simp only [hY2def, hY0 ω h0 t, h0, min_eq_right (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero, mul_zero,
      sub_zero]; norm_num
  have hoff : ∀ᵐ ω ∂P, ω ∉ A → σ ω = 0 := by
    filter_upwards [hAae] with ω hω hωA
    by_contra h
    exact hωA (hω (pos_iff_ne_zero.2 h))
  by_cases h0 : P A = 0
  · have hnA : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
    have hz : ∀ᵐ ω ∂P, σ ω = 0 := by filter_upwards [hnA, hoff] with ω h1 h2 using h2 h1
    have hz1 : ∀ t, Y t =ᵐ[P] (0 : ℝ≥0 → Ω → ℝ) t := fun t => by
      filter_upwards [hz] with ω hω using hY0 ω hω t
    have hz2 : ∀ t, Y2 t =ᵐ[P] (0 : ℝ≥0 → Ω → ℝ) t := fun t => by
      filter_upwards [hz] with ω hω using hY20 ω hω t
    have h00 : Martingale (0 : ℝ≥0 → Ω → ℝ) 𝓕 P := martingale_zero _ _ _
    exact ⟨⟨hYa, fun i j hij => (condExp_congr_ae (hz1 j)).trans ((h00.2 i j hij).trans (hz1 i).symm)⟩,
      ⟨hY2a, fun i j hij => (condExp_congr_ae (hz2 j)).trans ((h00.2 i j hij).trans (hz2 i).symm)⟩⟩
  have hQ : IsProbabilityMeasure (condSub P A) := isProbabilityMeasure_condSub hA h0
  have hMM := martingale_martProc_lifeLoc (P := condSub P A) (𝓕 := subFilt 𝓕 A) (ρL := ρL) (ρR := ρR)
    (W := fun t (ω : A) => W' t ω) (VL := fun i t (ω : A) => VL' i t ω) (VR := fun j t (ω : A) => VR' j t ω)
    hk0 (fun ω => hW0' ω) (fun ω => hWc' ω) (stronglyAdapted_sub hWa') (fun i => stronglyAdapted_sub (hVLa' i))
    (fun j => stronglyAdapted_sub (hVRa' j)) (fun ω t i => geomLW_le hWc' xL ω t i)
    (fun ω t j => le_geomRW hWc' xR ω t j) (fun ω i => isForcePath_geomLW hWc' xL ω i)
    (fun ω j => isForcePath_geomRW hWc' xR ω j) (isStoppingTime_sub hσ) (hloc h0) (N + 1)
  have hjV : (jointV (fun i t (ω : A) => VL' i t ω) (fun j t (ω : A) => VR' j t ω)) =
      fun j t (ω : A) => V' j t ω := funext fun j => by cases j <;> rfl
  rw [hjV] at hMM
  have hllA : ∀ ω : A, lifeLocN (fun t (ω : A) => W' t ω) (fun j t (ω : A) => V' j t ω)
      (fun ω : A => (σ ω : WithTop ℝ≥0)) (N + 1) ω = σ ω := fun ω => by
    have h := lifeLoc_eq_of_le (W := fun t (ω : A) => W' t ω) (V := fun j t (ω : A) => V' j t ω)
      (σ := fun ω : A => σ ω) (fun ω => hWc' ω) (fun j ω => hVc' j ω) (fun ω => hσN ω)
      (fun ω h0 t ht => hbd' ω h0 t ht) ω
    rw [← coe_lifeLocN] at h
    exact WithTop.coe_le_coe.1 h.le |>.antisymm (WithTop.coe_le_coe.1 h.ge)
  have hs1 : stoppedProcess (martProc ρ (fun t (ω : A) => W' t ω) fun j t (ω : A) => V' j t ω)
      (lifeLoc (fun t (ω : A) => W' t ω) (fun j t (ω : A) => V' j t ω) (fun ω : A => (σ ω : WithTop ℝ≥0)) (N + 1)) =
      fun t (ω : A) => Y t ω := by
    funext t ω; rw [stoppedProcess_lifeLoc, hllA ω]; rfl
  have hs2 : stoppedProcess (fun t (ω : A) => martProc ρ (fun t (ω : A) => W' t ω)
      (fun j t (ω : A) => V' j t ω) t ω ^ 2 - k * t)
      (lifeLoc (fun t (ω : A) => W' t ω) (fun j t (ω : A) => V' j t ω) (fun ω : A => (σ ω : WithTop ℝ≥0)) (N + 1)) =
      fun t (ω : A) => Y2 t ω := by
    funext t ω; rw [stoppedProcess_lifeLoc, hllA ω]; rfl
  rw [hs1, hs2] at hMM
  refine ⟨martingale_of_martingale_sub hA0 h0 hYa hYi ?_ hMM.1,
    martingale_of_martingale_sub hA0 h0 hY2a hY2i ?_ hMM.2⟩
  · filter_upwards [hoff] with ω hω hωA t
    rw [hY0 ω (hω hωA) t, hY0 ω (hω hωA) 0]
  · filter_upwards [hoff] with ω hω hωA t
    rw [hY20 ω (hω hωA) t, hY20 ω (hω hωA) 0]

theorem ae_isWordEntrance_stop_zeroPhase_pos [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (hk0 : 0 < k)
    (hsL : ∀ m : Fin (nL + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρL i)
    (hsR : ∀ m : Fin (nR + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρR i)
    (hW0 : ∀ ω, W 0 ω = 0) (hWc : ∀ ω, ContinuousOn (W · ω) {t | (t : WithTop ℝ≥0) < T ω})
    {Wk : ℝ≥0 → Ω → ℝ} (hWka : StronglyAdapted 𝓕 Wk)
    (hWk : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < T ω → Wk t ω = W t ω)
    (hxLm : Measurable[𝓕 0] xL) (hxRm : Measurable[𝓕 0] xR)
    (hseedL : ∀ ω, xL ω 0 = 0) (hseedR : ∀ ω, xR ω 0 = 0)
    (hxLi : ∀ ω, Antitone (xL ω)) (hxRi : ∀ ω, Monotone (xR ω))
    (hM : HasPhaseMeansBefore k ρL ρR P 𝓕 W xL xR (fun _ _ => 0) T)
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσT : ∀ ω, (σ ω : WithTop ℝ≥0) < T ω) :
    ∀ᵐ ω ∂P, Aux117.IsWordEntrance k (xL ω) (xR ω) ρL ρR (W · ω) (fun i t => geomLW W xL i t ω)
      (fun j t => geomRW W xR j t ω)
      (fun t => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) t ω / Real.sqrt k) (σ ω) := by
  obtain ⟨A, hA0, hAae, hloc⟩ := exists_aux122_stop_zeroPhase (P := P) hk0 hWc hM hσ hσT
  have hA : MeasurableSet A := 𝓕.le 0 _ hA0
  set W' := stopW W σ with hW'def
  have hWc' : ∀ ω, Continuous (W' · ω) := continuous_stopW hWc hσT
  have hW0' : ∀ ω, W' 0 ω = 0 := fun ω => (stopW_of_le zero_le).trans (hW0 ω)
  have hWa' : StronglyAdapted 𝓕 W' := stronglyAdapted_stopW hWka hWk hWc hσ hσT
  have hxL0 : ∀ ω i, xL ω i ≤ 0 := fun ω i => (hxLi ω (Fin.zero_le i)).trans_eq (hseedL ω)
  have hxR0 : ∀ ω j, 0 ≤ xR ω j := fun ω j => (hseedR ω).symm.trans_le (hxRi ω (Fin.zero_le j))
  have hL0 : ∀ ω i, geomLW W xL i 0 ω = xL ω i := fun ω i => by
    rw [← geomLW_stopW hWc hσT zero_le i, geomLW_zero hWc' hW0' (hxL0 ω i)]
  have hR0 : ∀ ω j, geomRW W xR j 0 ω = xR ω j := fun ω j => by
    rw [← geomRW_stopW hWc hσT zero_le j, geomRW_zero hWc' hW0' (hxR0 ω j)]
  have hzero : ∀ ω, σ ω = 0 → Aux117.IsWordEntrance k (xL ω) (xR ω) ρL ρR (W · ω) (fun i t => geomLW W xL i t ω)
      (fun j t => geomRW W xR j t ω)
      (fun t => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) t ω / Real.sqrt k) (σ ω) :=
    fun ω h0 => by rw [h0, ENNReal.coe_zero]; exact isWordEntrance_zero (hW0 ω) (hL0 ω) (hR0 ω)
  have hconv : ∀ ω, Aux117.IsWordEntrance k (fun i => geomLW W' xL i 0 ω) (fun j => geomRW W' xR j 0 ω) ρL ρR
      (W' · ω) (fun i t => geomLW W' xL i t ω) (fun j t => geomRW W' xR j t ω)
      (fun t => martProc (jointρ ρL ρR) W' (jointV (geomLW W' xL) (geomRW W' xR)) t ω / Real.sqrt k) (σ ω) →
      Aux117.IsWordEntrance k (xL ω) (xR ω) ρL ρR (W · ω) (fun i t => geomLW W xL i t ω)
        (fun j t => geomRW W xR j t ω)
        (fun t => martProc (jointρ ρL ρR) W (jointV (geomLW W xL) (geomRW W xR)) t ω / Real.sqrt k) (σ ω) := by
    intro ω h
    have e1 : (fun i => geomLW W' xL i 0 ω) = xL ω := funext fun i => by
      rw [geomLW_stopW hWc hσT zero_le i, hL0 ω i]
    have e2 : (fun j => geomRW W' xR j 0 ω) = xR ω := funext fun j => by
      rw [geomRW_stopW hWc hσT zero_le j, hR0 ω j]
    rw [e1, e2] at h
    refine isWordEntrance_congr_le h (fun t ht => (stopW_of_le (ENNReal.coe_le_coe.1 ht)).symm)
      (fun t ht i => (geomLW_stopW hWc hσT (ENNReal.coe_le_coe.1 ht) i).symm)
      (fun t ht j => (geomRW_stopW hWc hσT (ENNReal.coe_le_coe.1 ht) j).symm) (fun t ht => ?_)
    rw [martProc_stopW hWc hσT (ENNReal.coe_le_coe.1 ht.le)]
  have hoff : ∀ᵐ ω ∂P, ω ∉ A → σ ω = 0 := by
    filter_upwards [hAae] with ω hω hωA
    by_contra h
    exact hωA (hω (pos_iff_ne_zero.2 h))
  by_cases h0 : P A = 0
  · have hnA : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hnA, hoff] with ω h1 h2 using hzero ω (h2 h1)
  have hQ : IsProbabilityMeasure (condSub P A) := isProbabilityMeasure_condSub hA h0
  have hVLa' := stronglyAdapted_geomLW hWa' hWc' hxLm
  have hVRa' := stronglyAdapted_geomRW hWa' hWc' hxRm
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓦, B, -, -, hBeq, hae⟩ := PhaseSelFull.exists_isWordEntrance_before
    (P := condSub P A) (𝓕 := subFilt 𝓕 A) (ρL := ρL) (ρR := ρR)
    (W := fun t (ω : A) => W' t ω) (VL := fun i t (ω : A) => geomLW W' xL i t ω)
    (VR := fun j t (ω : A) => geomRW W' xR j t ω) hk0 (fun ω => hW0' ω) (fun ω => hWc' ω)
    (stronglyAdapted_sub hWa') (fun i => stronglyAdapted_sub (hVLa' i)) (fun j => stronglyAdapted_sub (hVRa' j))
    (fun ω t i => geomLW_le hWc' xL ω t i) (fun ω t j => le_geomRW hWc' xR ω t j)
    (fun ω i => isForcePath_geomLW hWc' xL ω i) (fun ω j => isForcePath_geomRW hWc' xR ω j)
    (fun ω i => antitone_geomLW hWc' xL ω i) (fun ω j => monotone_geomRW hWc' xR ω j)
    (fun ω t => antitone_index_geomLW hWc' (hxLi ω) t) (fun ω t => monotone_index_geomRW hWc' (hxRi ω) t)
    (fun ω i j s t hst => geomLW_merge hWc' xL ω i j s t hst) (fun ω i j s t hst => geomRW_merge hWc' xR ω i j s t hst)
    (fun ω t ht i j => geom_sep hWc' xL xR ω t ht i j) (isStoppingTime_sub hσ) (hloc h0)
  have hjV : (jointV (fun i t (ω : A) => geomLW W' xL i t ω) (fun j t (ω : A) => geomRW W' xR j t ω)) =
      fun j t (ω : A) => jointV (geomLW W' xL) (geomRW W' xR) j t ω := funext fun j => by cases j <;> rfl
  set R : Ω → Prop := fun ω => Aux117.IsWordEntrance k (fun i => geomLW W' xL i 0 ω)
      (fun j => geomRW W' xR j 0 ω) ρL ρR (W' · ω) (fun i t => geomLW W' xL i t ω)
      (fun j t => geomRW W' xR j t ω)
      (fun t => martProc (jointρ ρL ρR) W' (jointV (geomLW W' xL) (geomRW W' xR)) t ω / Real.sqrt k)
      (σ ω) with hRdef
  have h1 : ∀ᵐ p ∂((condSub P A).prod P₀), R (p.1 : Ω) := by
    filter_upwards [hae] with p hp
    have hcol : ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < (σ (p.1 : Ω) : ℝ≥0∞) →
        Aux117.ColliderNe ρL (fun t => W' t (p.1 : Ω)) (fun i t => geomLW W' xL i t (p.1 : Ω)) u ∧
          Aux117.ColliderNe ρR (fun t => W' t (p.1 : Ω)) (fun j t => geomRW W' xR j t (p.1 : Ω)) u :=
      fun u _ _ => Aux117.colliderNe_of_not_thresholdCondition (not_thresholdCondition_of_partialSums
        (antitone_index_geomLW hWc' (hxLi _) u) (fun i => geomLW_le hWc' xL _ u i)
        (monotone_index_geomRW hWc' (hxRi _) u) (fun j => le_geomRW hWc' xR _ u j) hsL hsR)
    have hE := hp (σ (p.1 : Ω) : ℝ≥0∞) le_rfl hcol
    refine PhaseSelFull.IsWordEntrance.congr_b hE fun t ht => ?_
    rw [hBeq p t (WithTop.coe_le_coe.2 (ENNReal.coe_le_coe.1 ht.le)), hjV]; rfl
  have h2 := ae_of_ae_condSub (p := R) hA (ae_of_ae_prod_fst (p := fun ω : A => R ω) h1)
  filter_upwards [h2, hoff] with ω h3 h4
  by_cases hωA : ω ∈ A
  · exact hconv ω (h3 hωA)
  · exact hzero ω (h4 hωA)

theorem ae_capLife_eq_top_of_hasPhaseMeans_zeroPhase_pos [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (hk0 : 0 < k)
    (hsL : ∀ m : Fin (nL + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρL i)
    (hsR : ∀ m : Fin (nR + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρR i)
    {γ : Ω → ℝ → ℂ} (hγ : ∀ ω, IsDrivenCurve (γ ω))
    (hunb : ∀ ω (M : ℝ), ∃ u, 0 ≤ u ∧ γ ω u ∈ H ∧ M < ‖γ ω u‖)
    (hpre : IsPrefixAdapted 𝓕 γ) (hxLm : Measurable[𝓕 0] xL) (hxRm : Measurable[𝓕 0] xR)
    (hseedL : ∀ ω, xL ω 0 = 0) (hseedR : ∀ ω, xR ω 0 = 0)
    (hxLi : ∀ ω, Antitone (xL ω)) (hxRi : ∀ ω, Monotone (xR ω))
    (hM : HasPhaseMeansBefore k ρL ρR P 𝓕 (fun t ω => segDriver (γ ω) t) xL xR (fun _ _ => 0)
      (fun ω => capLife (γ ω))) :
    ∀ᵐ ω ∂P, capLife (γ ω) = ⊤ := by
  set W' : ℝ≥0 → Ω → ℝ := fun t ω => segDriver (γ ω) t with hW'def
  have hWc : ∀ ω, ContinuousOn (W' · ω) {t | (t : WithTop ℝ≥0) < capLife (γ ω)} := fun ω =>
    (hγ ω).segDriver_spec.2.1
  have hW0 : ∀ ω, W' 0 ω = 0 := fun ω => (hγ ω).segDriver_spec.1
  obtain ⟨τ, hτ, hτT, hτm, hτex, hτN, hτb⟩ := exists_announcing_coords hγ hunb hpre hxLm hxRm
  set ρ := jointρ ρL ρR with hρdef
  set V := jointV (geomLW W' xL) (geomRW W' xR) with hVdef
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hmart := fun m => martingale_martProc_stop_zeroPhase_pos (P := P) (σ := τ m) (N := m) hk0 hW0 hWc
    (stronglyAdapted_killAt_segDriver hγ hpre) (fun ω t ht => killAt_segDriver_of_lt ht) hxLm hxRm hM (hτ m)
    (hτT m) (hτN m) (hτb m)
  have hEnt : ∀ᵐ ω ∂P, Aux117.IsWordEntrance k (xL ω) (xR ω) ρL ρR (segDriver (γ ω))
      (fun i t => geomLW W' xL i t ω) (fun j t => geomRW W' xR j t ω)
      (fun t => martProc ρ W' V t ω / Real.sqrt k) (capLife (γ ω)) := by
    have h := fun m => ae_isWordEntrance_stop_zeroPhase_pos (P := P) (σ := τ m) hk0 hsL hsR hW0 hWc
      (stronglyAdapted_killAt_segDriver hγ hpre) (fun ω t ht => killAt_segDriver_of_lt ht) hxLm hxRm
      hseedL hseedR hxLi hxRi hM (hτ m) (hτT m)
    filter_upwards [ae_all_iff.2 h] with ω hω
    refine isWordEntrance_of_forall (Tm := fun m => (τ m ω : ℝ≥0∞)) hω fun t ht => ?_
    obtain ⟨t', htt', ht'T⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨m, hm⟩ := hτex ω t' ht'T
    exact ⟨m, htt'.trans_le (ENNReal.coe_le_coe.2 hm)⟩
  have hFPP : ∀ᵐ ω ∂P, Aux125.IsForcePathPre (xL ω) (xR ω) ρL ρR (segDriver (γ ω))
      (fun i t => geomLW W' xL i t ω) (fun j t => geomRW W' xR j t ω) (capLife (γ ω)) := by
    filter_upwards [hEnt] with ω hE
    exact isForcePathPre_of_isWordEntrance hE fun t ht => not_thresholdCondition_of_partialSums
      (hE.antitone_vL t ht) (hE.vL_le_w t ht) (hE.monotone_vR t ht) (hE.w_le_vR t ht) hsL hsR
  refine ae_capLife_eq_top_of_martProc_ae (a := k) (VL := geomLW W' xL) (VR := geomRW W' xR) hγ hunb hk0
    hFPP (sum_ne_neg_two_of_partialSums hsL) (sum_ne_neg_two_of_partialSums hsR) (σ := τ) hτ
    (fun m ω => hτT m ω) hτm (fun ω t ht => hτex ω t ht)
    (fun ω => (continuousOn_martProc_of_lt hWc ρ xL xR ω).div_const _) (fun m => ?_) (fun m => ?_) (fun m => ?_)
  · refine ⟨(2 * m + (∑ j, |ρ j|) * m) / Real.sqrt k, fun ω t ht => ?_⟩
    have hC : 0 ≤ 2 * (m : ℝ) + (∑ j, |ρ j|) * m := by positivity
    rw [abs_div, abs_of_pos hsk]
    refine div_le_div_of_nonneg_right ?_ hsk.le
    rcases (zero_le : (0 : ℝ≥0) ≤ τ m ω).eq_or_lt with h0 | h0
    · have ht0 : t = 0 := le_antisymm (ht.trans h0.ge) zero_le
      subst ht0
      simp only [martProc, martValue, sub_self, mul_zero, Finset.sum_const_zero, add_zero, abs_zero]
      exact hC
    · exact abs_martProc_le (hτb m ω h0 t ht) (hτb m ω h0 0 zero_le)
  · have e : (fun t ω => martProc ρ W' V (min t (τ m ω)) ω / Real.sqrt k) =
        (Real.sqrt k)⁻¹ • fun t ω => martProc ρ W' V (min t (τ m ω)) ω := by
      funext t ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact (hmart m).1.smul _
  · have e : (fun t ω => (martProc ρ W' V (min t (τ m ω)) ω / Real.sqrt k) ^ 2 - ((min t (τ m ω) : ℝ≥0) : ℝ)) =
        k⁻¹ • fun t ω => martProc ρ W' V (min t (τ m ω)) ω ^ 2 - k * ((min t (τ m ω) : ℝ≥0) : ℝ) := by
      funext t ω; simp only [Pi.smul_apply, smul_eq_mul]; rw [div_pow, Real.sq_sqrt hk0.le]; field_simp
    rw [e]; exact (hmart m).2.smul _

end ZeroPhasePos

/-! ### Conditional `IsIntegratedSLEEvolution` from `IsCouplingCharFun` (`0 < κ`) -/

/-- **Conditional integrated `SLE_κ(xL; xR; ρL; ρR)` evolution given `𝓔` for every `0 < κ`.**
Given a standard Borel probability space with initial σ-algebra `𝓔`, a driven curve `γ`,
`𝓔`-measurable ordered marks `(xL, xR)` with seeds `0`, legal weights `(ρL, ρR)`, and a field `X`
satisfying `MartMeans.IsCouplingCharFun` in `usualAugmentation (prefixFilt 𝓔 h𝓔 γ hm) P`,
the canonical driver `segDriver (γ ω)` has infinite relative lifetime almost surely and, under
almost every conditional law `condExpKernel P 𝓔 ω₀`, agrees off a null set with an integrated
`SLE_κ(xL ω₀; xR ω₀; ρL; ρR)` evolution with lifetime `∞`. -/
theorem exists_ae_isIntegratedSLEEvolution_of_charFun_pos {κ : ℝ} (hκ : 0 < κ)
    {nL nR : ℕ} {ρL : Fin (nL + 1) → ℝ} {ρR : Fin (nR + 1) → ℝ}
    (hsL : ∀ m : Fin (nL + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρL i)
    (hsR : ∀ m : Fin (nR + 1), -2 < ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), ρR i)
    {Ω : Type} {𝓔 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓔 : 𝓔 ≤ mΩ)
    {γ : Ω → ℝ → ℂ} (hγ : ∀ ω, IsDrivenCurve (γ ω))
    (hγm : ∀ u : ℝ, 0 ≤ u → Measurable[mΩ] fun ω => γ ω u)
    (hunb : ∀ ω (M : ℝ), ∃ u, 0 ≤ u ∧ γ ω u ∈ H ∧ M < ‖γ ω u‖)
    {xL : Ω → Fin (nL + 1) → ℝ} {xR : Ω → Fin (nR + 1) → ℝ}
    (hxLm : Measurable[𝓔] xL) (hxRm : Measurable[𝓔] xR)
    (hseedL : ∀ ω, xL ω 0 = 0) (hseedR : ∀ ω, xR ω 0 = 0)
    (hxLi : ∀ ω, Antitone (xL ω)) (hxRi : ∀ ω, Monotone (xR ω))
    {X : Ω → DistOn upperHalfPlaneOpens}
    (hint : ∀ φ : TestOn upperHalfPlaneOpens, Integrable (fun ω => X ω φ) P)
    (hcf : Coupling.MartMeans.IsCouplingCharFun κ ρL ρR P
      (usualAugmentation (prefixFilt 𝓔 h𝓔 γ fun r n k => PocketMeas.measurableSet_prefixEvent hγ hγm r n k) P)
      (fun t ω => segDriver (γ ω) t) (geomLW (fun t ω => segDriver (γ ω) t) xL)
      (geomRW (fun t ω => segDriver (γ ω) t) xR) (fun ω => capLife (γ ω)) X) :
    (∀ᵐ ω ∂P, capLife (γ ω) = ⊤) ∧
    ∃ (G : Set Ω) (hGm : MeasurableSet G) (hPG : P G = 1)
      (N : Set G) (𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace G))
      (W' : ℝ≥0 → G → ℝ) (VL' : Fin (nL + 1) → ℝ≥0 → G → ℝ)
      (VR' : Fin (nR + 1) → ℝ≥0 → G → ℝ) (B' : ℝ≥0 → G → ℝ),
      (∀ ω : G, capLife (γ ω) = ⊤) ∧
      MeasurableSet N ∧ (condSub P G) N = 0 ∧
      (∀ ω : G, ω ∉ N → ∀ t, W' t ω = segDriver (γ ω) t) ∧
      letI : StandardBorelSpace G := hGm.standardBorel
      letI : IsProbabilityMeasure (condSub P G) :=
        isProbabilityMeasure_condSub hGm (by rw [hPG]; exact one_ne_zero)
      ∀ᵐ ω₀ : G ∂(condSub P G),
        IsIntegratedSLEEvolution κ (xL ω₀) (xR ω₀) ρL ρR
          (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → Ω) 𝓔) ω₀)
          𝓖 W' VL' VR' B' (fun _ => ⊤) := by
  classical
  have hm : ∀ r n k, MeasurableSet[mΩ] (prefixEvent γ r n k) := fun r n k =>
    PocketMeas.measurableSet_prefixEvent hγ hγm r n k
  set Fp := prefixFilt 𝓔 h𝓔 γ hm with hFp
  set 𝓕 := usualAugmentation Fp P with h𝓕
  have hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓕 0] s := fun s hs h0 =>
    Ito.measurableSet_usualAugmentation_of_null hs h0 0
  have hpre : IsPrefixAdapted 𝓕 γ := isPrefixAdapted_usualAugmentation_prefixFilt h𝓔 hm P
  have h0 : 𝓔 ≤ 𝓕 0 := (le_prefixFilt_zero h𝓔 hm).trans (Ito.le_usualAugmentation _ P 0)
  have hxLm' : Measurable[𝓕 0] xL := hxLm.mono h0 le_rfl
  have hxRm' : Measurable[𝓕 0] xR := hxRm.mono h0 le_rfl
  set W : ℝ≥0 → Ω → ℝ := fun t ω => segDriver (γ ω) t with hWdef
  have hM := PocketPhaseMeans.hasPhaseMeansBefore_zero_of_charFun hnull
    (fun ω => (hγ ω).segDriver_spec.1) (fun ω => PocketPhaseMeans.capLife_pos (hγ ω))
    (fun ω => (hγ ω).segDriver_spec.2.1) (adaptedBefore_segDriver_of_isDrivenCurve hγ hpre)
    (Eventually.of_forall fun ω hfin C => PocketLife.exists_lt_abs_segDriver (hγ ω) (hunb ω) hfin C)
    hxLm' hxRm' hint hcf
  have hae_top : ∀ᵐ ω ∂P, capLife (γ ω) = ⊤ :=
    ae_capLife_eq_top_of_hasPhaseMeans_zeroPhase_pos hκ hsL hsR hγ hunb hpre hxLm' hxRm'
      hseedL hseedR hxLi hxRi hM
  set G : Set Ω := {ω | capLife (γ ω) = ⊤} with hGdef
  have hGm : MeasurableSet G := by
    have e : G = ⋂ n : ℕ, {ω | ((n : ℝ≥0) : ℝ≥0∞) < capLife (γ ω)} := by
      ext ω; simp only [hGdef, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h n; rw [h]; exact ENNReal.coe_lt_top
      · intro h; by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
        exact absurd (h n) (not_lt.2 (by exact_mod_cast hn.le))
    rw [e]
    exact MeasurableSet.iInter fun n => 𝓕.le _ _ (measurableSet_lt_capLife hpre (fun ω => (hγ ω).zero) n)
  have hGc : P Gᶜ = 0 := ae_iff.1 hae_top
  have hPG : P G = 1 := by
    have h1 := measure_union_add_inter (μ := P) (s := G) (t := Gᶜ)
    have h2 : P G + P Gᶜ = P univ := by
      rw [← measure_union disjoint_compl_right hGm.compl, union_compl_self]
    rw [hGc, add_zero, measure_univ] at h2
    exact h2
  have hPG0 : P G ≠ 0 := by rw [hPG]; exact one_ne_zero
  have hG0 : MeasurableSet[𝓕 0] G := by
    have h := (hnull Gᶜ hGm.compl hGc).compl; rwa [compl_compl] at h
  haveI : StandardBorelSpace G := hGm.standardBorel
  haveI : IsProbabilityMeasure (condSub P G) := isProbabilityMeasure_condSub hGm hPG0
  have hlife : ∀ ω : G, capLife (γ ω) = ⊤ := fun ω => ω.2
  set W₂ : ℝ≥0 → G → ℝ := fun t ω => W t ω
  set xL₂ : G → Fin (nL + 1) → ℝ := fun ω => xL ω
  set xR₂ : G → Fin (nR + 1) → ℝ := fun ω => xR ω
  have hW0₂ : ∀ ω, W₂ 0 ω = 0 := fun ω => (hγ ω).segDriver_spec.1
  have hWc₂ : ∀ ω, Continuous fun t => W₂ t ω := fun ω =>
    (hγ ω).continuous_segDriver_of_capLife_eq_top (hlife ω)
  have hWa₂ : StronglyAdapted (subFilt 𝓕 G) W₂ :=
    stronglyAdapted_segDriver_of_capLife_eq_top (fun ω : G => hγ ω) hlife
      (fun r n k => ⟨prefixEvent γ r n k, hpre r n k, rfl⟩)
  have hxLm₂ : Measurable[subFilt 𝓕 G 0] xL₂ := hxLm'.comp (Measurable.of_comap_le le_rfl)
  have hxRm₂ : Measurable[subFilt 𝓕 G 0] xR₂ := hxRm'.comp (Measurable.of_comap_le le_rfl)
  have hVLa₂ := stronglyAdapted_geomLW hWa₂ hWc₂ hxLm₂
  have hVRa₂ := stronglyAdapted_geomRW hWa₂ hWc₂ hxRm₂
  have hWc : ∀ ω, ContinuousOn (W · ω) {t | (t : WithTop ℝ≥0) < capLife (γ ω)} := fun ω =>
    (hγ ω).segDriver_spec.2.1
  set U₀ : Ω → ℝ≥0 → ℂ → ℝ := fun ω t ξ =>
    meanExt κ ρL ρR (W t ω) (fun i => geomLW W xL i t ω) (fun j => geomRW W xR j t ω) ξ
  have hU₀ : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < capLife (γ ω) → IsBoundedHarmonicExtension
      (phaseData κ ρL ρR (fun i => geomLW W xL i t ω - W t ω) (fun j => geomRW W xR j t ω - W t ω) 0)
      (forceJumpSet (fun i => geomLW W xL i t ω - W t ω) (fun j => geomRW W xR j t ω - W t ω)) (U₀ ω t) :=
    fun ω t ht => by
      have h := isBoundedHarmonicExtension_unshift (c := 0) hκ
        (sub_nonpos.2 (geomLW_le_of_lt (hWc ω) ht xL 0))
        (sub_nonneg.2 (le_geomRW_of_lt (hWc ω) ht xR 0))
        (isBoundedHarmonicExtension_meanExt κ (shiftL κ ρL 0) (shiftR κ ρR 0) (W t ω)
          (fun i => geomLW W xL i t ω) (fun j => geomRW W xR j t ω))
      simpa only [shiftL_zero_eq, shiftR_zero_eq, add_zero] using h
  have hmart₂ : ∀ U' : G → ℝ≥0 → ℂ → ℝ, (∀ (ω : G) t, IsBoundedHarmonicExtension
      (phaseData κ ρL ρR (fun i => geomLW W₂ xL₂ i t ω - W₂ t ω)
        (fun j => geomRW W₂ xR₂ j t ω - W₂ t ω) 0)
      (forceJumpSet (fun i => geomLW W₂ xL₂ i t ω - W₂ t ω)
        (fun j => geomRW W₂ xR₂ j t ω - W₂ t ω)) (U' ω t)) →
      ∀ z ∈ H, IsLocalMartingaleBefore (subFilt 𝓕 G) (condSub P G)
        (fun ω => (QuantumZipper.swallowTime (wpath W₂ ω) z : WithTop ℝ≥0))
        (fun t ω => couplingMean κ (wpath W₂ ω) t (U' ω t) z) := by
    intro U' hU' z hz
    set U : Ω → ℝ≥0 → ℂ → ℝ := fun ω t => if h : ω ∈ G then U' ⟨ω, h⟩ t else U₀ ω t
    have hU : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) < capLife (γ ω) → IsBoundedHarmonicExtension
        (phaseData κ ρL ρR (fun i => geomLW W xL i t ω - W t ω)
          (fun j => geomRW W xR j t ω - W t ω) 0)
        (forceJumpSet (fun i => geomLW W xL i t ω - W t ω)
          (fun j => geomRW W xR j t ω - W t ω)) (U ω t) := fun ω t ht => by
      by_cases h : ω ∈ G
      · simp only [U, h, ↓reduceDIte]
        have eL : ∀ i, geomLW W xL i t ω = geomLW W₂ xL₂ i t ⟨ω, h⟩ := fun _ => rfl
        have eR : ∀ j, geomRW W xR j t ω = geomRW W₂ xR₂ j t ⟨ω, h⟩ := fun _ => rfl
        simp only [eL, eR]; exact hU' ⟨ω, h⟩ t
      · simp only [U, h, ↓reduceDIte]; exact hU₀ ω t ht
    have hlm := isLocalMartingaleBefore_sub hG0 hPG0 ((hM U hU).1 z hz)
    have hT : (fun ω : G => min (QuantumZipper.swallowTime (wpath (fun t ω => segDriver (γ ω) t) (ω : Ω)) z)
        (capLife (γ (ω : Ω)))) = fun ω : G => QuantumZipper.swallowTime (wpath W₂ ω) z := by
      funext ω; rw [hlife ω]; exact min_top_right _
    have hEq : (fun (t : ℝ≥0) (ω : G) => couplingMean κ (wpath (fun t ω => segDriver (γ ω) t) (ω : Ω)) (t : ℝ) (U (ω : Ω) t) z) =
        fun (t : ℝ≥0) (ω : G) => couplingMean κ (wpath W₂ ω) (t : ℝ) (U' ω t) z := by
      funext t ω; simp only [U, ω.2, ↓reduceDIte]; rfl
    exact hT ▸ hEq ▸ hlm
  -- Apply `PocketWord.isRandomWordEvolution_of_coupProc` directly on `G`!
  set U₂ : G → ℝ≥0 → ℂ → ℝ := fun ω t =>
    meanExt κ ρL ρR (W₂ t ω) (fun i => geomLW W₂ xL₂ i t ω) (fun j => geomRW W₂ xR₂ j t ω)
  have hU₂ : ∀ (ω : G) t, IsBoundedHarmonicExtension
      (phaseData κ ρL ρR (fun i => geomLW W₂ xL₂ i t ω - W₂ t ω)
        (fun j => geomRW W₂ xR₂ j t ω - W₂ t ω) 0)
      (forceJumpSet (fun i => geomLW W₂ xL₂ i t ω - W₂ t ω)
        (fun j => geomRW W₂ xR₂ j t ω - W₂ t ω)) (U₂ ω t) := fun ω t => by
    have h := isBoundedHarmonicExtension_unshift (c := 0) hκ
      (sub_nonpos.2 (geomLW_le hWc₂ xL₂ ω t 0))
      (sub_nonneg.2 (le_geomRW hWc₂ xR₂ ω t 0))
      (isBoundedHarmonicExtension_meanExt κ (shiftL κ ρL 0) (shiftR κ ρR 0) (W₂ t ω)
        (fun i => geomLW W₂ xL₂ i t ω) (fun j => geomRW W₂ xR₂ j t ω))
    simpa only [shiftL_zero_eq, shiftR_zero_eq, add_zero] using h
  have hEv₀ := PocketWord.isRandomWordEvolution_of_coupProc (P := condSub P G) (𝓕 := subFilt 𝓕 G)
    hκ hW0₂ hWc₂ hWa₂ hVLa₂ hVRa₂
    (fun ω t i => geomLW_le hWc₂ xL₂ ω t i) (fun ω t j => le_geomRW hWc₂ xR₂ ω t j)
    (fun ω i => isForcePath_geomLW hWc₂ xL₂ ω i) (fun ω j => isForcePath_geomRW hWc₂ xR₂ ω j)
    (fun ω i => antitone_geomLW hWc₂ xL₂ ω i) (fun ω j => monotone_geomRW hWc₂ xR₂ ω j)
    (fun ω t => antitone_index_geomLW hWc₂ (hxLi ω) t)
    (fun ω t => monotone_index_geomRW hWc₂ (hxRi ω) t)
    (fun ω i j s t hst => geomLW_merge hWc₂ xL₂ ω i j s t hst)
    (fun ω i j s t hst => geomRW_merge hWc₂ xR₂ ω i j s t hst)
    (fun ω t ht i j => geom_sep hWc₂ xL₂ xR₂ ω t ht i j) (hmart₂ U₂ hU₂)
  -- Identify initial marks `geomLW 0 = xL₂`, `geomRW 0 = xR₂` and `thresholdTime = ⊤` (since partial sums > -2)
  have hL0 : (fun (ω : G) i => geomLW W₂ xL₂ i 0 ω) = xL₂ := funext fun ω => funext fun i =>
    geomLW_zero hWc₂ hW0₂ ((hxLi ω (Fin.zero_le i)).trans_eq (hseedL ω))
  have hR0 : (fun (ω : G) j => geomRW W₂ xR₂ j 0 ω) = xR₂ := funext fun ω => funext fun j =>
    geomRW_zero hWc₂ hW0₂ ((hseedR ω).symm.trans_le (hxRi ω (Fin.zero_le j)))
  have hthr : (fun ω : G => thresholdTime ρL ρR (fun t => W₂ t ω) (fun i t => geomLW W₂ xL₂ i t ω)
      (fun j t => geomRW W₂ xR₂ j t ω)) = fun _ => ⊤ := funext fun ω => by
    unfold thresholdTime
    refine if_neg fun ⟨s, hs⟩ => ?_
    exact not_thresholdCondition_of_partialSums
      (antitone_index_geomLW hWc₂ (hxLi ω) s) (fun i => geomLW_le hWc₂ xL₂ ω s i)
      (monotone_index_geomRW hWc₂ (hxRi ω) s) (fun j => le_geomRW hWc₂ xR₂ ω s j) hsL hsR hs
  rw [hL0, hR0, hthr] at hEv₀
  -- Restrict initial σ-algebra from `subFilt 𝓕 G 0` down to `comap Subtype.val 𝓔`
  have h𝓔le : MeasurableSpace.comap (Subtype.val : G → Ω) 𝓔 ≤ subFilt 𝓕 G 0 :=
    MeasurableSpace.comap_mono h0
  have hxLmG : Measurable[MeasurableSpace.comap (Subtype.val : G → Ω) 𝓔] xL₂ :=
    hxLm.comp (comap_measurable Subtype.val)
  have hxRmG : Measurable[MeasurableSpace.comap (Subtype.val : G → Ω) 𝓔] xR₂ :=
    hxRm.comp (comap_measurable Subtype.val)
  have hEv : Aux122Disint.IsRandomWordEvolution κ (condSub P G)
      (MeasurableSpace.comap (Subtype.val : G → Ω) 𝓔) univ xL₂ xR₂ ρL ρR (subFilt 𝓕 G)
      W₂ (geomLW W₂ xL₂) (geomRW W₂ xR₂)
      (fun t ω => martProc (jointρ ρL ρR) W₂ (jointV (geomLW W₂ xL₂) (geomRW W₂ xR₂)) t ω / Real.sqrt κ)
      (fun _ => ⊤) :=
    hEv₀.mono_sigma h𝓔le (@MeasurableSet.univ G _) hxLmG hxRmG
  obtain ⟨N, 𝓖, W', VL', VR', B', hNm, hN0, hWeq, hae_ev⟩ := hEv.exists_ae_condExpKernel
  refine ⟨hae_top, G, hGm, hPG, N, 𝓖, W', VL', VR', B', hlife, hNm, hN0,
    fun ω hω t => hWeq ω hω (mem_univ ω) t, ?_⟩
  filter_upwards [hae_ev] with ω₀ hω₀
  exact hω₀ (mem_univ ω₀)

end IGBlueprint.Lib.N14_3Strict
