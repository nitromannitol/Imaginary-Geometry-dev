import IGBlueprint.Lib.PrintedP16U1Cur3

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

/-! # The separator chain at a curve filtration, part 4

The declarations of the chain up to `ae_inv_hs` which name the record Markov property, restated
for `CurveMarkov`. The proofs are those of the library. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- The products of the martingale coordinates have the brackets `∫ w w`. -/
theorem Lv_bracket {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (i j : Fin 3) {A : Set (PlanePair p)}
    (hA : MeasurableSet[curFilt p J s] A) :
    ∫ x in A, (Lv p S t x.1 i * Lv p S t x.1 j - Lv p S s x.1 i * Lv p S s x.1 j -
      ∫ v in s..t, wv v x.1 i * wv v x.1 j) ∂J = 0 := by
  have h1 := (lead_moments hJ 1 0 hSs hst hA).2
  have h2 := (lead_moments hJ 0 1 hSs hst hA).2
  have h3 := (lead_moments hJ 1 1 hSs hst hA).2
  have hleD : ∀ α β : ℝ, Integrable (fun x : PlanePair p =>
      leadL p α β S t x.1 ^ 2 - leadL p α β S s x.1 ^ 2 - ∫ v in s..t, leadD α β v x.1) J := by
    intro α β
    have hSt := hSs.trans hst
    have hle := (curFilt p J).le t
    have m1 := (measurable_leadL hJ α β hSt le_rfl).mono hle le_rfl
    have m2 := (measurable_leadL hJ α β hSs hst).mono hle le_rfl
    have m3 := (measurable_leadD_int hJ α β hst).mono hle le_rfl
    refine integrable_bdd hJ (((m1.pow_const 2).sub (m2.pow_const 2)).sub m3)
      (B := ((|α| + |β|) * leadB p S t) ^ 2 + ((|α| + |β|) * leadB p S t) ^ 2 +
        (2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s|) fun x => ?_
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β hSt le_rfl x.1) 2
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β hSs hst x.1) 2
    · rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [uIoc_of_le hst] at hv
      exact abs_leadD_le α β hv.2 x.1
  have hci : ∀ (α β : ℝ) (e : PlaneRay), IntervalIntegrable (leadD α β · e) volume s t :=
    fun α β e => (continuous_leadD α β e).intervalIntegrable _ _
  have h12 : ∫ x in A, (Lv p S t x.1 0 * Lv p S t x.1 1 - Lv p S s x.1 0 * Lv p S s x.1 1 -
      ∫ v in s..t, wv v x.1 0 * wv v x.1 1) ∂J = 0 := by
    have e : ∀ x : PlanePair p, Lv p S t x.1 0 * Lv p S t x.1 1 - Lv p S s x.1 0 * Lv p S s x.1 1 -
        ∫ v in s..t, wv v x.1 0 * wv v x.1 1 = (1 / 2) *
          ((leadL p 1 1 S t x.1 ^ 2 - leadL p 1 1 S s x.1 ^ 2 - ∫ v in s..t, leadD 1 1 v x.1) -
          (leadL p 1 0 S t x.1 ^ 2 - leadL p 1 0 S s x.1 ^ 2 - ∫ v in s..t, leadD 1 0 v x.1) -
          (leadL p 0 1 S t x.1 ^ 2 - leadL p 0 1 S s x.1 ^ 2 - ∫ v in s..t, leadD 0 1 v x.1)) := by
      intro x
      have e1 : ∫ v in s..t, wv v x.1 0 * wv v x.1 1 = (1 / 2) * ((∫ v in s..t, leadD 1 1 v x.1) -
          (∫ v in s..t, leadD 1 0 v x.1) - ∫ v in s..t, leadD 0 1 v x.1) := by
        rw [← intervalIntegral.integral_sub (hci 1 1 _) (hci 1 0 _),
          ← intervalIntegral.integral_sub ((hci 1 1 _).sub (hci 1 0 _)) (hci 0 1 _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [wv, leadD, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1]
      simp only [Lv, leadL, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [e]
    have i1 := integral_sub (μ := J.restrict A) ((hleD 1 1).sub (hleD 1 0)).integrableOn
      (hleD 0 1).integrableOn
    have i2 := integral_sub (μ := J.restrict A) (hleD 1 1).integrableOn (hleD 1 0).integrableOn
    simp only [Pi.sub_apply] at i1
    rw [integral_const_mul, i1, i2, h1, h2, h3]
    ring
  have h21 : ∫ x in A, (Lv p S t x.1 1 * Lv p S t x.1 0 - Lv p S s x.1 1 * Lv p S s x.1 0 -
      ∫ v in s..t, wv v x.1 1 * wv v x.1 0) ∂J = 0 := by
    rw [← h12]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_comm]
  have hz : ∀ (r : ℝ) (e : PlaneRay), Lv p S r e 2 = 0 := fun _ _ => rfl
  have hw : ∀ (r : ℝ) (e : PlaneRay), wv r e 2 = 0 := fun _ _ => rfl
  fin_cases i <;> fin_cases j
  · rw [← h2]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Lv p S t x.1 0 * Lv p S t x.1 0 - Lv p S s x.1 0 * Lv p S s x.1 0 -
      (∫ v in s..t, wv v x.1 0 * wv v x.1 0) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · exact h12
  · simp [hz, hw]
  · exact h21
  · rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Lv p S t x.1 1 * Lv p S t x.1 1 - Lv p S s x.1 1 * Lv p S s x.1 1 -
      (∫ v in s..t, wv v x.1 1 * wv v x.1 1) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- **The Itô data of `(2 eᵗ sg, t)`.** -/
theorem ito_base (S : ℝ) (T : ℝ≥0) : ∃ K, ItoData J (curFrom p J S)
    (fun t x => Zv p S (S + min (t : ℝ) T) x.1) (fun i t x => Lv p S (S + min (t : ℝ) T) x.1 i)
    (fun i u x => trunc T (fun v => dv p (N21_3Fin.pt S v) x.1 i) u)
    (fun i j u x => trunc T (fun v => wv (N21_3Fin.pt S v) x.1 i * wv (N21_3Fin.pt S v) x.1 j) u) K := by
  have : IsProbabilityMeasure J := hJ.1
  have hmin : ∀ t : ℝ≥0, S ≤ S + min (t : ℝ) T := fun t =>
    le_add_of_nonneg_right (le_min t.2 T.2)
  have hmax : ∀ t : ℝ≥0, S + min (t : ℝ) T ≤ S + T := fun t => by
    linarith [min_le_right (t : ℝ) T]
  set E := 2 * Real.exp (S + T) with hE
  have hE0 : 0 ≤ E := by positivity
  set B1 := leadB p S (S + T)
  set B2 := ‖Kco p‖ * E + 1 with hB2
  have hB20 : 0 ≤ B2 := by positivity
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans
    (abs_Lv_le p (le_refl S) (le_add_of_nonneg_right T.2) 0 (default : PlaneRay))
  have hw : ∀ (i j : Fin 3) (e : PlaneRay) (u : ℝ), u ≤ T →
      |wv (N21_3Fin.pt S u) e i * wv (N21_3Fin.pt S u) e j| ≤ E * E := fun i j e u hu => by
    rw [abs_mul]
    exact mul_le_mul (abs_wv_le (pt_le S hu) i e) (abs_wv_le (pt_le S hu) j e) (abs_nonneg _) hE0
  refine ⟨B1 + B2 + E * E, ?_⟩
  exact {
    K_nonneg := by positivity
    mart := fun i => mart_frozen hJ (B := B1) (f := fun t x => Lv p S t x.1 i)
      (fun t ht => measurable_Lv hJ ht i) (fun t h1 h2 x => abs_Lv_le p h1 h2 i x.1)
      (fun s t hs hst _ A hA => by
        have h := (lead_moments hJ 0 1 hs hst hA).1
        have h' := (lead_moments hJ 1 0 hs hst hA).1
        fin_cases i
        · simpa [leadL, Lv] using h
        · simpa [leadL, Lv] using h'
        · simp [Lv])
    bdd := fun i t x => (abs_Lv_le p (hmin t) (hmax t) i x.1).trans (by nlinarith)
    cont := fun i x => (continuous_Lv p S i x.1).comp
      (continuous_const.add (NNReal.continuous_coe.min continuous_const))
    bracket := fun i j => by
      have h := mart_frozen hJ (S := S) (T := T) (B := B1 * B1 + E * E * T)
        (f := fun t x => Lv p S t x.1 i * Lv p S t x.1 j - ∫ v in S..t, wv v x.1 i * wv v x.1 j)
        (fun t ht => ((measurable_Lv hJ ht i).mul (measurable_Lv hJ ht j)).sub
          (measurable_wwInt hJ ht i j))
        (fun t h1 h2 x => by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (abs_Lv_le p h1 h2 i x.1) (abs_Lv_le p h1 h2 j x.1) (abs_nonneg _) hB1
          · rw [← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * E)
              fun v hv => ?_).trans ?_
            · rw [uIoc_of_le h1] at hv
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (abs_wv_le (hv.2.trans h2) i x.1) (abs_wv_le (hv.2.trans h2) j x.1)
                (abs_nonneg _) hE0
            · rw [abs_of_nonneg (sub_nonneg.2 h1)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (fun s t hs hst _ A hA => by
          rw [← Lv_bracket hJ hs hst i j hA]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          have hc : Continuous fun v => wv v x.1 i * wv v x.1 j :=
            (continuous_wv i x.1).mul (continuous_wv j x.1)
          have h := intervalIntegral.integral_interval_sub_left (a := S) (b := t) (c := s)
            (μ := volume) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
          simp only []
          rw [← h]; ring)
      refine (congrArg (fun f => Martingale f (curFrom p J S) J)
        (funext fun t => funext fun x => ?_)).mp h
      simp only [Semimart.Ab]
      rw [integral_trunc_pt (g := fun v => wv v x.1 i * wv v x.1 j)]
    a_bdd := fun i j u x => (trunc_bound (by positivity) (hw i j x.1) u).trans (by nlinarith)
    a_nonneg := fun i u x => by
      unfold trunc; split_ifs
      · exact mul_self_nonneg _
      · exact le_rfl
    a_meas := fun i j x => measurable_trunc T
      (((continuous_wv i x.1).mul (continuous_wv j x.1)).comp (continuous_pt S)).measurable
    b_bdd := fun i u x => (trunc_bound hB20 (fun u hu => by
      rw [hB2, hE]; exact abs_dv_le p (pt_le S hu) i x.1) u).trans (by nlinarith)
    b_meas := fun i x => measurable_trunc T
      ((continuous_dv p i x.1).comp (continuous_pt S)).measurable
    eq := fun t x => by
      funext i
      simp only [Mv, Dv, Pi.add_apply]
      rw [integral_trunc_pt (g := fun v => dv p v x.1 i)]
      exact Zv_eq p S _ x.1 i
    adapted := fun t => by
      have h : Measurable[curFrom p J S t] fun x : PlanePair p =>
          Zv p S (S + min (t : ℝ) T) x.1 :=
        @Measurable.of_eval _ _ _ (curFrom p J S t) _ _ fun i =>
          (measurable_Zv hJ S _ i).mono ((curFilt p J).mono
            (by linarith [min_le_left (t : ℝ) T])) le_rfl
      exact h.stronglyMeasurable }
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- **The Itô data of `sg` from the cut `S` up to the horizon `T`.** -/
theorem ito_sg (S : ℝ) (T : ℝ≥0) : ∃ M K, ItoData J (curFrom p J S)
    (fun t x => Yv p (S + min (t : ℝ) T) x.1) M
    (fun i u x => trunc T (fun v => dY p (N21_3Fin.pt S v) x.1 i) u)
    (fun i j u x => trunc T (fun v => uY (N21_3Fin.pt S v) x.1 i * uY (N21_3Fin.pt S v) x.1 j) u) K := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨K, h⟩ := ito_base hJ S T
  have hR : 0 ≤ K + K * T := add_nonneg h.K_nonneg (mul_nonneg h.K_nonneg T.2)
  have hX : ∀ (t : ℝ≥0) (x : PlanePair p), ‖Zv p S (S + min (t : ℝ) T) x.1‖ ≤ K + K * T :=
    fun t x => by
      have h1 := h.norm_X_le (min t T) x
      simp only [NNReal.coe_min, min_assoc, min_self] at h1
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left (min_le_right (t : ℝ) T) h.K_nonneg
        linarith)
  choose G hG hGc hGF using fun k : Fin 2 => ItoData.exists_cutoff (contDiff_rsc S k) hR
  choose C hC h0 h1 h2 hL using fun k => exists_bounds_of_hasCompactSupport (hG k) (hGc k)
  have hCm : ∀ k, C k ≤ C 0 + C 1 := fun k => by
    fin_cases k
    · exact le_add_of_nonneg_right (hC 1)
    · exact le_add_of_nonneg_left (hC 0)
  obtain ⟨K', h'⟩ := h.comp (T := T) (F := G) (C := C 0 + C 1)
    (fun i u x hu => ite_eq_right (not_le.2 hu)) (fun i j u x hu => ite_eq_right (not_le.2 hu))
    (fun u x y => psd_rank (fun r => wv (N21_3Fin.pt S r) x.1) T u y) hG (add_nonneg (hC 0) (hC 1))
    (fun k x => (h0 k x).trans (hCm k)) (fun k x => (h1 k x).trans (hCm k))
    (fun k x => (h2 k x).trans (hCm k))
    (fun k x y => (hL k x y).trans (mul_le_mul_of_nonneg_right (hCm k) (norm_nonneg _)))
  have hpt : ∀ u : ℝ, u ≤ T → S + min ((u.toNNReal : ℝ≥0) : ℝ) T = N21_3Fin.pt S u := fun u hu => by
    rw [Real.coe_toNNReal', min_eq_left (max_le hu T.2)]; rfl
  have eX : (fun (t : ℝ≥0) (x : PlanePair p) k => G k (Zv p S (S + min (t : ℝ) T) x.1)) =
      fun (t : ℝ≥0) (x : PlanePair p) => Yv p (S + min (t : ℝ) T) x.1 := by
    funext t x k
    rw [(hGF k _ (hX t x)).self_of_nhds, rsc_Zv]
  have eb : (fun (k : Fin 2) (u : ℝ) (x : PlanePair p) => itoGen (G k)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) x.1)
      (fun i => trunc T (fun v => dv p (N21_3Fin.pt S v) x.1 i) u)
      (fun i j => trunc T (fun v => wv (N21_3Fin.pt S v) x.1 i * wv (N21_3Fin.pt S v) x.1 j) u)) =
      fun i u x => trunc T (fun v => dY p (N21_3Fin.pt S v) x.1 i) u := by
    funext k u x
    rw [ItoData.itoGen_congr (hGF k _ (hX _ x)),
      itoGen_trunc _ _ (fun r => dv p (N21_3Fin.pt S r) x.1) (fun r => wv (N21_3Fin.pt S r) x.1)]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt u hu, fderiv_rsc_drift, fderiv2_rsc _ _ _ _ rfl]; ring
    · rfl
  have ea : (fun (k l : Fin 2) (u : ℝ) (x : PlanePair p) => brGen (G k) (G l)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) x.1)
      (fun i j => trunc T (fun v => wv (N21_3Fin.pt S v) x.1 i * wv (N21_3Fin.pt S v) x.1 j) u)) =
      fun i j u x => trunc T (fun v => uY (N21_3Fin.pt S v) x.1 i * uY (N21_3Fin.pt S v) x.1 j) u := by
    funext k l u x
    rw [brGen_trunc _ _ _ (fun r => wv (N21_3Fin.pt S r) x.1), (hGF k _ (hX _ x)).fderiv_eq,
      (hGF l _ (hX _ x)).fderiv_eq]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt u hu, fderiv_rsc_dir, fderiv_rsc_dir]
    · rfl
  rw [eX, eb, ea] at h'
  exact ⟨_, _, h'⟩
end

end IGBlueprint.Lib.N21_3U
