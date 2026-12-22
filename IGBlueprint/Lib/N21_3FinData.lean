import IGBlueprint.Lib.N21_3FinIto
import IGBlueprint.Lib.N21_3FinRank
import IGBlueprint.Lib.SemimartLoc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 21.3: the leading coefficient as an Itô process

From every cut `S` and up to every horizon `T`, `sg = c cis U + u cis V` carries Itô data in the
record filtration, with drift `-(sg + (A + i b) cis U)` and bracket direction `i cis U`. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The leading coefficient in real coordinates. -/
def Yv (p : Seed) (t : ℝ) (e : PlaneRay) : Fin 2 → ℝ := ![(sg p t e).re, (sg p t e).im]

/-- Its drift. -/
def dY (p : Seed) (t : ℝ) (e : PlaneRay) : Fin 2 → ℝ :=
  ![-(sg p t e + Kco p * cis (rU t e)).re, -(sg p t e + Kco p * cis (rU t e)).im]

/-- Its bracket direction `i cis U`. -/
def uY (t : ℝ) (e : PlaneRay) : Fin 2 → ℝ := ![-Real.sin (rU t e), Real.cos (rU t e)]

/-- The rescaling `z ↦ e^{-(S+τ)}/2 z`. -/
def rsc (S : ℝ) (k : Fin 2) (z : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(S + z 2)) / 2 * z k.castSucc

theorem contDiff_rsc (S : ℝ) (k : Fin 2) : ContDiff ℝ 3 (rsc S k) := by
  unfold rsc; fun_prop

theorem fderiv_rsc (S : ℝ) (k : Fin 2) (z v : Fin 3 → ℝ) :
    fderiv ℝ (rsc S k) z v = Real.exp (-(S + z 2)) / 2 * (v k.castSucc - z k.castSucc * v 2) := by
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ => z 2) (ContinuousLinearMap.proj (R := ℝ) 2) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have hk : HasFDerivAt (fun z : Fin 3 → ℝ => z k.castSucc)
      (ContinuousLinearMap.proj (R := ℝ) k.castSucc) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k.castSucc).hasFDerivAt
  have h := (((h2.const_add S).neg.exp).mul_const (2⁻¹ : ℝ)).mul hk
  have h' := h.congr_of_eventuallyEq (f₁ := rsc S k) (Eventually.of_forall fun z => by
    simp only [rsc, Pi.mul_apply, Pi.neg_apply]; ring)
  rw [h'.fderiv]
  simp only [add_apply, smul_apply, Pi.neg_apply,
    neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

theorem fderiv2_rsc (S : ℝ) (k : Fin 2) (z v : Fin 3 → ℝ) (hv : v 2 = 0) :
    fderiv ℝ (fderiv ℝ (rsc S k)) z v v = 0 := by
  refine (fderiv_of_line (contDiff_rsc S k) (x := z) (v := v)
    (φ := fun _ => Real.exp (-(S + z 2)) / 2 * v k.castSucc) (Eventually.of_forall fun t => ?_)
    (hasDerivAt_const _ _)).2
  have h : HasDerivAt (fun t : ℝ => Real.exp (-(S + z 2)) / 2 * (z k.castSucc + t * v k.castSucc))
      (Real.exp (-(S + z 2)) / 2 * v k.castSucc) t := by
    simpa using (((hasDerivAt_id t).mul_const (v k.castSucc)).const_add
      (z k.castSucc)).const_mul (Real.exp (-(S + z 2)) / 2)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [rsc, Pi.add_apply, Pi.smul_apply, hv, smul_eq_mul, mul_zero, add_zero]

theorem rsc_Zv (p : Seed) (S t : ℝ) (k : Fin 2) (e : PlaneRay) :
    rsc S k (Zv p S t e) = Yv p t e k := by
  have h : Real.exp (-(S + (t - S))) * Real.exp t = 1 := by
    rw [← Real.exp_add, show -(S + (t - S)) + t = 0 by ring, Real.exp_zero]
  have hr : ∀ w : ℂ, (2 * (Real.exp t : ℂ) * w).re = 2 * Real.exp t * w.re ∧
      (2 * (Real.exp t : ℂ) * w).im = 2 * Real.exp t * w.im := fun w => by
    rw [show 2 * (Real.exp t : ℂ) * w = ((2 * Real.exp t : ℝ) : ℂ) * w by push_cast; ring]
    exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  fin_cases k
  · show Real.exp (-(S + (t - S))) / 2 * (2 * (Real.exp t : ℂ) * sg p t e).re = (sg p t e).re
    rw [(hr _).1]; linear_combination (sg p t e).re * h
  · show Real.exp (-(S + (t - S))) / 2 * (2 * (Real.exp t : ℂ) * sg p t e).im = (sg p t e).im
    rw [(hr _).2]; linear_combination (sg p t e).im * h

theorem fderiv_rsc_dir (p : Seed) (S t : ℝ) (k : Fin 2) (e : PlaneRay) :
    fderiv ℝ (rsc S k) (Zv p S t e) (wv t e) = uY t e k := by
  have h : Real.exp (-(S + (t - S))) * Real.exp t = 1 := by
    rw [← Real.exp_add, show -(S + (t - S)) + t = 0 by ring, Real.exp_zero]
  rw [fderiv_rsc]
  fin_cases k
  · show Real.exp (-(S + (t - S))) / 2 * (-(2 * Real.exp t * Real.sin (rU t e)) -
      (2 * (Real.exp t : ℂ) * sg p t e).re * 0) = -Real.sin (rU t e)
    linear_combination -Real.sin (rU t e) * h
  · show Real.exp (-(S + (t - S))) / 2 * (2 * Real.exp t * Real.cos (rU t e) -
      (2 * (Real.exp t : ℂ) * sg p t e).im * 0) = Real.cos (rU t e)
    linear_combination Real.cos (rU t e) * h

theorem fderiv_rsc_drift (p : Seed) (S t : ℝ) (k : Fin 2) (e : PlaneRay) :
    fderiv ℝ (rsc S k) (Zv p S t e) (dv p t e) = dY p t e k := by
  have h : Real.exp (-(S + (t - S))) * Real.exp t = 1 := by
    rw [← Real.exp_add, show -(S + (t - S)) + t = 0 by ring, Real.exp_zero]
  have hr : ∀ w : ℂ, (2 * (Real.exp t : ℂ) * w).re = 2 * Real.exp t * w.re ∧
      (2 * (Real.exp t : ℂ) * w).im = 2 * Real.exp t * w.im := fun w => by
    rw [show 2 * (Real.exp t : ℂ) * w = ((2 * Real.exp t : ℝ) : ℂ) * w by push_cast; ring]
    exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩
  have hK : Kco p * (2 * (Real.exp t : ℂ) * cis (rU t e)) =
      2 * (Real.exp t : ℂ) * (Kco p * cis (rU t e)) := by ring
  rw [fderiv_rsc]
  fin_cases k
  · show Real.exp (-(S + (t - S))) / 2 * (-(Kco p * (2 * (Real.exp t : ℂ) * cis (rU t e))).re -
      (2 * (Real.exp t : ℂ) * sg p t e).re * 1) = -(sg p t e + Kco p * cis (rU t e)).re
    rw [hK, (hr _).1, (hr _).1, Complex.add_re]
    linear_combination -((sg p t e).re + (Kco p * cis (rU t e)).re) * h
  · show Real.exp (-(S + (t - S))) / 2 * (-(Kco p * (2 * (Real.exp t : ℂ) * cis (rU t e))).im -
      (2 * (Real.exp t : ℂ) * sg p t e).im * 1) = -(sg p t e + Kco p * cis (rU t e)).im
    rw [hK, (hr _).2, (hr _).2, Complex.add_im]
    linear_combination -((sg p t e).im + (Kco p * cis (rU t e)).im) * h

section Data

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

/-- **The Itô data of `(2 eᵗ sg, t)`.** -/
theorem ito_base (S : ℝ) (T : ℝ≥0) : ∃ K, ItoData J (recFrom J p.ρ S)
    (fun t x => Zv p S (S + min (t : ℝ) T) x.1) (fun i t x => Lv p S (S + min (t : ℝ) T) x.1 i)
    (fun i u x => trunc T (fun v => dv p (pt S v) x.1 i) u)
    (fun i j u x => trunc T (fun v => wv (pt S v) x.1 i * wv (pt S v) x.1 j) u) K := by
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
      |wv (pt S u) e i * wv (pt S u) e j| ≤ E * E := fun i j e u hu => by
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
      refine (congrArg (fun f => Martingale f (recFrom J p.ρ S) J)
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
      have h : Measurable[recFrom J p.ρ S t] fun x : PlanePair p =>
          Zv p S (S + min (t : ℝ) T) x.1 :=
        @Measurable.of_eval _ _ _ (recFrom J p.ρ S t) _ _ fun i =>
          (measurable_Zv hJ S _ i).mono ((recFilt J p.ρ).mono
            (by linarith [min_le_left (t : ℝ) T])) le_rfl
      exact h.stronglyMeasurable }

/-- **The Itô data of `sg` from the cut `S` up to the horizon `T`.** -/
theorem ito_sg (S : ℝ) (T : ℝ≥0) : ∃ M K, ItoData J (recFrom J p.ρ S)
    (fun t x => Yv p (S + min (t : ℝ) T) x.1) M
    (fun i u x => trunc T (fun v => dY p (pt S v) x.1 i) u)
    (fun i j u x => trunc T (fun v => uY (pt S v) x.1 i * uY (pt S v) x.1 j) u) K := by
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
    (fun u x y => psd_rank (fun r => wv (pt S r) x.1) T u y) hG (add_nonneg (hC 0) (hC 1))
    (fun k x => (h0 k x).trans (hCm k)) (fun k x => (h1 k x).trans (hCm k))
    (fun k x => (h2 k x).trans (hCm k))
    (fun k x y => (hL k x y).trans (mul_le_mul_of_nonneg_right (hCm k) (norm_nonneg _)))
  have hpt : ∀ u : ℝ, u ≤ T → S + min ((u.toNNReal : ℝ≥0) : ℝ) T = pt S u := fun u hu => by
    rw [Real.coe_toNNReal', min_eq_left (max_le hu T.2)]; rfl
  have eX : (fun (t : ℝ≥0) (x : PlanePair p) k => G k (Zv p S (S + min (t : ℝ) T) x.1)) =
      fun (t : ℝ≥0) (x : PlanePair p) => Yv p (S + min (t : ℝ) T) x.1 := by
    funext t x k
    rw [(hGF k _ (hX t x)).self_of_nhds, rsc_Zv]
  have eb : (fun (k : Fin 2) (u : ℝ) (x : PlanePair p) => itoGen (G k)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) x.1)
      (fun i => trunc T (fun v => dv p (pt S v) x.1 i) u)
      (fun i j => trunc T (fun v => wv (pt S v) x.1 i * wv (pt S v) x.1 j) u)) =
      fun i u x => trunc T (fun v => dY p (pt S v) x.1 i) u := by
    funext k u x
    rw [ItoData.itoGen_congr (hGF k _ (hX _ x)),
      itoGen_trunc _ _ (fun r => dv p (pt S r) x.1) (fun r => wv (pt S r) x.1)]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt u hu, fderiv_rsc_drift, fderiv2_rsc _ _ _ _ rfl]; ring
    · rfl
  have ea : (fun (k l : Fin 2) (u : ℝ) (x : PlanePair p) => brGen (G k) (G l)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) x.1)
      (fun i j => trunc T (fun v => wv (pt S v) x.1 i * wv (pt S v) x.1 j) u)) =
      fun i j u x => trunc T (fun v => uY (pt S v) x.1 i * uY (pt S v) x.1 j) u := by
    funext k l u x
    rw [brGen_trunc _ _ _ (fun r => wv (pt S r) x.1), (hGF k _ (hX _ x)).fderiv_eq,
      (hGF l _ (hX _ x)).fderiv_eq]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt u hu, fderiv_rsc_dir, fderiv_rsc_dir]
    · rfl
  rw [eX, eb, ea] at h'
  exact ⟨_, _, h'⟩

end Data

end IGBlueprint.Lib.N21_3Fin
