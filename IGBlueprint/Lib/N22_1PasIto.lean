import IGBlueprint.Lib.N22_1PasMeas

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 22.1: Itô data of the leading coefficient up to a bounded stop -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.Semimart

theorem integrable_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-- A bounded adapted process with centred increments is a martingale. -/
theorem mart_of_incr {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable[F t] (f t)) {B : ℝ}
    (hb : ∀ t x, |f t x| ≤ B)
    (h0 : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A → ∫ x in A, (f t x - f s x) ∂P = 0) :
    Martingale f F P := by
  have hint : ∀ t, Integrable (f t) P := fun t =>
    integrable_bd ((hm t).mono (F.le t) le_rfl) (hb t)
  refine ⟨fun t => (hm t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    (hm s).stronglyMeasurable.aestronglyMeasurable).symm
  have h := h0 s t hst A hA
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
  linarith

namespace Stp

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
  (h : Stp p P F e S T θ)
include h

omit [IsProbabilityMeasure P] h in
/-- Path integrals from the cut subtract. -/
theorem int_sub {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    ∫ v in a..b, g v = (∫ v in S..b, g v) - ∫ v in S..a, g v :=
  (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

/-- The products of the martingale coordinates have the brackets `∫ w w`. -/
theorem Lv_bracket {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin 3) {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    ∫ ω in A, (Lv p S (S + min (t : ℝ) (θ ω)) (e ω) i * Lv p S (S + min (t : ℝ) (θ ω)) (e ω) j -
      Lv p S (S + min (s : ℝ) (θ ω)) (e ω) i * Lv p S (S + min (s : ℝ) (θ ω)) (e ω) j -
      ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), wv v (e ω) i * wv v (e ω) j) ∂P =
        0 := by
  have h1 := (h.mom 1 0 s t hst A hA).2
  have h2 := (h.mom 0 1 s t hst A hA).2
  have h3 := (h.mom 1 1 s t hst A hA).2
  have hleD : ∀ α β : ℝ, Integrable (fun ω =>
      leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) ^ 2 -
        leadL p α β S (S + min (s : ℝ) (θ ω)) (e ω) ^ 2 -
        ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), leadD α β v (e ω)) P := by
    intro α β
    have m1 := (h.measurable_leadL α β t).mono (F.le t) le_rfl
    have m2 := (h.measurable_leadL α β s).mono (F.le s) le_rfl
    have m3 := (h.measurable_leadD_int α β t).mono (F.le t) le_rfl
    have m4 := (h.measurable_leadD_int α β s).mono (F.le s) le_rfl
    have m5 : Measurable fun ω =>
        ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), leadD α β v (e ω) := by
      refine (congrArg (fun f => Measurable f) (funext fun ω => ?_)).mp (m3.sub m4)
      exact (int_sub (S := S) (continuous_leadD α β (e ω)) _ _).symm
    refine integrable_bd (((m1.pow_const 2).sub (m2.pow_const 2)).sub m5)
      (B := ((|α| + |β|) * leadB p S (S + T)) ^ 2 + ((|α| + |β|) * leadB p S (S + T)) ^ 2 +
        (2 * Real.exp (S + T) * (|α| + |β|)) ^ 2 * T) fun ω => ?_
    have hmono := time_mono (S := S) (θ := θ) hst ω
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β (le_time t ω) (h.time_le t ω) _) 2
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_leadL_le p α β (le_time s ω) (h.time_le s ω) _) 2
    · rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (2 * Real.exp (S + T) * (|α| + |β|)) ^ 2) fun v hv => ?_).trans ?_
      · rw [uIoc_of_le hmono] at hv
        exact abs_leadD_le α β (hv.2.trans (h.time_le t ω)) _
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.2 hmono)]
        linarith [le_time (S := S) (θ := θ) s ω, h.time_le t ω]
  have hci : ∀ (α β : ℝ) (e : PlaneRay) (a b : ℝ), IntervalIntegrable (leadD α β · e) volume a b :=
    fun α β e a b => (continuous_leadD α β e).intervalIntegrable _ _
  have h12 : ∫ ω in A, (Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 0 *
        Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 1 -
      Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 0 * Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 1 -
      ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), wv v (e ω) 0 * wv v (e ω) 1) ∂P =
        0 := by
    have e0 : ∀ (a b : ℝ) (y : PlaneRay), Lv p S b y 0 * Lv p S b y 1 -
        Lv p S a y 0 * Lv p S a y 1 - ∫ v in a..b, wv v y 0 * wv v y 1 = (1 / 2) *
          ((leadL p 1 1 S b y ^ 2 - leadL p 1 1 S a y ^ 2 - ∫ v in a..b, leadD 1 1 v y) -
          (leadL p 1 0 S b y ^ 2 - leadL p 1 0 S a y ^ 2 - ∫ v in a..b, leadD 1 0 v y) -
          (leadL p 0 1 S b y ^ 2 - leadL p 0 1 S a y ^ 2 - ∫ v in a..b, leadD 0 1 v y)) := by
      intro a b y
      have e1 : ∫ v in a..b, wv v y 0 * wv v y 1 = (1 / 2) * ((∫ v in a..b, leadD 1 1 v y) -
          (∫ v in a..b, leadD 1 0 v y) - ∫ v in a..b, leadD 0 1 v y) := by
        rw [← intervalIntegral.integral_sub (hci 1 1 _ _ _) (hci 1 0 _ _ _),
          ← intervalIntegral.integral_sub ((hci 1 1 _ _ _).sub (hci 1 0 _ _ _)) (hci 0 1 _ _ _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        simp only [wv, leadD, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1]
      simp only [Lv, leadL, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [e0]
    have i1 := integral_sub (μ := P.restrict A) ((hleD 1 1).sub (hleD 1 0)).integrableOn
      (hleD 0 1).integrableOn
    have i2 := integral_sub (μ := P.restrict A) (hleD 1 1).integrableOn (hleD 1 0).integrableOn
    simp only [Pi.sub_apply] at i1
    rw [integral_const_mul, i1, i2, h1, h2, h3]
    ring
  have hz : ∀ (r : ℝ) (e : PlaneRay), Lv p S r e 2 = 0 := fun _ _ => rfl
  have hw : ∀ (r : ℝ) (e : PlaneRay), wv r e 2 = 0 := fun _ _ => rfl
  fin_cases i <;> fin_cases j
  · rw [← h2]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 0 * Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 0 -
      Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 0 * Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 0 -
      (∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), wv v (e ω) 0 * wv v (e ω) 0) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · exact h12
  · simp [hz, hw]
  · rw [← h12]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 1 * Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 0 -
      Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 1 * Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 0 -
      (∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), wv v (e ω) 1 * wv v (e ω) 0) = _
    simp only [mul_comm]
  · rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 1 * Lv p S (S + min (t : ℝ) (θ ω)) (e ω) 1 -
      Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 1 * Lv p S (S + min (s : ℝ) (θ ω)) (e ω) 1 -
      (∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), wv v (e ω) 1 * wv v (e ω) 1) = _
    simp only [Lv, wv, leadL, leadD, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun v _ => by ring
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]
  · simp [hz, hw]

/-- **The Itô data of `(2 eᵗ sg, t)` up to the stop.** -/
theorem ito_base : ∃ K, ItoData P F
    (fun t ω => Zv p S (S + min (t : ℝ) (θ ω)) (e ω))
    (fun i t ω => Lv p S (S + min (t : ℝ) (θ ω)) (e ω) i)
    (fun i u ω => trunc (θ ω) (fun v => dv p (N21_3Fin.pt S v) (e ω) i) u)
    (fun i j u ω => trunc (θ ω) (fun v => wv (N21_3Fin.pt S v) (e ω) i * wv (N21_3Fin.pt S v) (e ω) j) u) K := by
  set E := 2 * Real.exp (S + T) with hE
  have hE0 : 0 ≤ E := by positivity
  set B1 := leadB p S (S + T)
  set B2 := ‖Kco p‖ * E + 1 with hB2
  have hB20 : 0 ≤ B2 := by positivity
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans
    (abs_Lv_le p (le_refl S) (le_add_of_nonneg_right T.2) 0 (default : PlaneRay))
  have hθT : ∀ (ω : Ω) (u : ℝ), u ≤ θ ω → N21_3Fin.pt S u ≤ S + T := fun ω u hu =>
    pt_le S (hu.trans (NNReal.coe_le_coe.2 (h.le ω)))
  have hw : ∀ (i j : Fin 3) (ω : Ω) (u : ℝ), u ≤ θ ω →
      |wv (N21_3Fin.pt S u) (e ω) i * wv (N21_3Fin.pt S u) (e ω) j| ≤ E * E := fun i j ω u hu => by
    rw [abs_mul]
    exact mul_le_mul (abs_wv_le (hθT ω u hu) i _) (abs_wv_le (hθT ω u hu) j _) (abs_nonneg _) hE0
  refine ⟨B1 + B2 + E * E, ?_⟩
  exact {
    K_nonneg := by positivity
    mart := fun i => mart_of_incr (B := B1) (fun t => h.measurable_Lv t i)
      (fun t ω => abs_Lv_le p (le_time t ω) (h.time_le t ω) i _)
      (fun s t hst A hA => by
        have h1 := (h.mom 0 1 s t hst A hA).1
        have h1' := (h.mom 1 0 s t hst A hA).1
        fin_cases i
        · simpa [leadL, Lv] using h1
        · simpa [leadL, Lv] using h1'
        · simp [Lv])
    bdd := fun i t ω => (abs_Lv_le p (le_time t ω) (h.time_le t ω) i _).trans (by nlinarith)
    cont := fun i ω => (continuous_Lv p S i (e ω)).comp
      (continuous_const.add (NNReal.continuous_coe.min continuous_const))
    bracket := fun i j => by
      have h1 := mart_of_incr (P := P) (F := F) (B := B1 * B1 + E * E * T)
        (f := fun t ω => Lv p S (S + min (t : ℝ) (θ ω)) (e ω) i *
          Lv p S (S + min (t : ℝ) (θ ω)) (e ω) j -
          ∫ v in S..(S + min (t : ℝ) (θ ω)), wv v (e ω) i * wv v (e ω) j)
        (fun t => ((h.measurable_Lv t i).mul (h.measurable_Lv t j)).sub
          (h.measurable_wwInt t i j))
        (fun t ω => by
          have h1 := le_time (S := S) (θ := θ) t ω
          have h2 := h.time_le t ω
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (abs_Lv_le p h1 h2 i _) (abs_Lv_le p h1 h2 j _) (abs_nonneg _) hB1
          · rw [← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * E)
              fun v hv => ?_).trans ?_
            · rw [uIoc_of_le h1] at hv
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (abs_wv_le (hv.2.trans h2) i _) (abs_wv_le (hv.2.trans h2) j _)
                (abs_nonneg _) hE0
            · rw [abs_of_nonneg (sub_nonneg.2 h1)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (fun s t hst A hA => by
          rw [← h.Lv_bracket hst i j hA]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          have hc : Continuous fun v => wv v (e ω) i * wv v (e ω) j :=
            (continuous_wv i _).mul (continuous_wv j _)
          have h2 := int_sub (S := S) hc (S + min (s : ℝ) (θ ω)) (S + min (t : ℝ) (θ ω))
          simp only []
          rw [h2]; ring)
      refine (congrArg (fun f => Martingale f F P)
        (funext fun t => funext fun ω => ?_)).mp h1
      simp only [Semimart.Ab]
      rw [integral_trunc_pt (g := fun v => wv v (e ω) i * wv v (e ω) j)]
    a_bdd := fun i j u ω => (trunc_bound (by positivity) (hw i j ω) u).trans (by nlinarith)
    a_nonneg := fun i u ω => by
      unfold trunc; split_ifs
      · exact mul_self_nonneg _
      · exact le_rfl
    a_meas := fun i j ω => measurable_trunc (θ ω)
      (((continuous_wv i _).mul (continuous_wv j _)).comp (continuous_pt S)).measurable
    b_bdd := fun i u ω => (trunc_bound hB20 (fun u hu => by
      rw [hB2, hE]; exact abs_dv_le p (hθT ω u hu) i _) u).trans (by nlinarith)
    b_meas := fun i ω => measurable_trunc (θ ω)
      ((continuous_dv p i _).comp (continuous_pt S)).measurable
    eq := fun t ω => by
      funext i
      simp only [Mv, Dv, Pi.add_apply]
      rw [integral_trunc_pt (g := fun v => dv p v (e ω) i)]
      exact Zv_eq p S _ (e ω) i
    adapted := fun t => by
      have h1 : Measurable[F t] fun ω => Zv p S (S + min (t : ℝ) (θ ω)) (e ω) :=
        @Measurable.of_eval _ _ _ (F t) _ _ fun i => h.measurable_Zv t i
      exact h1.stronglyMeasurable }

/-- **The Itô data of `sg` from the cut `S` up to the stop.** -/
theorem ito_sg : ∃ M K, ItoData P F
    (fun t ω => Yv p (S + min (t : ℝ) (θ ω)) (e ω)) M
    (fun i u ω => trunc (θ ω) (fun v => dY p (N21_3Fin.pt S v) (e ω) i) u)
    (fun i j u ω => trunc (θ ω) (fun v => uY (N21_3Fin.pt S v) (e ω) i * uY (N21_3Fin.pt S v) (e ω) j) u) K := by
  obtain ⟨K, h1⟩ := h.ito_base
  have hR : 0 ≤ K + K * T := add_nonneg h1.K_nonneg (mul_nonneg h1.K_nonneg T.2)
  have hX : ∀ (t : ℝ≥0) (ω : Ω), ‖Zv p S (S + min (t : ℝ) (θ ω)) (e ω)‖ ≤ K + K * T :=
    fun t ω => by
      have h2 := h1.norm_X_le (min t (θ ω)) ω
      simp only [NNReal.coe_min, min_assoc, min_self] at h2
      refine h2.trans ?_
      have h3 : min (t : ℝ) (θ ω) ≤ T :=
        (min_le_right _ _).trans (NNReal.coe_le_coe.2 (h.le ω))
      have := mul_le_mul_of_nonneg_left h3 h1.K_nonneg
      linarith
  choose G hG hGc hGF using fun k : Fin 2 => ItoData.exists_cutoff (contDiff_rsc S k) hR
  choose C hC h0 h2 h3 hL using fun k => exists_bounds_of_hasCompactSupport (hG k) (hGc k)
  have hCm : ∀ k, C k ≤ C 0 + C 1 := fun k => by
    fin_cases k
    · exact le_add_of_nonneg_right (hC 1)
    · exact le_add_of_nonneg_left (hC 0)
  have hlt : ∀ (ω : Ω) (u : ℝ), (T : ℝ) < u → ¬u ≤ θ ω := fun ω u hu =>
    not_le.2 ((NNReal.coe_le_coe.2 (h.le ω)).trans_lt hu)
  obtain ⟨K', h'⟩ := h1.comp (T := T) (F := G) (C := C 0 + C 1)
    (fun i u ω hu => ite_eq_right (hlt ω u hu)) (fun i j u ω hu => ite_eq_right (hlt ω u hu))
    (fun u ω y => psd_rank (fun r => wv (N21_3Fin.pt S r) (e ω)) (θ ω) u y) hG (add_nonneg (hC 0) (hC 1))
    (fun k x => (h0 k x).trans (hCm k)) (fun k x => (h2 k x).trans (hCm k))
    (fun k x => (h3 k x).trans (hCm k))
    (fun k x y => (hL k x y).trans (mul_le_mul_of_nonneg_right (hCm k) (norm_nonneg _)))
  have hpt : ∀ (ω : Ω) (u : ℝ), u ≤ θ ω →
      S + min ((u.toNNReal : ℝ≥0) : ℝ) (θ ω) = N21_3Fin.pt S u := fun ω u hu => by
    rw [Real.coe_toNNReal', min_eq_left (max_le hu (θ ω).2)]; rfl
  have eX : (fun (t : ℝ≥0) (ω : Ω) k => G k (Zv p S (S + min (t : ℝ) (θ ω)) (e ω))) =
      fun (t : ℝ≥0) (ω : Ω) => Yv p (S + min (t : ℝ) (θ ω)) (e ω) := by
    funext t ω k
    rw [(hGF k _ (hX t ω)).self_of_nhds, rsc_Zv]
  have eb : (fun (k : Fin 2) (u : ℝ) (ω : Ω) => itoGen (G k)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) (θ ω)) (e ω))
      (fun i => trunc (θ ω) (fun v => dv p (N21_3Fin.pt S v) (e ω) i) u)
      (fun i j => trunc (θ ω) (fun v => wv (N21_3Fin.pt S v) (e ω) i * wv (N21_3Fin.pt S v) (e ω) j) u)) =
      fun i u ω => trunc (θ ω) (fun v => dY p (N21_3Fin.pt S v) (e ω) i) u := by
    funext k u ω
    rw [ItoData.itoGen_congr (hGF k _ (hX _ ω)),
      itoGen_trunc _ _ (fun r => dv p (N21_3Fin.pt S r) (e ω)) (fun r => wv (N21_3Fin.pt S r) (e ω))]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt ω u hu, fderiv_rsc_drift, fderiv2_rsc _ _ _ _ rfl]; ring
    · rfl
  have ea : (fun (k l : Fin 2) (u : ℝ) (ω : Ω) => brGen (G k) (G l)
      (Zv p S (S + min ((u.toNNReal : ℝ≥0) : ℝ) (θ ω)) (e ω))
      (fun i j => trunc (θ ω) (fun v => wv (N21_3Fin.pt S v) (e ω) i * wv (N21_3Fin.pt S v) (e ω) j) u)) =
      fun i j u ω => trunc (θ ω) (fun v => uY (N21_3Fin.pt S v) (e ω) i * uY (N21_3Fin.pt S v) (e ω) j) u := by
    funext k l u ω
    rw [brGen_trunc _ _ _ (fun r => wv (N21_3Fin.pt S r) (e ω)), (hGF k _ (hX _ ω)).fderiv_eq,
      (hGF l _ (hX _ ω)).fderiv_eq]
    unfold trunc
    split_ifs with hu
    · simp only []
      rw [hpt ω u hu, fderiv_rsc_dir, fderiv_rsc_dir]
    · rfl
  rw [eX, eb, ea] at h'
  exact ⟨_, _, h'⟩

end Stp

end IGBlueprint.Lib.N22_1Pas
