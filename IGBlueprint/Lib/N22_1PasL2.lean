import IGBlueprint.Lib.N22_1PasIto

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 22.1: the isometry between a deterministic time and a stopping time -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.Semimart

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}

/-- **The isometry of a coordinate between two times.** -/
theorem l2_coord2 (h : ItoData P 𝓕 X M b a K) (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (M i t ω - M i s ω) ^ 2 ∂P =
      ∫ ω, (Semimart.Ab a i i t ω - Semimart.Ab a i i s ω) ∂P := by
  have h1 := integral_mul_cross_increment_sub (h.mart i) (h.mart i) (h.bracket i i)
    (h.bdd i) (h.bdd i) hst (V := fun _ => 1) stronglyMeasurable_const (C := 1)
    (fun _ => by simp)
  have hm := h.measurable_M i
  have hAi : Integrable (fun ω => Semimart.Ab a i i t ω - Semimart.Ab a i i s ω) P :=
    integrable_bd ((h.measurable_Ab i i t).sub (h.measurable_Ab i i s))
      fun ω => h.abs_Ab_sub_le i i hst ω
  have hSi : Integrable (fun ω => (M i t ω - M i s ω) ^ 2) P :=
    integrable_bd (((hm t).sub (hm s)).pow_const 2) (B := (K + K) ^ 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (h.bdd i t ω) (h.bdd i s ω))) 2
  have h3 := integral_sub hSi hAi
  have h4 : ∫ ω, ((M i t ω - M i s ω) ^ 2 -
      (Semimart.Ab a i i t ω - Semimart.Ab a i i s ω)) ∂P = 0 := by
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    ring
  rw [h4] at h3
  linarith

/-- **The isometry of a smooth function of the process between a time and a stopping time.** -/
theorem l2_between (h : ItoData P 𝓕 X M b a K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) {T : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T) {q : ℝ≥0} (hqT : q ≤ T)
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j))
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) :
    ∫ ω, (F (X (τ ω) ω) - F (X (min q (τ ω)) ω) - ((∫ u in (0 : ℝ)..τ ω,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) -
        ∫ u in (0 : ℝ)..(min q (τ ω) : ℝ≥0),
          itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω))) ^ 2 ∂P =
    ∫ ω, ((∫ u in (0 : ℝ)..τ ω, brGen F F (X u.toNNReal ω) (fun i j => a i j u ω)) -
      ∫ u in (0 : ℝ)..(min q (τ ω) : ℝ≥0),
        brGen F F (X u.toNNReal ω) (fun i j => a i j u ω)) ∂P := by
  have hR : 0 ≤ K + K * T := add_nonneg h.K_nonneg (mul_nonneg h.K_nonneg T.2)
  obtain ⟨G, hG, hGc, hGF⟩ := ItoData.exists_cutoff hF hR
  obtain ⟨C, hC, h0, h1, h2, hL⟩ := exists_bounds_of_hasCompactSupport hG hGc
  have hX : ∀ (t : ℝ≥0) ω, G =ᶠ[𝓝 (X (min t (τ ω)) ω)] F := fun t ω =>
    hGF _ (h.norm_X_le_of_le ((min_le_right _ _).trans (hτT ω)) ω)
  obtain ⟨K', h'⟩ := h.comp_stop hτ hτT hpsd (κ := Unit) (F := fun _ => G) (fun _ => hG) hC
    (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => hL)
  have key := l2_coord2 h' () hqT
  have hz : ∀ (ω : Ω) (t : ℝ≥0) (u : ℝ), u ∈ uIcc (0 : ℝ) (min t (τ ω) : ℝ≥0) →
      u.toNNReal ≤ τ ω := fun ω t u hu => by
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hu
    rw [Real.toNNReal_le_iff_le_coe]
    exact hu.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))
  have eI : ∀ (t : ℝ≥0) (ω : Ω), (∫ u in ((0 : ℝ≥0) : ℝ)..t, itoGen G (X (min u.toNNReal (τ ω)) ω)
      (fun i => trunc (τ ω) (fun v => b i v ω) u)
      (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
      ∫ u in (0 : ℝ)..(min t (τ ω) : ℝ≥0), itoGen F (X u.toNNReal ω) (fun i => b i u ω)
        (fun i j => a i j u ω) := by
    intro t ω
    have hf : (fun u : ℝ => itoGen G (X (min u.toNNReal (τ ω)) ω)
        (fun i => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
        trunc (τ ω) fun u => itoGen F (X (min u.toNNReal (τ ω)) ω) (fun i => b i u ω)
          (fun i j => a i j u ω) := by
      funext u
      rw [ItoData.itoGen_congr (hX _ ω)]
      unfold trunc
      by_cases hu : u ≤ τ ω
      · simp only [hu, ite_true]
      · simp only [hu, ite_false]; exact itoGen_zero F _
    rw [hf, NNReal.coe_zero, integral_trunc_min]
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [min_eq_left (hz ω t u hu)]
  have eB : ∀ (t : ℝ≥0) (ω : Ω), (∫ u in (0 : ℝ)..t, brGen G G (X (min u.toNNReal (τ ω)) ω)
      (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
      ∫ u in (0 : ℝ)..(min t (τ ω) : ℝ≥0),
        brGen F F (X u.toNNReal ω) (fun i j => a i j u ω) := by
    intro t ω
    have hf : (fun u : ℝ => brGen G G (X (min u.toNNReal (τ ω)) ω)
        (fun i j => trunc (τ ω) (fun v => a i j v ω) u)) =
        trunc (τ ω) fun u => brGen F F (X (min u.toNNReal (τ ω)) ω) (fun i j => a i j u ω) := by
      funext u
      have hD : ∀ i, D1 G (X (min u.toNNReal (τ ω)) ω) i = D1 F (X (min u.toNNReal (τ ω)) ω) i :=
        fun i => by unfold D1; rw [(hX _ ω).fderiv_eq]
      unfold trunc brGen
      simp only [hD]
      by_cases hu : u ≤ τ ω
      · simp only [hu, ite_true]
      · simp only [hu, ite_false, zero_mul, Finset.sum_const_zero]
    rw [hf, integral_trunc_min]
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [min_eq_left (hz ω t u hu)]
  have e1 : ∀ (t : ℝ≥0) (ω : Ω), itoProc G (fun t ω => X (min t (τ ω)) ω)
        (fun i u ω => trunc (τ ω) (fun v => b i v ω) u)
        (fun i j u ω => trunc (τ ω) (fun v => a i j v ω) u) t ω =
      F (X (min t (τ ω)) ω) - ∫ u in (0 : ℝ)..(min t (τ ω) : ℝ≥0),
        itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) := fun t ω => by
    unfold itoProc genInt
    rw [eI, (hX t ω).self_of_nhds]
  simp only [e1, Semimart.Ab, eB] at key
  have hT' : ∀ ω, min T (τ ω) = τ ω := fun ω => min_eq_right (hτT ω)
  simp only [hT'] at key
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  ring

end Ito

/-- Path integrals of the generator up to the frozen clock, in real time. -/
theorem int_itoGen (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (S : ℝ) (θ0 t : ℝ≥0) (e : PlaneRay) :
    ∫ u in (0 : ℝ)..t, itoGen F (Yv p (S + min ((u.toNNReal : ℝ≥0) : ℝ) θ0) e)
        (fun i => trunc θ0 (fun v => dY p (N21_3Fin.pt S v) e i) u)
        (fun i j => trunc θ0 (fun v => uY (N21_3Fin.pt S v) e i * uY (N21_3Fin.pt S v) e j) u) =
      ∫ v in S..(S + min (t : ℝ) θ0), gen p F v e := by
  rw [← integral_trunc_pt (g := fun v => gen p F v e)]
  congr 1
  funext u
  rw [itoGen_trunc _ _ (fun v => dY p (N21_3Fin.pt S v) e) (fun v => uY (N21_3Fin.pt S v) e)]
  unfold trunc
  split_ifs with hu
  · have hpt : S + min ((u.toNNReal : ℝ≥0) : ℝ) θ0 = N21_3Fin.pt S u := by
      rw [Real.coe_toNNReal', min_eq_left (max_le hu θ0.2)]; rfl
    rw [hpt]; rfl
  · rfl

theorem int_brGen (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (S : ℝ) (θ0 t : ℝ≥0) (e : PlaneRay) :
    ∫ u in (0 : ℝ)..t, brGen F F (Yv p (S + min ((u.toNNReal : ℝ≥0) : ℝ) θ0) e)
        (fun i j => trunc θ0 (fun v => uY (N21_3Fin.pt S v) e i * uY (N21_3Fin.pt S v) e j) u) =
      ∫ v in S..(S + min (t : ℝ) θ0), dir p F v e ^ 2 := by
  rw [← integral_trunc_pt (g := fun v => dir p F v e ^ 2)]
  congr 1
  funext u
  rw [brGen_trunc _ _ _ (fun v => uY (N21_3Fin.pt S v) e)]
  unfold trunc
  split_ifs with hu
  · have hpt : S + min ((u.toNNReal : ℝ≥0) : ℝ) θ0 = N21_3Fin.pt S u := by
      rw [Real.coe_toNNReal', min_eq_left (max_le hu θ0.2)]; rfl
    rw [hpt]; exact (sq _).symm
  · rfl

namespace Stp

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
  (h : Stp p P F e S T θ)
include h

/-- **Itô's formula in mean up to the stop.** -/
theorem ito_mean {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiff ℝ 3 G) :
    ∫ ω, (G (Yv p (S + θ ω) (e ω)) - G (Yv p S (e ω)) -
      ∫ v in S..(S + θ ω), gen p G v (e ω)) ∂P = 0 := by
  obtain ⟨M, K, h1⟩ := h.ito_sg
  have key := h1.integral_mul_ito_eq_zero_smooth hG (zero_le : (0 : ℝ≥0) ≤ T)
    (ξ := fun _ => 1) stronglyMeasurable_const (fun _ => by simp)
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hT : min (T : ℝ) (θ ω) = θ ω := min_eq_right (NNReal.coe_le_coe.2 (h.le ω))
  simp only [one_mul, NNReal.coe_zero]
  rw [int_itoGen p G S (θ ω) T (e ω), hT, min_eq_left (θ ω).coe_nonneg, add_zero]

/-- **The isometry between a deterministic time and a stopping time, before the stop.** -/
theorem ito_l2 {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiff ℝ 3 G) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) {T1 : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T1) {q : ℝ≥0} (hq : ∀ ω, q ≤ τ ω) :
    ∫ ω, (G (Yv p (S + min (τ ω : ℝ) (θ ω)) (e ω)) - G (Yv p (S + min (q : ℝ) (θ ω)) (e ω)) -
      ∫ v in (S + min (q : ℝ) (θ ω))..(S + min (τ ω : ℝ) (θ ω)), gen p G v (e ω)) ^ 2 ∂P =
    ∫ ω, (∫ v in (S + min (q : ℝ) (θ ω))..(S + min (τ ω : ℝ) (θ ω)),
      dir p G v (e ω) ^ 2) ∂P := by
  obtain ⟨M, K, h1⟩ := h.ito_sg
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have key := l2_between h1 hτ hτT ((hq ω0).trans (hτT ω0))
    (fun u ω y => psd_rank (fun r => uY (N21_3Fin.pt S r) (e ω)) (θ ω) u y) hG
  simp only [int_itoGen, int_brGen, min_eq_left (hq _)] at key
  have eL : ∀ ω, ∫ v in (S + min (q : ℝ) (θ ω))..(S + min (τ ω : ℝ) (θ ω)), gen p G v (e ω) =
      _ := fun ω => int_sub (S := S) (continuous_gen p hG (e ω)) _ _
  have eR : ∀ ω, ∫ v in (S + min (q : ℝ) (θ ω))..(S + min (τ ω : ℝ) (θ ω)),
      dir p G v (e ω) ^ 2 = _ := fun ω => int_sub (S := S) ((continuous_dir p hG (e ω)).pow 2) _ _
  simp only [eL, eR]
  exact key

end Stp

end IGBlueprint.Lib.N22_1Pas
