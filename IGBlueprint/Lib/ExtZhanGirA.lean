import IGBlueprint.Lib.ExtZhanTail

/-! # Dynkin's formula for a discount rate defined on the ordered region only -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι] {W : ℝ → ℝ}

theorem Alive.contOn_comp' (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {R : (ι → ℝ) → ℝ}
    (hR : ContinuousOn R (Ord x)) : ContinuousOn (fun s => R (Xv W x s)) (Ici 0) :=
  hR.comp (h.contOn_Xv hx) fun _ hs => h.Xv_mem_Ord hx hs

theorem Alive.contOn_acc' (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {R : (ι → ℝ) → ℝ}
    (hR : ContinuousOn R (Ord x)) : ContinuousOn (acc W x R) (Ici 0) :=
  Alive.contOn_primitive (h.contOn_comp' hx hR)

theorem Alive.contOn_disc' (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {R F : (ι → ℝ) → ℝ}
    (hR : ContinuousOn R (Ord x)) (hF : ContinuousOn F (Ord x)) :
    ContinuousOn (disc W x R F) (Ici 0) :=
  (Real.continuous_exp.comp_continuousOn (h.contOn_acc' hx hR).neg).mul (h.contOn_comp' hx hF)

theorem Frame.measurable_comp' (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R (Ord x)) {s : ℝ} (hs : 0 ≤ s) {t : ℝ≥0}
    (hst : s ≤ t) : Measurable[𝓕 t] fun ω => R (Xv (drive κ B ω) x s) := by
  have h0 := fr.measurable_Xv hx ⟨s, hs⟩
  have h2 : ∀ ω, Xv (drive κ B ω) x s ∈ Ord x := fun ω => (fr.alive ω).Xv_mem_Ord hx hs
  exact (@measurable_comp_contOn Ω (ι → ℝ) (𝓕 ⟨s, hs⟩) _ _ _ _ h0 _ h2 _ hR).mono
    (𝓕.mono (show (⟨s, hs⟩ : ℝ≥0) ≤ t from hst)) le_rfl

theorem Frame.measurable_acc' (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R (Ord x)) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => acc (drive κ B ω) x R t :=
  @measurable_integral_of_cont Ω (𝓕 t) _ _ t.coe_nonneg
    (fun ω => ((fr.alive ω).contOn_comp' hx hR).mono Icc_subset_Ici_self)
    fun _ hs => fr.measurable_comp' hx hR hs.1 hs.2

theorem Frame.measurable_disc' (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R F : (ι → ℝ) → ℝ} (hR : ContinuousOn R (Ord x)) (hF : ContinuousOn F (Ord x)) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => disc (drive κ B ω) x R F t :=
  (Real.measurable_exp.comp (fr.measurable_acc' hx hR t).neg).mul
    (fr.measurable_comp' hx hF t.coe_nonneg le_rfl)

theorem Frame.measurable_stop' (fr : Frame κ P 𝓕 B) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContinuousOn F (Ord x))
    (hR : ContinuousOn R (Ord x)) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, τ ω ≤ T) :
    Measurable fun ω => disc (drive κ B ω) x R F (τ ω) := by
  have h1 := Semimart.stronglyAdapted_stop (f := fun t ω => disc (drive κ B ω) x R F t)
    (fun s => (fr.measurable_disc' hx hR hF s).stronglyMeasurable)
    (fun ω => continuous_nn ((fr.alive ω).contOn_disc' hx hR hF)) hτ T
  have h2 := h1.measurable.mono (𝓕.le T) le_rfl
  have h3 : ∀ ω, min T (τ ω) = τ ω := fun ω => min_eq_right (hτT ω)
  simpa only [h3] using h2

/-- Dynkin's formula when `F` solves the equation, up to the exit from a compact set. -/
theorem Frame.dynkin_eq [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R (Ord x)) (hgen : ∀ y ∈ Ord x, gen κ F y = R y * F y)
    {K : Set (ι → ℝ)} (hK : IsCompact K) (hKU : K ⊆ Ord x) {T : ℝ≥0} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσT : ∀ ω, σ ω ≤ T)
    (hp : ∀ ω (t : ℝ≥0), t ≤ σ ω → Xv (drive κ B ω) x t ∈ K) :
    Integrable (fun ω => disc (drive κ B ω) x R F (σ ω)) P ∧
      ∫ ω, disc (drive κ B ω) x R F (σ ω) ∂P = F x := by
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.restrict R, (hR.mono hKU).restrict⟩ : C(K, ℝ))
  have hgK : ∀ y ∈ K, g y = R y := fun y hy => congrFun (congrArg DFunLike.coe hg) ⟨y, hy⟩
  obtain ⟨h1, -, h3⟩ := fr.ito hκ hx (isOpen_Ord x) (fun y hy => hy.1) hF
    (g.continuous.continuousOn (s := {y | ∀ i, 0 < y i})) hK hKU hσ hσT hp
  have ha : ∀ ω (t : ℝ≥0), t ≤ σ ω → acc (drive κ B ω) x g t = acc (drive κ B ω) x R t := by
    intro ω t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    exact hgK _ (hp ω ⟨s, hs.1⟩ ((show (⟨s, hs.1⟩ : ℝ≥0) ≤ t from hs.2).trans ht))
  have e1 : (fun ω => Real.exp (-acc (drive κ B ω) x g (σ ω)) * F (Xv (drive κ B ω) x (σ ω))) =
      fun ω => disc (drive κ B ω) x R F (σ ω) := funext fun ω => by rw [ha ω _ le_rfl, disc]
  have e2 : ∀ ω, (∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (drive κ B ω) x g s) *
      (gen κ F (Xv (drive κ B ω) x s) - g (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s))) = 0 := by
    intro ω
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp)
    rw [uIcc_of_le (σ ω).coe_nonneg] at hs
    have hk := hp ω ⟨s, hs.1⟩ hs.2
    change Xv (drive κ B ω) x s ∈ K at hk
    simp only [hgK _ hk, hgen _ (hKU hk), sub_self, mul_zero]
  rw [e1] at h1 h3
  simp only [e2, integral_zero, add_zero] at h3
  exact ⟨h1, h3⟩

/-- Positive solutions give supermartingales. -/
theorem Frame.super' [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R (Ord x)) (hF0 : ∀ y ∈ Ord x, 0 ≤ F y)
    (hgen : ∀ y ∈ Ord x, gen κ F y = R y * F y)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x R F (τ ω)) ∂P ≤ ENNReal.ofReal (F x) := by
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨σ, hσ, hσT, hσK, hσe⟩ := fr.exists_exit hx T
  have hst : ∀ n, IsStoppingTime 𝓕 fun ω => ((min (σ n ω) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := fun n => by
    simpa only [WithTop.coe_min] using (hσ n).min hτ
  have hle : ∀ n ω, min (σ n ω) (τ ω) ≤ T := fun n ω => (min_le_right _ _).trans (hτT ω)
  calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal
        (disc (drive κ B ω) x R F ((min (σ n ω) (τ ω) : ℝ≥0) : ℝ))) atTop ∂P := by
        refine lintegral_congr fun ω => (Tendsto.liminf_eq ?_).symm
        obtain ⟨n₀, hn₀⟩ := hσe ω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        rw [hn₀ n hn, min_eq_right (hτT ω)]
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
        (disc (drive κ B ω) x R F ((min (σ n ω) (τ ω) : ℝ≥0) : ℝ)) ∂P) atTop :=
        lintegral_liminf_le fun n => (fr.measurable_stop' hx hF.continuousOn hR (hst n)
          (hle n)).ennreal_ofReal
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        obtain ⟨K, hK, hKO, hKp⟩ := hσK n
        obtain ⟨h1, h2⟩ := fr.dynkin_eq hκ hx hF hR hgen hK hKO (hst n) (hle n)
          fun ω t ht => hKp ω t (ht.trans (min_le_left _ _))
        refine hn.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun ω => ?_), h2]
        exact mul_nonneg (Real.exp_pos _).le (hF0 _ ((fr.alive ω).Xv_mem_Ord hx (NNReal.coe_nonneg _)))

/-- The martingale property on past events under a moment of order above one. -/
theorem Frame.mart' [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R (Ord x)) (hgen : ∀ y ∈ Ord x, gen κ F y = R y * F y)
    {δ C : ℝ} (hδ : 0 < δ) {s t : ℝ≥0} (hst : s ≤ t)
    (hdom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ t) →
      ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x R F (σ ω)| ^ (1 + δ)) ∂P ≤ ENNReal.ofReal C)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, disc (drive κ B ω) x R F t ∂P = ∫ ω in A, disc (drive κ B ω) x R F s ∂P := by
  have hP := fr.bm.isProbabilityMeasure'
  classical
  obtain ⟨σ, hσ, hσT, hσK, hσe⟩ := fr.exists_exit hx t
  have hmin : ∀ {τ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) → ∀ n,
      IsStoppingTime 𝓕 fun ω => ((min (σ n ω) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := fun h n => by
    simpa only [WithTop.coe_min] using (hσ n).min h
  have hval : ∀ {τ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ t) →
      Integrable (fun ω => disc (drive κ B ω) x R F (τ ω)) P ∧
      ∫ ω, disc (drive κ B ω) x R F (τ ω) ∂P = F x := fun {τ} h hT => by
    have hlim := tendsto_integral_of_moment (P := P) (C := C)
      (Y := fun n ω => disc (drive κ B ω) x R F ((min (σ n ω) (τ ω) : ℝ≥0) : ℝ))
      (Z := fun ω => disc (drive κ B ω) x R F (τ ω)) (fun n =>
        (fr.measurable_stop' hx hF.continuousOn hR (hmin h n)
          fun ω => (min_le_right _ _).trans (hT ω)).aestronglyMeasurable) (ae_of_all _ fun ω => by
        obtain ⟨n₀, hn₀⟩ := hσe ω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        rw [hn₀ n hn, min_eq_right (hT ω)]) hδ
      fun n => hdom _ (hmin h n) fun ω => (min_le_right _ _).trans (hT ω)
    refine ⟨hlim.1, tendsto_nhds_unique hlim.2 (tendsto_const_nhds.congr fun n => ?_)⟩
    obtain ⟨K, hK, hKO, hKp⟩ := hσK n
    exact (fr.dynkin_eq hκ hx hF hR hgen hK hKO (hmin h n) (fun ω => (min_le_right _ _).trans (hT ω))
      fun ω t ht => hKp ω t (ht.trans (min_le_left _ _))).2.symm
  let τ : Ω → ℝ≥0 := A.piecewise (fun _ => t) fun _ => s
  have hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := by
    have := (isStoppingTime_const 𝓕 t).piecewise_of_le (isStoppingTime_const 𝓕 s) (i := s) (s := A)
      (fun _ => by exact_mod_cast hst) (fun _ => le_rfl) hA
    have e : (fun ω => (τ ω : WithTop ℝ≥0)) =
        A.piecewise (fun _ => (t : WithTop ℝ≥0)) fun _ => (s : WithTop ℝ≥0) := by
      funext ω
      by_cases hω : ω ∈ A
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]; simp [τ, hω]; rfl
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω]; simp [τ, hω]; rfl
    rw [e]; exact this
  have hτ2 : ∀ ω, τ ω ≤ t := fun ω => by by_cases hω : ω ∈ A <;> simp [τ, hω, hst]
  have hAm : MeasurableSet A := 𝓕.le s _ hA
  obtain ⟨i1, v1⟩ := hval (isStoppingTime_const 𝓕 s) fun _ => hst
  obtain ⟨i2, v2⟩ := hval hτ hτ2
  have h12 := v2.trans v1.symm
  rw [← integral_add_compl hAm i1, ← integral_add_compl hAm i2] at h12
  have e1 : ∫ ω in A, disc (drive κ B ω) x R F (τ ω) ∂P = ∫ ω in A, disc (drive κ B ω) x R F t ∂P :=
    setIntegral_congr_fun hAm fun ω hω => by simp [τ, hω]
  have e2 : ∫ ω in Aᶜ, disc (drive κ B ω) x R F (τ ω) ∂P = ∫ ω in Aᶜ, disc (drive κ B ω) x R F s ∂P :=
    setIntegral_congr_fun hAm.compl fun ω hω => by
      have : ω ∉ A := hω
      simp [τ, this]
  rw [e1, e2] at h12
  linarith

end IGBlueprint.Lib.ExtZhan
