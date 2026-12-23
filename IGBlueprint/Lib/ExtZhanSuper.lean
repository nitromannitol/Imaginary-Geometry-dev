import IGBlueprint.Lib.ExtZhanExit

/-! # The supermartingale inequality for discounted functions of the flow -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι]

/-- The discounted observable along the flow. -/
def disc (W : ℝ → ℝ) (x : ι → ℝ) (R F : (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-acc W x R t) * F (Xv W x t)

theorem Alive.contOn_disc {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R F : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) (hF : ContinuousOn F (Ord x)) :
    ContinuousOn (disc W x R F) (Ici 0) :=
  (Real.continuous_exp.comp_continuousOn (h.contOn_acc hx hR).neg).mul
    (hF.comp (h.contOn_Xv hx) fun _ hs => h.Xv_mem_Ord hx hs)

theorem Alive.disc_zero {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (R F : (ι → ℝ) → ℝ) : disc W x R F 0 = F x := by
  have : Xv W x 0 = x := funext fun i => h.X_zero (hx i)
  simp [disc, acc, this]

theorem Frame.measurable_disc (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R F : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) (hF : ContinuousOn F (Ord x))
    (t : ℝ≥0) : Measurable[𝓕 t] fun ω => disc (drive κ B ω) x R F t := by
  have h0 := fr.measurable_Xv hx t
  have h2 : ∀ ω, Xv (drive κ B ω) x t ∈ Ord x := fun ω => (fr.alive ω).Xv_mem_Ord hx t.coe_nonneg
  have h3 := @measurable_comp_contOn Ω (ι → ℝ) (𝓕 t) _ _ _ _ h0 _ h2 _ hF
  exact (Real.measurable_exp.comp (fr.measurable_acc hx hR t).neg).mul h3

/-- **Supermartingale inequality.** -/
theorem Frame.super [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R G : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R {y | ∀ i, 0 < y i}) (hF0 : ∀ y ∈ Ord x, 0 ≤ F y)
    (hG : ContinuousOn G (Ord x))
    (hG0 : ∀ y ∈ Ord x, 0 ≤ G y) (hgen : ∀ y ∈ Ord x, gen κ F y - R y * F y ≤ -G y)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, τ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x R F (τ ω)) ∂P +
      ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..τ ω, disc (drive κ B ω) x R G s) ∂P ≤
      ENNReal.ofReal (F x) := by
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨σ, hσ, hσT, hσK, hσe⟩ := fr.exists_exit hx T
  let ρ : ℕ → Ω → ℝ≥0 := fun n ω => min (σ n ω) (τ ω)
  have hρ : ∀ n, IsStoppingTime 𝓕 fun ω => (ρ n ω : WithTop ℝ≥0) := fun n => by
    simpa only [ρ, WithTop.coe_min] using (hσ n).min hτ
  have hGi : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (disc (drive κ B ω) x R G) volume 0 t :=
    fun ω t ht => intervalIntegrable_of_Ici ((fr.alive ω).contOn_disc hx hR hG) le_rfl ht
  have hdG : ∀ ω (s : ℝ), 0 ≤ s → 0 ≤ disc (drive κ B ω) x R G s := fun ω s hs =>
    mul_nonneg (Real.exp_pos _).le (hG0 _ ((fr.alive ω).Xv_mem_Ord hx hs))
  have hdF : ∀ ω (s : ℝ), 0 ≤ s → 0 ≤ disc (drive κ B ω) x R F s := fun ω s hs =>
    mul_nonneg (Real.exp_pos _).le (hF0 _ ((fr.alive ω).Xv_mem_Ord hx hs))
  have hGp : ∀ ω (t : ℝ≥0), 0 ≤ ∫ s in (0 : ℝ)..t, disc (drive κ B ω) x R G s := fun ω t =>
    intervalIntegral.integral_nonneg t.coe_nonneg fun s hs => hdG ω s hs.1
  have key : ∀ n, ∫⁻ ω, (ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
      ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) ∂P ≤
      ENNReal.ofReal (F x) := by
    intro n
    obtain ⟨K, hK, hKO, hKp⟩ := hσK n
    obtain ⟨h1, h2, h3⟩ := fr.ito hκ hx (isOpen_Ord x) (fun y hy => hy.1) hF hR hK hKO (hρ n)
      (fun ω => (min_le_right _ _).trans (hτT ω)) (fun ω t ht => hKp ω t (ht.trans (min_le_left _ _)))
    set I : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..ρ n ω, Real.exp (-acc (drive κ B ω) x R s) *
      (gen κ F (Xv (drive κ B ω) x s) - R (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s)) with hI
    have hpt : ∀ ω, (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s) ≤ -I ω := by
      intro ω
      rw [hI, ← intervalIntegral.integral_neg]
      have hgc : ContinuousOn (fun s => Real.exp (-acc (drive κ B ω) x R s) *
          (gen κ F (Xv (drive κ B ω) x s) - R (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s)))
          (Ici 0) := by
        have hXc := (fr.alive ω).contOn_Xv hx
        have hm : MapsTo (Xv (drive κ B ω) x) (Ici 0) (Ord x) := fun _ hs =>
          (fr.alive ω).Xv_mem_Ord hx hs
        have hO := isOpen_Ord x
        have hd1 : ContDiffOn ℝ 2 (fderiv ℝ F) (Ord x) := hF.fderiv_of_isOpen hO (by norm_num)
        have hd2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) (Ord x) :=
          hd1.continuousOn_fderiv_of_isOpen hO (by norm_num)
        have h2c : ContinuousOn (fun y : ι → ℝ => fun i => 2 / y i) (Ord x) :=
          continuousOn_pi.2 fun i => continuousOn_const.div (continuous_apply i).continuousOn
            fun y hy => (hy.1 i).ne'
        have hgenc : ContinuousOn (gen κ F) (Ord x) :=
          (hd1.continuousOn.clm_apply h2c).add (continuousOn_const.mul
            ((hd2.clm_apply continuousOn_const).clm_apply continuousOn_const))
        exact (Real.continuous_exp.comp_continuousOn ((fr.alive ω).contOn_acc hx hR).neg).mul
          ((hgenc.comp hXc hm).sub (((hR.mono fun y hy => hy.1).comp hXc hm).mul
            (hF.continuousOn.comp hXc hm)))
      refine intervalIntegral.integral_mono_on (ρ n ω).coe_nonneg (hGi ω _ (ρ n ω).coe_nonneg)
        (intervalIntegrable_of_Ici hgc le_rfl (ρ n ω).coe_nonneg).neg fun s hs => ?_
      have := hgen _ ((fr.alive ω).Xv_mem_Ord hx hs.1)
      simp only [disc]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    calc ∫⁻ ω, (ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
        ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω) + -I ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_add (hdF ω _ (ρ n ω).coe_nonneg) (hGp ω _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hpt ω])
      _ = ENNReal.ofReal (∫ ω, (disc (drive κ B ω) x R F (ρ n ω) + -I ω) ∂P) := by
          refine (ofReal_integral_eq_lintegral_ofReal (h1.add h2.neg) (ae_of_all _ fun ω => ?_)).symm
          exact add_nonneg (hdF ω _ (ρ n ω).coe_nonneg) ((hGp ω _).trans (hpt ω))
      _ = ENNReal.ofReal (F x) := by
          congr 1
          have := integral_add h1 h2.neg
          simp only [Pi.neg_apply] at this
          rw [integral_neg, h3] at this
          simp only [disc]
          rw [this]; ring
  rw [← lintegral_add_left']
  · have hlim : ∀ ω, Tendsto (fun n => ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
        ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) atTop
        (𝓝 (ENNReal.ofReal (disc (drive κ B ω) x R F (τ ω)) +
          ENNReal.ofReal (∫ s in (0 : ℝ)..τ ω, disc (drive κ B ω) x R G s))) := by
      intro ω
      obtain ⟨n₀, hn₀⟩ := hσe ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have : ρ n ω = τ ω := by simp only [ρ, hn₀ n hn]; exact min_eq_right (hτT ω)
      rw [this]
    have hmeas : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
        ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) P := by
      intro n
      have hstop : ∀ {f : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable[𝓕 t] (f t)) → (∀ ω, Continuous fun t => f t ω) →
          Measurable fun ω => f (ρ n ω) ω := by
        intro f hf hfc
        have h1 := Semimart.stronglyAdapted_stop (f := f) (fun s => (hf s).stronglyMeasurable) hfc
          (hρ n) T
        have h2 := h1.measurable.mono (𝓕.le T) le_rfl
        have h3 : ∀ ω, min T (ρ n ω) = ρ n ω := fun ω =>
          min_eq_right ((min_le_right _ _).trans (hτT ω))
        simpa only [h3] using h2
      have hA := hstop (f := fun t ω => disc (drive κ B ω) x R F t)
        (fun t => fr.measurable_disc hx hR hF.continuousOn t)
        (fun ω => continuous_nn ((fr.alive ω).contOn_disc hx hR hF.continuousOn))
      have hB := hstop (f := fun t ω => ∫ s in (0 : ℝ)..t, disc (drive κ B ω) x R G s)
        (fun t => @measurable_integral_of_cont Ω (𝓕 t) _ _ t.coe_nonneg
          (fun ω => ((fr.alive ω).contOn_disc hx hR hG).mono Icc_subset_Ici_self)
          fun s hs => (fr.measurable_disc hx hR hG ⟨s, hs.1⟩).mono
            (𝓕.mono (show (⟨s, hs.1⟩ : ℝ≥0) ≤ t from hs.2)) le_rfl)
        (fun ω => continuous_nn (Alive.contOn_primitive ((fr.alive ω).contOn_disc hx hR hG)))
      exact (hA.ennreal_ofReal.add hB.ennreal_ofReal).aemeasurable
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
          ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) atTop ∂P :=
          lintegral_congr fun ω => (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, (ENNReal.ofReal (disc (drive κ B ω) x R F (ρ n ω)) +
          ENNReal.ofReal (∫ s in (0 : ℝ)..ρ n ω, disc (drive κ B ω) x R G s)) ∂P) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal (F x) := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (key n)
  · have h1 := Semimart.stronglyAdapted_stop (f := fun t ω => disc (drive κ B ω) x R F t)
      (fun t => (fr.measurable_disc hx hR hF.continuousOn t).stronglyMeasurable)
      (fun ω => continuous_nn ((fr.alive ω).contOn_disc hx hR hF.continuousOn)) hτ T
    have h2 := h1.measurable.mono (𝓕.le T) le_rfl
    have h3 : ∀ ω, min T (τ ω) = τ ω := fun ω => min_eq_right (hτT ω)
    simp only [h3] at h2
    exact h2.ennreal_ofReal.aemeasurable

end IGBlueprint.Lib.ExtZhan
