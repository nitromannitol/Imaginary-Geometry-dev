import IGBlueprint.Lib.ExtZhanSuper

/-! # Passage to the limit under a moment of order above one, and Dynkin's formula -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

section UI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem tail_le {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) {y : ℝ} (h : K ≤ |y|) :
    |y| ≤ K ^ (-δ) * |y| ^ (1 + δ) := by
  have hy : 0 < |y| := hK.trans_le h
  rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_neg hK.le]
  have h1 : K ^ δ ≤ |y| ^ δ := Real.rpow_le_rpow hK.le h hδ.le
  have h2 : 0 < K ^ δ := Real.rpow_pos_of_pos hK δ
  rw [inv_mul_eq_div, le_div_iff₀ h2]
  exact mul_le_mul_of_nonneg_left h1 hy.le

/-- Pointwise convergence and a bounded moment of order `1 + δ` give convergence of integrals. -/
theorem tendsto_integral_of_moment {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (Y n) P) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ n, ∫⁻ ω, ENNReal.ofReal (|Y n ω| ^ (1 + δ)) ∂P ≤ ENNReal.ofReal C) :
    Integrable Z P ∧ Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
  have hbd : ∀ n (K : ℝ), 0 < K → ∫⁻ ω in {ω | K ≤ |Y n ω|}, ‖Y n ω‖ₑ ∂P ≤
      ENNReal.ofReal (K ^ (-δ) * C) := fun n K hK => by
    have h0 : 0 ≤ K ^ (-δ) := Real.rpow_nonneg hK.le _
    calc _ ≤ ∫⁻ ω in {ω | K ≤ |Y n ω|}, ENNReal.ofReal (K ^ (-δ)) *
          ENNReal.ofReal (|Y n ω| ^ (1 + δ)) ∂P := by
          have hs : NullMeasurableSet {ω | K ≤ |Y n ω|} P :=
            nullMeasurableSet_le aemeasurable_const (hm n).norm.aemeasurable
          refine lintegral_mono_ae ((ae_restrict_iff'₀ hs).2 (ae_of_all _ fun ω hω => ?_))
          rw [← ENNReal.ofReal_mul h0, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (tail_le hδ hK hω)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (K ^ (-δ)) * ENNReal.ofReal (|Y n ω| ^ (1 + δ)) ∂P :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (K ^ (-δ)) * ∫⁻ ω, ENNReal.ofReal (|Y n ω| ^ (1 + δ)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (K ^ (-δ)) * ENNReal.ofReal C := by gcongr; exact hC n
      _ = _ := (ENNReal.ofReal_mul h0).symm
  have hui : UnifIntegrable Y 1 P := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top hm fun ε hε => ?_
    have h0 : Tendsto (fun K : ℝ => K ^ (-δ) * C) atTop (𝓝 (0 * C)) :=
      (tendsto_rpow_neg_atTop hδ).mul_const C
    have h1 := ENNReal.tendsto_ofReal h0
    rw [zero_mul, ENNReal.ofReal_zero] at h1
    obtain ⟨K, hK, hK1⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
    refine ⟨⟨K, hK1.le⟩, fun n => ?_⟩
    have hs : NullMeasurableSet {ω | (⟨K, hK1.le⟩ : ℝ≥0) ≤ ‖Y n ω‖₊} P :=
      nullMeasurableSet_le aemeasurable_const (hm n).nnnorm.aemeasurable
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc _ = ∫⁻ ω in {ω | (⟨K, hK1.le⟩ : ℝ≥0) ≤ ‖Y n ω‖₊}, ‖Y n ω‖ₑ ∂P := by
          rw [← lintegral_indicator₀ hs]
          exact lintegral_congr fun ω => enorm_indicator_eq_indicator_enorm _ _
      _ = ∫⁻ ω in {ω | K ≤ |Y n ω|}, ‖Y n ω‖ₑ ∂P := rfl
      _ ≤ ENNReal.ofReal (K ^ (-δ) * C) := hbd n K hK1
      _ ≤ _ := hK.le
  have hYi : ∀ n, ∫⁻ ω, ‖Y n ω‖ₑ ∂P ≤ 1 + ENNReal.ofReal C := fun n => by
    calc _ ≤ ∫⁻ ω, (1 + ENNReal.ofReal (|Y n ω| ^ (1 + δ))) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_total 1 |Y n ω| with h | h
          · have := tail_le hδ one_pos h
            rw [Real.one_rpow, one_mul] at this; linarith
          · have := Real.rpow_nonneg (abs_nonneg (Y n ω)) (1 + δ); linarith
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (|Y n ω| ^ (1 + δ)) ∂P := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by gcongr; exact hC n
  have hZm : AEStronglyMeasurable Z P := aestronglyMeasurable_of_tendsto_ae atTop hm hl
  have hZi : Integrable Z P := by
    refine ⟨hZm, ?_⟩
    have h1 : ∫⁻ ω, ‖Z ω‖ₑ ∂P ≤ 1 + ENNReal.ofReal C := by
      calc _ = ∫⁻ ω, liminf (fun n => ‖Y n ω‖ₑ) atTop ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hl] with ω h
            exact h.enorm.liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω, ‖Y n ω‖ₑ ∂P) atTop :=
            lintegral_liminf_le' fun n => (hm n).enorm
        _ ≤ _ := by
            refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
            obtain ⟨n, hn⟩ := hb.exists
            exact hn.trans (hYi n)
    exact h1.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
  refine ⟨hZi, ?_⟩
  have h2 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
    (memLp_one_iff_integrable.2 hZi) hui hl
  refine tendsto_integral_of_L1' Z hZm (Eventually.of_forall fun n => ⟨hm n, ?_⟩) h2
  exact (hYi n).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

end UI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι]

theorem Frame.measurable_stop (fr : Frame κ P 𝓕 B) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContinuousOn F (Ord x))
    (hR : ContinuousOn R {y | ∀ i, 0 < y i}) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, τ ω ≤ T) :
    Measurable fun ω => disc (drive κ B ω) x R F (τ ω) := by
  have h1 := Semimart.stronglyAdapted_stop (f := fun t ω => disc (drive κ B ω) x R F t)
    (fun s => (fr.measurable_disc hx hR hF s).stronglyMeasurable)
    (fun ω => continuous_nn ((fr.alive ω).contOn_disc hx hR hF)) hτ T
  have h2 := h1.measurable.mono (𝓕.le T) le_rfl
  have h3 : ∀ ω, min T (τ ω) = τ ω := fun ω => min_eq_right (hτT ω)
  simpa only [h3] using h2

theorem contOn_gen_on {κ : ℝ} {O : Set (ι → ℝ)} (hO : IsOpen O) (hp : ∀ y ∈ O, ∀ i, 0 < y i)
    {F : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F O) : ContinuousOn (gen κ F) O := by
  have hd1 : ContDiffOn ℝ 2 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have hd2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) O :=
    hd1.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have h2c : ContinuousOn (fun y : ι → ℝ => fun i => 2 / y i) O :=
    continuousOn_pi.2 fun i => continuousOn_const.div (continuous_apply i).continuousOn
      fun y hy => (hp y hy i).ne'
  exact (hd1.continuousOn.clm_apply h2c).add (continuousOn_const.mul
    ((hd2.clm_apply continuousOn_const).clm_apply continuousOn_const))

/-- **Subsolutions increase in mean**, when a moment of order above one is bounded. -/
theorem Frame.sub_dyn [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R {y | ∀ i, 0 < y i})
    (hgen : ∀ y ∈ Ord x, 0 ≤ gen κ F y - R y * F y)
    {T : ℝ≥0} {δ C : ℝ} (hδ : 0 < δ)
    (hdom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x R F (σ ω)| ^ (1 + δ)) ∂P ≤ ENNReal.ofReal C)
    {τ₁ τ₂ : Ω → ℝ≥0} (h1 : IsStoppingTime 𝓕 fun ω => (τ₁ ω : WithTop ℝ≥0))
    (h2 : IsStoppingTime 𝓕 fun ω => (τ₂ ω : WithTop ℝ≥0)) (h12 : ∀ ω, τ₁ ω ≤ τ₂ ω)
    (hτT : ∀ ω, τ₂ ω ≤ T) :
    Integrable (fun ω => disc (drive κ B ω) x R F (τ₁ ω)) P ∧
    Integrable (fun ω => disc (drive κ B ω) x R F (τ₂ ω)) P ∧
    ∫ ω, disc (drive κ B ω) x R F (τ₁ ω) ∂P ≤ ∫ ω, disc (drive κ B ω) x R F (τ₂ ω) ∂P := by
  have hP := fr.bm.isProbabilityMeasure'
  obtain ⟨σ, hσ, hσT, hσK, hσe⟩ := fr.exists_exit hx T
  have hst : ∀ {τ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) → ∀ n,
      IsStoppingTime 𝓕 fun ω => ((min (σ n ω) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := fun h n => by
    simpa only [WithTop.coe_min] using (hσ n).min h
  have hlim : ∀ {τ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
      Integrable (fun ω => disc (drive κ B ω) x R F (τ ω)) P ∧
      Tendsto (fun n => ∫ ω, disc (drive κ B ω) x R F ((min (σ n ω) (τ ω) : ℝ≥0) : ℝ) ∂P) atTop
        (𝓝 (∫ ω, disc (drive κ B ω) x R F (τ ω) ∂P)) := fun {τ} h hT => by
    refine tendsto_integral_of_moment (C := C) (fun n => ?_) (ae_of_all _ fun ω => ?_) hδ
      fun n => hdom _ (hst h n) fun ω => (min_le_right _ _).trans (hT ω)
    · exact (fr.measurable_stop hx hF.continuousOn hR (hst h n)
        fun ω => (min_le_right _ _).trans (hT ω)).aestronglyMeasurable
    · obtain ⟨n₀, hn₀⟩ := hσe ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [hn₀ n hn, min_eq_right (hT ω)]
  obtain ⟨i1, l1⟩ := hlim h1 fun ω => (h12 ω).trans (hτT ω)
  obtain ⟨i2, l2⟩ := hlim h2 hτT
  refine ⟨i1, i2, le_of_tendsto_of_tendsto' l1 l2 fun n => ?_⟩
  obtain ⟨K, hK, hKO, hKp⟩ := hσK n
  have ito := fun {τ : Ω → ℝ≥0} (h : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) =>
    fr.ito hκ hx (isOpen_Ord x) (fun y hy => hy.1) hF hR hK hKO (hst h n)
      (fun ω => (min_le_left _ _).trans (hσT n ω)) (fun ω t ht => hKp ω t (ht.trans (min_le_left _ _)))
  obtain ⟨-, a2, a3⟩ := ito h1
  obtain ⟨-, b2, b3⟩ := ito h2
  simp only [disc]
  rw [a3, b3]
  refine add_le_add le_rfl (integral_mono a2 b2 fun ω => ?_)
  have hgc : ContinuousOn (fun s => Real.exp (-acc (drive κ B ω) x R s) *
      (gen κ F (Xv (drive κ B ω) x s) - R (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s)))
      (Ici 0) := by
    have hXc := (fr.alive ω).contOn_Xv hx
    have hm : MapsTo (Xv (drive κ B ω) x) (Ici 0) (Ord x) := fun _ hs =>
      (fr.alive ω).Xv_mem_Ord hx hs
    exact (Real.continuous_exp.comp_continuousOn ((fr.alive ω).contOn_acc hx hR).neg).mul
      ((((contOn_gen_on (isOpen_Ord x) (fun y hy => hy.1) hF)).comp hXc hm).sub
        (((hR.mono fun y hy => hy.1).comp hXc hm).mul (hF.continuousOn.comp hXc hm)))
  refine intervalIntegral.integral_mono_interval le_rfl (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.2 (min_le_min le_rfl (h12 ω))) ?_
    (intervalIntegrable_of_Ici hgc le_rfl (NNReal.coe_nonneg _))
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
  exact mul_nonneg (Real.exp_pos _).le (hgen _ ((fr.alive ω).Xv_mem_Ord hx hs.1.le))

theorem gen_neg' {F : (ι → ℝ) → ℝ} {y : ι → ℝ} : gen κ (fun z => -F z) y = -gen κ F y := by
  have h : fderiv ℝ (fun z => -F z) = fun z => -fderiv ℝ F z := funext fun z => fderiv_fun_neg
  rw [gen, gen, h, fderiv_fun_neg]
  simp only [neg_apply]; ring

/-- **Martingale equality.** -/
theorem Frame.mart_dyn [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {F R : (ι → ℝ) → ℝ} (hF : ContDiffOn ℝ 3 F (Ord x))
    (hR : ContinuousOn R {y | ∀ i, 0 < y i})
    (hgen : ∀ y ∈ Ord x, gen κ F y = R y * F y)
    {T : ℝ≥0} {δ C : ℝ} (hδ : 0 < δ)
    (hdom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x R F (σ ω)| ^ (1 + δ)) ∂P ≤ ENNReal.ofReal C)
    {τ₁ τ₂ : Ω → ℝ≥0} (h1 : IsStoppingTime 𝓕 fun ω => (τ₁ ω : WithTop ℝ≥0))
    (h2 : IsStoppingTime 𝓕 fun ω => (τ₂ ω : WithTop ℝ≥0)) (h12 : ∀ ω, τ₁ ω ≤ τ₂ ω)
    (hτT : ∀ ω, τ₂ ω ≤ T) :
    ∫ ω, disc (drive κ B ω) x R F (τ₁ ω) ∂P = ∫ ω, disc (drive κ B ω) x R F (τ₂ ω) ∂P := by
  have e : ∀ W : ℝ → ℝ, ∀ t, disc W x R (fun z => -F z) t = -disc W x R F t := fun W t => by
    simp [disc]
  refine le_antisymm (fr.sub_dyn hκ hx hF hR (fun y hy => by rw [hgen y hy, sub_self]) hδ hdom h1 h2
    h12 hτT).2.2 ?_
  have h := (fr.sub_dyn hκ hx (F := fun z => -F z) hF.neg hR (fun y hy => by
    rw [gen_neg', hgen y hy]; ring_nf; rfl) hδ (fun σ a b => by simpa only [e, abs_neg] using hdom σ a b)
    h1 h2 h12 hτT).2.2
  simp only [e, integral_neg] at h
  linarith

end IGBlueprint.Lib.ExtZhan
