import IGBlueprint.Lib.ExtBeffaraPair

/-!
# Measurability of the weights, and the mean of the pair weight
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- The inverse map only depends on the driver on `[0, t]`. -/
theorem fwdMapInv_congr {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hW' : Continuous W')
    (hW0' : W' 0 = 0) {t : ℝ} (ht : 0 ≤ t) (h : EqOn W W' (Icc 0 t)) {z : ℂ} (hz : z ∈ H) :
    fwdMapInv W t z = fwdMapInv W' t z := by
  rw [SLE8.fwdMapInv_eq_revMap_revDriver hW hW0 ht hz,
    SLE8.fwdMapInv_eq_revMap_revDriver hW' hW0' ht hz]
  refine ReverseFlow.revMap_congr_drive _ fun r hr => ?_
  simp only [SLE8.revDriver_apply]
  rw [h ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩, h ⟨ht, le_rfl⟩]

/-- The weight only depends on the driver on `[0, t]`. -/
theorem dens_congr {Λ δ a : ℝ} {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hW' : Continuous W') (hW0' : W' 0 = 0) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t)
    (h : EqOn W W' (Icc 0 t)) : dens Λ δ a W y t = dens Λ δ a W' y t := by
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have h1 : Good Λ δ W y t ↔ Good Λ δ W' y t := by
    unfold Good
    refine forall₂_congr fun s hs => ?_
    have : orb W y t s = orb W' y t s := by
      unfold orb
      refine fwdMapInv_congr (continuous_shiftDrive hW _) (shiftDrive_zero W _)
        (continuous_shiftDrive hW' _) (shiftDrive_zero W' _) hs.1 (fun r hr => ?_) hz
      simp only [shiftDrive]
      rw [h ⟨by linarith [hs.2, hr.1], by linarith [hr.2]⟩, h ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rw [this]
  have h2 : deriv (fwdMapInv W t) (y * Complex.I) = deriv (fwdMapInv W' t) (y * Complex.I) :=
    EventuallyEq.deriv_eq <| eventually_of_mem (isOpen_H.mem_nhds hz) fun u hu =>
      fwdMapInv_congr hW hW0 hW' hW0' ht h hu
  unfold dens
  rw [h2]
  by_cases hG : Good Λ δ W y t
  · rw [if_pos hG, if_pos (h1.1 hG)]
  · rw [if_neg hG, if_neg (fun h => hG (h1.2 h))]

/-- Positivity along a compact interval is a measurable event. -/
theorem measurableSet_forall_pos {Ω : Type*} [MeasurableSpace Ω] {h : ℝ → Ω → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ ω, ContinuousOn (h · ω) (Icc 0 t))
    (hm : ∀ s ∈ Icc (0 : ℝ) t, Measurable (h s)) :
    MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ) t, 0 < h s ω} := by
  let π : ℝ → Icc (0 : ℝ) t := projIcc 0 t ht
  have hπ : DenseRange fun q : ℚ => π q :=
    (projIcc_surjective ht).denseRange.comp Rat.denseRange_cast continuous_projIcc
  have e : {ω | ∀ s ∈ Icc (0 : ℝ) t, 0 < h s ω} =
      ⋃ n : ℕ, ⋂ q : ℚ, {ω | 1 / ((n : ℝ) + 1) ≤ h (π q) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hr : Continuous fun x : Icc (0 : ℝ) t => h x ω := continuousOn_iff_continuous_domRestrict.1 (hc ω)
    constructor
    · intro hω
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) (hc ω)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hω x hx)
      exact ⟨n, fun q => hn.le.trans (hmin (π q).2)⟩
    · rintro ⟨n, hn⟩ s hs
      have hcl : IsClosed {x : Icc (0 : ℝ) t | 1 / ((n : ℝ) + 1) ≤ h x ω} :=
        isClosed_le continuous_const hr
      have : (⟨s, hs⟩ : Icc (0 : ℝ) t) ∈ {x : Icc (0 : ℝ) t | 1 / ((n : ℝ) + 1) ≤ h x ω} := by
        rw [← hcl.closure_eq]
        refine closure_mono ?_ (hπ ⟨s, hs⟩)
        rintro _ ⟨q, rfl⟩; exact hn q
      exact lt_of_lt_of_le (by positivity) this
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    measurableSet_le measurable_const (hm _ (π q).2)

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem measurable_dens (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    Measurable fun ω => dens Λ δ a (drive κ B ω) y t := by
  have hz : (y : ℂ) * Complex.I ∈ H := mulI_mem hy
  have hd := (SLE8.SpaceFilling.measurable_fwdMapInv_deriv_drive hBm hBc hB0 κ ht hz).2
  have hset : MeasurableSet {ω | Good Λ δ (drive κ B ω) y t} := by
    have hV : ∀ ω, Continuous (SLE8.revDriver (drive κ B ω) t) := fun ω =>
      SLE8.continuous_revDriver (continuous_drive_path (hBc ω)) t
    have e : {ω | Good Λ δ (drive κ B ω) y t} = {ω | ∀ s ∈ Icc (0 : ℝ) t,
        0 < Λ * (revMap (SLE8.revDriver (drive κ B ω) t) s (y * Complex.I)).im ^ (1 - δ) -
          ‖revMap (SLE8.revDriver (drive κ B ω) t) s (y * Complex.I)‖} := by
      ext ω
      simp only [mem_ofPred_eq, sub_pos]
      exact good_iff (continuous_drive_path (hBc ω)) hy
    rw [e]
    refine measurableSet_forall_pos ht (fun ω => ?_) fun s hs => ?_
    · have hc : ContinuousOn (fun s => revMap (SLE8.revDriver (drive κ B ω) t) s (y * Complex.I))
          (Icc 0 t) := by
        have h1 : ContinuousOn (fun s => SLE8.revFlow (SLE8.revDriver (drive κ B ω) t) s
            (y * Complex.I)) (Icc 0 t) := fun s hs =>
          (SLE8.hasDerivWithinAt_revFlow (hV ω) hz ht hs).continuousWithinAt
        refine (h1.sub (Complex.continuous_ofReal.comp (hV ω)).continuousOn).congr fun s _ => ?_
        exact SLE8.revMap_eq_revFlow_sub _ _ _
      refine ContinuousOn.sub (continuousOn_const.mul ?_) hc.norm
      exact (Complex.continuous_im.comp_continuousOn hc).rpow_const fun s hs =>
        Or.inl (TwoPoint.im_revMap_pos (hV ω) hz hs.1).ne'
    · have h1 : (fun ω => revMap (SLE8.revDriver (drive κ B ω) t) s (y * Complex.I)) =
          fun ω => revMap (drive κ (revBM B t.toNNReal) ω) s (y * Complex.I) := by
        funext ω
        exact (ReverseFlow.revMap_congr_drive _ (fun r hr =>
          drive_revBM_eqOn κ B ω ⟨hr.1, hr.2.trans hs.2⟩)).symm
      have h2 : Measurable fun ω => revMap (SLE8.revDriver (drive κ B ω) t) s (y * Complex.I) := by
        rw [h1]
        exact ReverseFlow.measurable_revMap_drive κ _ (fun u => SLE8.measurable_revBM hBm _ u)
          (fun ω => SLE8.continuous_revBM hBc _ ω) _ hz hs.1
      fun_prop
  unfold dens
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- The Brownian motion after time `t`. -/
def shiftB (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ≥0 → Ω → ℝ := fun u ω => B (t + u) ω - B t ω

/-- The Brownian motion stopped at time `t`. -/
def stopB (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ≥0 → Ω → ℝ := fun u ω => B (min u t) ω

omit mΩ in
theorem shiftB_cont (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0) (ω : Ω) :
    Continuous (shiftB B t · ω) := by
  unfold shiftB
  exact ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const

omit mΩ in
theorem shiftB_zero (t : ℝ≥0) (ω : Ω) : shiftB B t 0 ω = 0 := by simp [shiftB]

omit mΩ in
theorem drive_shiftB_eqOn (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (s : ℝ) :
    EqOn (shiftDrive (drive κ B ω) t) (drive κ (shiftB B t) ω) (Icc 0 s) := fun u hu => by
  unfold shiftB
  rw [drive_shift κ B t ω hu.1]; rfl

omit mΩ in
theorem drive_stopB_eqOn (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EqOn (drive κ B ω) (drive κ (stopB B t) ω) (Icc 0 t) := fun u hu => by
  simp only [stopB, drive]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]

omit mΩ in
/-- The pair weight in terms of the shifted Brownian motion. -/
theorem pairW_drive (hBc : ∀ ω, Continuous (B · ω)) (κ Λ δ a : ℝ) {y s : ℝ} (t : ℝ≥0) (hy : 0 < y)
    (hs : 0 ≤ s) (ω : Ω) :
    pairW Λ δ a (drive κ B ω) y t s = dens Λ δ a (drive κ (shiftB B t) ω) y s *
      ENNReal.ofReal ((fwdMapInv (drive κ (shiftB B t) ω) s (y * Complex.I)).im ^ (-a)) *
        dens Λ δ a (drive κ B ω) y t := by
  have hW := continuous_drive_path (κ := κ) (hBc ω)
  have hW' := continuous_drive_path (κ := κ) (shiftB_cont hBc t ω)
  have hW0' : drive κ (shiftB B t) ω 0 = 0 := drive_zero (shiftB_zero t ω)
  have h := drive_shiftB_eqOn κ B t ω s
  unfold pairW
  rw [dens_congr (continuous_shiftDrive hW _) (shiftDrive_zero _ _) hW' hW0' hy hs h,
    fwdMapInv_congr (continuous_shiftDrive hW _) (shiftDrive_zero _ _) hW' hW0' hs h (mulI_mem hy)]

theorem measurable_weight (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    Measurable fun ω => dens Λ δ a (drive κ B ω) y t *
      ENNReal.ofReal ((fwdMapInv (drive κ B ω) t (y * Complex.I)).im ^ (-a)) := by
  have h1 := measurable_dens hBm hBc hB0 κ Λ δ a hy ht
  have h2 := (SLE8.SpaceFilling.measurable_fwdMapInv_deriv_drive hBm hBc hB0 κ ht (mulI_mem hy)).1
  exact h1.mul (by fun_prop)

theorem shiftB_meas (hBm : ∀ t, Measurable (B t)) (t u : ℝ≥0) : Measurable (shiftB B t u) :=
  (hBm _).sub (hBm _)

theorem measurable_pairW (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y s : ℝ} (t : ℝ≥0) (hy : 0 < y) (hs : 0 ≤ s) :
    Measurable fun ω => pairW Λ δ a (drive κ B ω) y t s := by
  simp only [pairW_drive hBc κ Λ δ a t hy hs]
  exact (measurable_weight (shiftB_meas hBm t) (shiftB_cont hBc t) (shiftB_zero t) κ Λ δ a hy hs).mul
    (measurable_dens hBm hBc hB0 κ Λ δ a hy t.2)

/-- **Decoupling.** -/
theorem lintegral_pairW (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y s : ℝ} (t : ℝ≥0)
    (hy : 0 < y) (hs : 0 ≤ s) :
    ∫⁻ ω, pairW Λ δ a (drive κ B ω) y t s ∂P =
      (∫⁻ ω, dens Λ δ a (drive κ (shiftB B t) ω) y s *
        ENNReal.ofReal ((fwdMapInv (drive κ (shiftB B t) ω) s (y * Complex.I)).im ^ (-a)) ∂P) *
      ∫⁻ ω, dens Λ δ a (drive κ B ω) y t ∂P := by
  simp only [pairW_drive hBc κ Λ δ a t hy hs]
  have hind := (isBrownianReal_shift_indep hB κ t).2.1
  have hMf : MeasurableSpace.comap (fun ω u => shiftB B t u ω) inferInstance ≤ mΩ :=
    Measurable.comap_le (Measurable.of_eval fun u => shiftB_meas hBm t u)
  have hMg : MeasurableSpace.comap (fun ω (r : Set.Iic t) => B r ω) inferInstance ≤ mΩ :=
    Measurable.comap_le (Measurable.of_eval fun u => hBm _)
  refine lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMf hMg hind ?_ ?_
  · refine measurable_weight
      (mΩ := MeasurableSpace.comap (fun ω u => shiftB B t u ω) inferInstance) (B := shiftB B t)
      (fun u => ?_) (shiftB_cont hBc t) (shiftB_zero t) κ Λ δ a hy hs
    exact (measurable_pi_apply u).comp (comap_measurable (fun ω u => shiftB B t u ω))
  · have e : (fun ω => dens Λ δ a (drive κ B ω) y t) =
        fun ω => dens Λ δ a (drive κ (stopB B t) ω) y t := by
      funext ω
      exact dens_congr (continuous_drive_path (hBc ω)) (drive_zero (hB0 ω))
        (continuous_drive_path ((hBc ω).comp (continuous_id.min continuous_const)))
        (drive_zero (by simp [stopB, hB0])) hy t.2 (drive_stopB_eqOn κ B t ω)
    rw [e]
    refine measurable_dens
      (mΩ := MeasurableSpace.comap (fun ω (r : Set.Iic t) => B r ω) inferInstance) (B := stopB B t)
      (fun u => ?_) (fun ω => (hBc ω).comp (continuous_id.min continuous_const))
      (fun ω => by simp [stopB, hB0]) κ Λ δ a hy t.2
    exact (measurable_pi_apply (⟨min u t, mem_Iic.2 (min_le_right u t)⟩ : Set.Iic t)).comp
      (comap_measurable (fun ω (r : Set.Iic t) => B r ω))

end

variable {κ r δ Λ : ℝ}

/-- **Mean of the pair weight.** -/
theorem Par.pair (hp : Par κ r δ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) → ∀ y t : ℝ, 0 < y → y ≤ 1 → t ∈ Icc (1 : ℝ) 2 →
      (∀ s : ℝ, 0 < s → ∫⁻ ω, pairW Λ δ (rsLam κ r) (drive κ B ω) y t s ∂P ≤
        ENNReal.ofReal (C * (y ^ rsZeta κ r) ^ 2 *
          s ^ (-((rsLam κ r + rsZeta κ r) / (2 - 2 * δ))))) ∧
      ∫⁻ ω, pairW Λ δ (rsLam κ r) (drive κ B ω) y t 0 ∂P ≤
        ENNReal.ofReal (C * y ^ rsZeta κ r * y ^ (-rsLam κ r)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hp.upper
  obtain ⟨C₂, hC₂, h₂⟩ := hp.upper'
  refine ⟨C₁ * C₂ + C₂, by positivity, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 y t hy hy1 ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hyz : 0 ≤ y ^ rsZeta κ r := by positivity
  have hd := h₂ hB hBc hBm hB0 y t hy hy1 ht
  constructor
  · intro s hs
    have h := lintegral_pairW hB hBm hBc hB0 κ Λ δ (rsLam κ r) ⟨t, ht0⟩ hy hs.le
    refine (le_of_eq h).trans ?_
    have hB' : IsBrownianReal (shiftB B ⟨t, ht0⟩) P := (isBrownianReal_shift_indep hB κ _).1
    refine (mul_le_mul' (h₁ hB' (shiftB_cont hBc _) (shiftB_meas hBm _) (shiftB_zero _) y s hy hs)
      hd).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C₂ * (y ^ rsZeta κ r) ^ 2 * s ^ (-((rsLam κ r + rsZeta κ r) / (2 - 2 * δ))) := by
      positivity
    nlinarith
  · refine (lintegral_mono fun ω => pairW_zero_le (continuous_drive_path (hBc ω)) hy).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hd _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ y ^ rsZeta κ r * y ^ (-rsLam κ r) := by positivity
    have : 0 ≤ C₁ * C₂ * (y ^ rsZeta κ r * y ^ (-rsLam κ r)) := by positivity
    nlinarith

end IGBlueprint.Lib.ExtBeffara
