import IGBlueprint.Lib.ExtZhanBes
import IGBlueprint.Lib.ExtZhanCoup
import InteractingSLE.Spec.Sec2.OneForceExists

/-! # The limit process on the canonical path space -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM toCPath measurable_toCPath measurable_canonBM continuous_canonBM
  map_toCPath_eq)
open InteractingSLE.Bessel
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {κ l : ℝ} {μ : Measure CPath}

/-- The gap process and the driver as functions of the driving path. -/
def UP (κ l : ℝ) (c : CPath) (t : ℝ) : ℝ :=
  √κ * besselProc ((2 + κ * l) / κ) 0 (fun t c => -canonBM t c) t.toNNReal c
def WP (κ l : ℝ) (c : CPath) (t : ℝ) : ℝ :=
  2 * ((UP κ l c t + drive κ canonBM c t) / (2 + κ * l)) - UP κ l c t

theorem half_le (hκ : 0 < κ) (hl : lc κ ≤ l) : κ / 2 ≤ 2 + κ * l := by
  have h1 : κ / 2 - 2 = κ * lc κ := by rw [lc]; field_simp
  have := mul_le_mul_of_nonneg_left hl hκ.le
  linarith

theorem ae_limP (hκ : 0 < κ) (hl : lc κ ≤ l) (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ c ∂μ, LimP (2 + κ * l) (drive κ canonBM c) (UP κ l c) (WP κ l c) := by
  have hh := half_le hκ hl
  have hs := Real.sqrt_pos.2 hκ
  have hss : √κ * √κ = κ := Real.mul_self_sqrt hκ.le
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  filter_upwards [ae_bessel_pos (c := (2 + κ * l) / κ) hμ.toIsPreBrownianReal.neg
    (fun c => (continuous_canonBM c).neg) (fun r => (measurable_canonBM r).neg)
    (by rw [le_div_iff₀ hκ]; linarith), hμ.eval_zero_ae_eq_zero] with c ⟨hb', hpos⟩ h0
  have hb : IsBesselPath ((2 + κ * l) / κ) 0 (fun t => -canonBM t c)
    (fun t => besselProc ((2 + κ * l) / κ) 0 (fun t c => -canonBM t c) t c) := hb'
  have hc2 : (2 + κ * l) ≠ 0 := by linarith
  have hd0 : drive κ canonBM c 0 = 0 := by simp [drive, h0]
  have hUc : Continuous (UP κ l c) := continuous_const.mul hb.continuous_real
  have hdc : Continuous (drive κ canonBM c) := drive_cont c.2
  have hU0 : UP κ l c 0 = 0 := by
    have := hb.2.2.2.2 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, h0] at this
    simp only [UP, Real.toNNReal_zero]
    rw [this]; simp
  have hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 1 / UP κ l c s) volume 0 t := fun t ht => by
    have := (hb.2.2.2.1 t.toNNReal).const_mul (√κ)⁻¹
    rw [Real.coe_toNNReal t ht] at this
    refine this.congr fun s _ => ?_
    simp only [UP, one_div, mul_inv]
  have heq : ∀ t, 0 ≤ t → UP κ l c t = -drive κ canonBM c t +
      (2 + κ * l) * ∫ s in (0 : ℝ)..t, 1 / UP κ l c s := fun t ht => by
    have h1 := hb.2.2.2.2 t.toNNReal
    rw [Real.coe_toNNReal t ht] at h1
    have e : (∫ s in (0 : ℝ)..t, (2 + κ * l) / κ / besselProc ((2 + κ * l) / κ) 0
        (fun t c => -canonBM t c) s.toNNReal c) =
        (2 + κ * l) / √κ * ∫ s in (0 : ℝ)..t, 1 / UP κ l c s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [UP]
      generalize besselProc ((2 + κ * l) / κ) 0 (fun t c => -canonBM t c) s.toNNReal c = z
      have hk : κ⁻¹ = (√κ)⁻¹ * (√κ)⁻¹ := by rw [← mul_inv, hss]
      simp only [div_eq_mul_inv, mul_inv, one_mul, hk]; ring
    have h2 : UP κ l c t = √κ * (0 + -canonBM t.toNNReal c + (2 + κ * l) / √κ *
        ∫ s in (0 : ℝ)..t, 1 / UP κ l c s) := by
      rw [← e]; exact congrArg (√κ * ·) h1
    rw [h2, drive]; field_simp; ring
  refine ⟨hUc, ?_, hU0, ?_, fun t ht => mul_pos hs (hpos _ (Real.toNNReal_pos.2 ht)), hi, heq,
    fun t ht => ?_⟩
  · exact (continuous_const.mul ((hUc.add hdc).div_const _)).sub hUc
  · simp [WP, hU0, hd0]
  · have h3 : UP κ l c t + drive κ canonBM c t = (2 + κ * l) * ∫ s in (0 : ℝ)..t, 1 / UP κ l c s := by
      linarith [heq t ht]
    rw [WP, h3, mul_div_cancel_left₀ _ hc2]

theorem measurable_UP (hκ : 0 < κ) (hl : lc κ ≤ l) (t : ℝ) : Measurable fun c => UP κ l c t := by
  have hm : ∀ r : ℝ≥0, Measurable fun c : CPath => -canonBM r c := fun r => (measurable_canonBM r).neg
  have hc : 0 < (2 + κ * l) / κ := div_pos (by linarith [half_le hκ hl]) hκ
  exact ((besselProc_measurable (natFilt hm) (natFilt_adapted hm)
    (fun c => (continuous_canonBM c).neg) hc t.toNNReal).mono ((natFilt hm).le _) le_rfl).const_mul _

theorem measurable_WP (hκ : 0 < κ) (hl : lc κ ≤ l) (t : ℝ) : Measurable fun c => WP κ l c t :=
  ((((measurable_UP hκ hl t).add ((measurable_canonBM _).const_mul _)).div_const _).const_mul _).sub
    (measurable_UP hκ hl t)

/-- A retraction of the path space onto good paths. -/
structure LimR (κ l : ℝ) (μ : Measure CPath) (r : CPath → CPath) : Prop where
  bm : IsBrownianReal canonBM μ
  meas : Measurable r
  ae : ∀ᵐ c ∂μ, r c = c
  good : ∀ c, LimP (2 + κ * l) (drive κ canonBM (r c)) (UP κ l (r c)) (WP κ l (r c))

theorem exists_limR (hκ : 0 < κ) (hl : lc κ ≤ l) (hμ : IsBrownianReal canonBM μ) :
    ∃ r, LimR κ l μ r := by
  classical
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_limP hκ hl hμ))
  have hg : ∀ c ∉ N, LimP (2 + κ * l) (drive κ canonBM c) (UP κ l c) (WP κ l c) := fun c hc => by
    by_contra h; exact hc (hN h)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∉ N := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon] at hN0; simp at hN0
  refine ⟨fun c => if c ∈ N then c0 else c, hμ, Measurable.ite hNm measurable_const measurable_id, ?_,
    fun c => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with c hc
    simp [hc]
  · by_cases h : c ∈ N
    · simp only [h, ite_true]; exact hg _ hc0
    · simp only [h, ite_false]; exact hg _ h

/-- Uniform bounds outside a small event. -/
theorem box [IsProbabilityMeasure μ] {Y : ℝ → CPath → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hm : ∀ t ∈ Icc 0 T, Measurable (Y t)) (hc : ∀ c, ContinuousOn (Y · c) (Icc 0 T)) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : ℝ, 0 ≤ S ∧ ∃ E, MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧
      ∀ c ∈ E, ∀ t ∈ Icc 0 T, Y t c ≤ S := by
  let E : ℕ → Set CPath := fun n => {c | ∀ t ∈ Icc (0 : ℝ) T, -(n : ℝ) < -Y t c}
  have hE : ∀ n, MeasurableSet (E n) := fun n =>
    InteractingSLE.OneForce.measurableSet_forall_Icc_lt hT (fun t ht => (hm t ht).neg)
      (fun c => (hc c).neg) _
  have h1 : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 (μ (⋂ n, (E n)ᶜ))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hE n).compl.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    refine fun n k hnk => compl_subset_compl.2 fun c hx t ht => ?_
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have := hx t ht
    linarith
  have h2 : (⋂ n, (E n)ᶜ) = ∅ := by
    rw [← compl_iUnion, compl_empty_iff]
    refine eq_univ_of_forall fun c => mem_iUnion.2 ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hc c)).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, fun t ht => ?_⟩
    have := hC (mem_image_of_mem _ ht)
    linarith
  rw [h2, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨n, n.cast_nonneg, E n, hE n, ENNReal.toReal_le_of_le_ofReal hε.le hn.le,
    fun c hx t ht => by linarith [hx t ht]⟩

/-- The gap escapes to infinity in probability. -/
theorem gap_escape (hκ : 0 < κ) (hl : lc κ ≤ l) (hμ : IsBrownianReal canonBM μ) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T0 : ℝ, 0 < T0 ∧ ∀ T, T0 ≤ T → μ.real {c | UP κ l c T ≤ R} ≤ ε := by
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  set c := (2 + κ * l) / κ with hc
  have hc0 : 0 < c := div_pos (by linarith [half_le hκ hl]) hκ
  have hs := Real.sqrt_pos.2 hκ
  let N : ℝ≥0 → CPath → ℝ := fun t c => -canonBM t c
  have hN : IsPreBrownianReal N μ := hμ.toIsPreBrownianReal.neg
  have hNc : ∀ ω, Continuous (N · ω) := fun c => (continuous_canonBM c).neg
  have hNm : ∀ r, Measurable (N r) := fun r => (measurable_canonBM r).neg
  let F : CPath → ℝ := fun p => besselProc c 0 canonBM 1 p
  have hF : Measurable F := (besselProc_measurable (natFilt measurable_canonBM)
    (natFilt_adapted measurable_canonBM) continuous_canonBM hc0 1).mono ((natFilt _).le _) le_rfl
  have hlaw : ∀ q : ℝ≥0, 0 < q → ∀ r : ℝ, μ {ω | UP κ l ω q ≤ √κ * (√(q : ℝ) * r)} =
      μ {ω | besselProc c 0 N 1 ω ≤ r} := by
    intro q hq r
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hsq := Real.sqrt_pos.2 hq'
    have h1 : {ω | UP κ l ω q ≤ √κ * (√(q : ℝ) * r)} =ᵐ[μ]
        {ω | besselProc c 0 (BesselHit.scaleBM q N) 1 ω ≤ r} := by
      filter_upwards [BesselHit.ae_besselProc_scale hN hNc hNm hc0 hq] with ω hω
      refine propext ?_
      show UP κ l ω q ≤ _ ↔ besselProc c 0 (BesselHit.scaleBM q N) 1 ω ≤ r
      rw [hω 1, mul_one, UP, Real.toNNReal_coe, mul_le_mul_iff_right₀ hs, inv_mul_le_iff₀ hsq]
    rw [measure_congr h1]
    have hA : MeasurableSet {p | F p ≤ r} := measurableSet_le hF measurable_const
    have h2 := map_toCPath_eq (BesselHit.isPreBrownianReal_scaleBM hN hq) hN
      (BesselHit.measurable_scaleBM hNm q) hNm (BesselHit.continuous_scaleBM hNc q) hNc
    have h3 := congrArg (fun ν : Measure CPath => ν {p | F p ≤ r}) h2
    rw [Measure.map_apply (measurable_toCPath (BesselHit.measurable_scaleBM hNm q) _) hA,
      Measure.map_apply (measurable_toCPath hNm _) hA] at h3
    exact h3
  have h0 : Tendsto (fun n : ℕ => μ {ω | besselProc c 0 N 1 ω ≤ 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (μ (⋂ n : ℕ, {ω | besselProc c 0 N 1 ω ≤ 1 / ((n : ℝ) + 1)}))) := by
    have hm1 : Measurable fun ω => besselProc c 0 N 1 ω := (besselProc_measurable (natFilt hNm)
      (natFilt_adapted hNm) hNc hc0 1).mono ((natFilt _).le _) le_rfl
    refine tendsto_measure_iInter_atTop (fun n =>
      (measurableSet_le hm1 measurable_const).nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩
    intro n k hnk ω hω
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    exact le_trans (show besselProc c 0 N 1 ω ≤ _ from hω) h3
  have h00 : μ (⋂ n : ℕ, {ω | besselProc c 0 N 1 ω ≤ 1 / ((n : ℝ) + 1)}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_bessel_pos (c := c) hN hNc hNm
      (by rw [hc, le_div_iff₀ hκ]; linarith [half_le hκ hl])))
    intro ω hω hcon
    have h3 := hcon.2 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h3
    exact absurd (mem_iInter.1 hω n) (not_le.2 hn)
  rw [h00] at h0
  obtain ⟨n, hn⟩ := (h0.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨(|R| * ((n : ℝ) + 1) / √κ) ^ 2 + 1, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hn.le)
  have h4 := hlaw T.toNNReal (Real.toNNReal_pos.2 hT0) (1 / ((n : ℝ) + 1))
  rw [← h4, Real.coe_toNNReal T hT0.le]
  refine measure_mono fun ω hω => le_trans (show UP κ l ω T ≤ R from hω) ((le_abs_self R).trans ?_)
  have h5 : |R| * ((n : ℝ) + 1) / √κ ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ hs] at h5
  rw [mul_one_div, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

end IGBlueprint.Lib.ExtZhan
