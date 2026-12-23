import InteractingSLE.Foundations.SLE.SpaceFilling.Density

/-!
# Beffara's one-point estimate, lower half for the conformal radius

For `0 < κ < 8` and `a ∈ ℍ` the one-point martingale `Υ_t^{κ/8-1} (sin arg f_t(a))^{8/κ-1}` is
stopped when `Υ ≤ η`, when `sin arg ≤ s₀`, or when `Im Z` reaches a small level. While `sin arg ≥ s₀`
and `Υ ≥ η`, the imaginary part stays bounded below and `log Υ` drops linearly
(`InteractingSLE.fwdLogCR_le_of_sin_ge`), so one of the first two happens before a deterministic
time. The martingale is at most `η^{κ/8-1} s₀^{8/κ-1}` in the second case; let `s₀ → 0`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtBeffara

open InteractingSLE QuantumZipper QuantumZipper.RS QuantumZipper.FwdClock

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The profile in terms of `Im Z / |Z|`. -/
theorem opPhiM_eq (κ : ℝ) (x : ℂ × ℝ) :
    opPhiM κ x = Real.exp ((κ / 8 - 1) * x.2) * (x.1.im / ‖x.1‖) ^ (8 / κ - 1) := by
  rw [opPhiM, phiM, Complex.sin_arg]

/-- Stopping at the angle `s₀`: the radius event has probability at least
`M₀ η^{1-κ/8} - s₀^{8/κ-1}`. -/
theorem opPhiM_le_measureReal_add (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    {a : ℂ} (ha : 0 < a.im) {η : ℝ} (hη : 0 < η) (hηa : η < a.im) {s₀ : ℝ} (hs₀0 : 0 < s₀)
    (hs₀a : s₀ < a.im / ‖a‖) :
    opPhiM κ (a, Real.log a.im) ≤ Real.exp ((κ / 8 - 1) * Real.log η) *
      (P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ a ∉ fwdHull (drive κ B ω) t ∧
        fwdLogCR (drive κ B ω) t a ≤ Real.log η} + s₀ ^ (8 / κ - 1)) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hβ : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
  set M₀ := opPhiM κ (a, Real.log a.im) with hM₀
  set Q := Real.exp ((κ / 8 - 1) * Real.log η) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  set D := Real.log a.im - Real.log η with hD
  have hD0 : 0 < D := sub_pos.2 (Real.log_lt_log hη hηa)
  set ymin := a.im * Real.exp (-(D / (2 * s₀ ^ 2))) with hymin
  have hymin0 : 0 < ymin := mul_pos ha (Real.exp_pos _)
  have hymina : ymin < a.im := by
    have h1 : Real.exp (-(D / (2 * s₀ ^ 2))) < 1 :=
      (Real.exp_lt_exp.2 (neg_neg_of_pos (by positivity))).trans_eq Real.exp_zero
    have := mul_lt_mul_of_pos_left h1 ha
    rwa [mul_one] at this
  set δ := ymin / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set T₀ := D * a.im ^ 2 / (4 * s₀ ^ 4) + 1 with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set T : ℝ≥0 := ⟨T₀ + 1, by positivity⟩ with hT
  set U := opProc κ B δ a with hU
  set F := opPhiM κ with hF
  set Cl : Set (ℂ × ℝ) := {x | x.1.im ≤ δ} ∪ ({x | x.2 ≤ Real.log η} ∪
    {x | x.1.im ≤ s₀ * ‖x.1‖}) with hCl
  set K : Set (ℂ × ℝ) := {x | δ ≤ x.1.im} ∩ ({x | Real.log η ≤ x.2} ∩
    {x | s₀ * ‖x.1‖ ≤ x.1.im}) with hK
  have hFd := contDiffOn_opPhiM κ
  have cim : Continuous fun x : ℂ × ℝ => x.1.im := Complex.continuous_im.comp continuous_fst
  have cn : Continuous fun x : ℂ × ℝ => s₀ * ‖x.1‖ := continuous_const.mul continuous_fst.norm
  have hClc : IsClosed Cl := (isClosed_le cim continuous_const).union
    ((isClosed_le continuous_snd continuous_const).union (isClosed_le cim cn))
  have hKc : IsClosed K := (isClosed_le continuous_const cim).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le cn cim))
  have hKO : K ⊆ {x : ℂ × ℝ | 0 < x.1.im} := fun x hx => hδ0.trans_le hx.1
  have hU0 : ∀ ω, U 0 ω = (a, Real.log a.im) := fun ω => by
    rw [hU, opProc_integralEq hBc hδ0 κ a ω 0]
    simp [hB0 ω]
  have hK_of : ∀ x, x ∉ Cl → x ∈ K := fun x hx => by
    simp only [hCl, mem_union, mem_ofPred_eq, not_or, not_le] at hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have han : 0 < ‖a‖ := ha.trans_le (Complex.im_le_norm a)
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Cl) → U t ω ∈ K := by
    intro ω t _ h
    refine FrozenMart.mem_of_forall_lt_of_isClosed (continuous_opProc hBc hδ0 κ a ω) hKc ?_
      fun s hs => hK_of _ (h s hs)
    rw [show opProc κ B δ a 0 ω = (a, Real.log a.im) from hU0 ω]
    exact ⟨show δ ≤ a.im by linarith, Real.log_le_log hη hηa.le,
      ((lt_div_iff₀ han).1 hs₀a).le⟩
  have hsin : ∀ x : ℂ × ℝ, 0 < x.1.im → 0 ≤ x.1.im / ‖x.1‖ ∧ x.1.im / ‖x.1‖ ≤ 1 := fun x hx =>
    ⟨div_nonneg hx.le (norm_nonneg _),
      (div_le_one (hx.trans_le (Complex.im_le_norm _))).2 (Complex.im_le_norm _)⟩
  have hexp : ∀ x ∈ K, Real.exp ((κ / 8 - 1) * x.2) ≤ Q := fun x hx => by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hx.2.1 (by linarith))
  have hFle : ∀ x ∈ K, F x ≤ Q := fun x hx => by
    have h := hsin x (hKO hx)
    rw [hF, opPhiM_eq]
    calc _ ≤ Q * 1 := mul_le_mul (hexp x hx) (Real.rpow_le_one h.1 h.2 hβ.le)
          (Real.rpow_nonneg h.1 _) hQ0.le
      _ = Q := mul_one _
  have hFM : ∀ x ∈ K, |F x| ≤ Q := fun x hx => by
    rw [abs_of_nonneg (opPhiM_nonneg κ (hKO hx))]
    exact hFle x hx
  have hM := FrozenMart.martingale_localDynkin_stopped hB hBc (NonSwallow.bmFilt hBm)
    (NonSwallow.bmFilt_adapted hBm) (NonSwallow.bmFilt_le_past hBm) (lipschitzWith_opDrift hδ0)
    (norm_opDrift_le hδ0) (opProc_integralEq hBc hδ0 κ a) FrozenMart.isOpen_fzO hClc hKc hKO
    hFd (fun x hx _ => dynkinGen_opDrift_phiM hκ hδ0 hx.1) T hUK hFM
  set σ : Ω → ℝ≥0 := hittingBtwn U Cl 0 T with hσ
  have hσT : ∀ ω, σ ω ≤ T := fun ω => hittingBtwn_le ω
  have hmin : ∀ ω, min T (σ ω) = σ ω := fun ω => min_eq_right (hσT ω)
  have hMT := hM.integrable T
  simp only [hmin] at hMT
  have hsi := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ T from zero_le) MeasurableSet.univ
  simp only [Measure.restrict_univ, hmin, min_eq_left (zero_le : (0 : ℝ≥0) ≤ _)] at hsi
  have h0int : ∫ ω, opPhiM κ (opProc κ B δ a 0 ω) ∂P = M₀ := by
    simp_rw [show ∀ ω, opProc κ B δ a 0 ω = (a, Real.log a.im) from hU0]
    rw [integral_const]
    simp [hM₀, hF]
  rw [h0int] at hsi
  have hKσ : ∀ ω, U (σ ω) ω ∈ K := fun ω =>
    hUK ω (σ ω) (hσT ω) fun s hs => notMem_of_lt_hittingBtwn hs zero_le
  set E := {ω | ∃ t : ℝ, 0 ≤ t ∧ a ∉ fwdHull (drive κ B ω) t ∧
    fwdLogCR (drive κ B ω) t a ≤ Real.log η} with hE
  -- off `E` the angle is small at the stopping time
  have hoff : ∀ ω, ω ∉ E → (U (σ ω) ω).1.im ≤ s₀ * ‖(U (σ ω) ω).1‖ := by
    intro ω hω
    by_contra hlt
    push Not at hlt
    simp only [hE, mem_ofPred_eq, not_exists, not_and, not_le] at hω
    set W := drive κ B ω with hWdef
    have hW : Continuous W := drive_continuous (hBc ω)
    have hK_le : ∀ s : ℝ≥0, s ≤ σ ω → U s ω ∈ K := fun s hs =>
      hUK ω s (hs.trans (hσT ω)) fun r hr => notMem_of_lt_hittingBtwn (hr.trans_le hs) zero_le
    have him : ∀ r ∈ Icc (0 : ℝ) (σ ω), δ ≤ (tamedZ W δ a r).im := fun r hr => by
      have h := (hK_le r.toNNReal (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2)).1
      simpa [hU, opProc, Real.coe_toNNReal _ hr.1] using h
    have hsol := isForwardSol_tamedZ hW hδ0 (σ ω).coe_nonneg him
    have hfeq : ∀ r ∈ Icc (0 : ℝ) (σ ω), fwdMap W r a = tamedZ W δ a r := fun r hr =>
      fwdMap_eq hW ha hsol hr
    have hLeq : ∀ r ∈ Icc (0 : ℝ) (σ ω), fwdLogCR W r a = tamedLogCR W δ a r := fun r hr =>
      ((opState_eq_tamed hW hδ0 ha hr.1 fun q hq => by
        rw [hfeq q ⟨hq.1, hq.2.trans hr.2⟩]; exact him q ⟨hq.1, hq.2.trans hr.2⟩).2).symm
    have hL : ∀ r : ℝ, 0 ≤ r → r ≤ σ ω → Real.log η < fwdLogCR W r a := fun r hr0 hrσ => by
      refine hω r hr0 fun hmem => ?_
      have hal : a ∉ fwdHull W (σ ω) := by
        have him2 := him (σ ω) ⟨(σ ω).coe_nonneg, le_rfl⟩
        rw [NonSwallow.mem_fwdHull_iff_tamed hW (σ ω).coe_nonneg]
        rintro ⟨-, hall⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
        obtain ⟨q, hqa, hqb, hq2⟩ := hall k
        have hq : (q : ℝ) ∈ Icc (0 : ℝ) (σ ω) := ⟨hqa, hqb⟩
        have hck : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have e : tamedZ W (1 / ((k : ℝ) + 1)) a q = fwdMap W q a :=
          tamedZ_eq_fwdMap hW hck (σ ω).coe_nonneg ha ⟨_, hsol⟩ (fun s hs => by
            rw [hfeq s hs]; linarith [him s hs]) q hq
        rw [e, hfeq q hq] at hq2
        linarith [him q hq]
      exact hal ((fwdHull_mono (W := W)).1 hrσ hmem)
    have hsin' : ∀ r : ℝ, 0 ≤ r → r ≤ σ ω → s₀ ≤ (fwdMap W r a).im / ‖fwdMap W r a‖ := by
      intro r hr0 hrσ
      have hKr := (hK_le r.toNNReal (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hrσ)).2.2
      have hKr' : s₀ * ‖fwdMap W r a‖ ≤ (fwdMap W r a).im := by
        rw [hfeq r ⟨hr0, hrσ⟩]
        simpa [hU, opProc, Real.coe_toNNReal _ hr0] using hKr
      have hpos : 0 < (fwdMap W r a).im := by
        rw [hfeq r ⟨hr0, hrσ⟩]; exact hδ0.trans_le (him r ⟨hr0, hrσ⟩)
      rwa [le_div_iff₀ (hpos.trans_le (Complex.im_le_norm _))]
    have hdet : ∀ r : ℝ, 0 ≤ r → r ≤ σ ω →
        fwdLogCR W r a ≤ Real.log a.im - 4 * s₀ ^ 2 * fwdClock W r a ∧
          s₀ ^ 2 / a.im ^ 2 * r ≤ fwdClock W r a := fun r hr0 hrσ =>
      ⟨fwdLogCR_le_of_sin_ge hW ha hr0 hs₀0.le (isForwardSol_restrict hsol hr0 hrσ)
          fun q hq => hsin' q hq.1 (hq.2.trans hrσ),
        fwdClock_ge_of_sin_ge hW ha hr0 hs₀0 (isForwardSol_restrict hsol hr0 hrσ)
          fun q hq => hsin' q hq.1 (hq.2.trans hrσ)⟩
    have himr : ymin ≤ (fwdMap W (σ ω) a).im := by
      have hr0 := (σ ω).coe_nonneg
      rw [im_fwdMap_eq_clock hW ha ⟨_, hsol⟩ ⟨hr0, le_rfl⟩]
      have h1 := (hdet _ hr0 le_rfl).1
      have h2 := hL _ hr0 le_rfl
      have hS' : 2 * fwdClock W (σ ω) a ≤ D / (2 * s₀ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hymin]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ha.le
    rcases (hσT ω).lt_or_eq with hlt' | heq
    · have hex : ∃ j ∈ Icc 0 T, U j ω ∈ Cl := by
        by_contra hex
        have h := hlt'
        rw [hσ, hittingBtwn_def] at h
        simp only [hex, ↓reduceIte, lt_self_iff_false] at h
      have hmemCl := hittingBtwn_mem_of_isClosed' hClc (continuous_opProc hBc hδ0 κ a ω) hex
      have hr0 := (σ ω).coe_nonneg
      rcases hmemCl with h | h | h
      · have h' : (fwdMap W (σ ω) a).im ≤ δ := by
          rw [hfeq _ ⟨hr0, le_rfl⟩]; exact h
        linarith
      · have h' : fwdLogCR W (σ ω) a ≤ Real.log η := by
          rw [hLeq _ ⟨hr0, le_rfl⟩]; exact h
        exact absurd h' (not_le.2 (hL _ hr0 le_rfl))
      · exact absurd h (not_le.2 hlt)
    · have hrσ : T₀ ≤ σ ω := by
        rw [heq]
        show T₀ ≤ T₀ + 1
        linarith
      have h1 := hdet T₀ hT₀0.le hrσ
      have h2 := hL T₀ hT₀0.le hrσ
      have hkey : D < 4 * s₀ ^ 2 * (s₀ ^ 2 / a.im ^ 2 * T₀) := by
        have e : 4 * s₀ ^ 2 * (s₀ ^ 2 / a.im ^ 2 * T₀) =
            D + 4 * s₀ ^ 4 / a.im ^ 2 := by
          rw [hT₀]
          field_simp
        rw [e]
        have : 0 < 4 * s₀ ^ 4 / a.im ^ 2 := by positivity
        linarith
      have h3 : 4 * s₀ ^ 2 * (s₀ ^ 2 / a.im ^ 2 * T₀) ≤ 4 * s₀ ^ 2 * fwdClock W T₀ a :=
        mul_le_mul_of_nonneg_left h1.2 (by positivity)
      linarith [h1.1]
  -- integrate
  set E' := toMeasurable P E with hE'
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hpt : ∀ ω, F (U (σ ω) ω) ≤ E'.indicator (fun _ => Q) ω + Q * s₀ ^ (8 / κ - 1) := by
    intro ω
    have hs := Real.rpow_nonneg hs₀0.le (8 / κ - 1)
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem (subset_toMeasurable P E hω)]
      have := hFle _ (hKσ ω)
      nlinarith
    · have h1 := hoff ω hω
      have hpos := hKO (hKσ ω)
      have h2 : (U (σ ω) ω).1.im / ‖(U (σ ω) ω).1‖ ≤ s₀ :=
        (div_le_iff₀ (lt_of_lt_of_le hpos (Complex.im_le_norm _))).2 h1
      have h3 : F (U (σ ω) ω) ≤ Q * s₀ ^ (8 / κ - 1) := by
        rw [hF, opPhiM_eq]
        exact mul_le_mul (hexp _ (hKσ ω)) (Real.rpow_le_rpow (hsin _ hpos).1 h2 hβ.le)
          (Real.rpow_nonneg (hsin _ hpos).1 _) hQ0.le
      have h4 : 0 ≤ E'.indicator (fun _ => Q) ω := indicator_nonneg (fun _ _ => hQ0.le) _
      linarith
  have hInd : Integrable (E'.indicator fun _ => Q) P := (integrable_const Q).indicator hE'm
  calc M₀ = ∫ ω, F (U (σ ω) ω) ∂P := hsi
    _ ≤ ∫ ω, (E'.indicator (fun _ => Q) ω + Q * s₀ ^ (8 / κ - 1)) ∂P :=
        integral_mono hMT (hInd.add (integrable_const _)) hpt
    _ = Q * (P.real E + s₀ ^ (8 / κ - 1)) := by
        rw [integral_add hInd (integrable_const _), integral_indicator_const _ hE'm,
          integral_const, probReal_univ, one_smul, smul_eq_mul]
        have : P.real E' = P.real E := by rw [measureReal_def, measureReal_def, measure_toMeasurable]
        rw [this]; ring

/-- **Lower bound for the conformal radius**: `P(∃ t, a ∉ K_t, Υ_t ≤ η) ≥ (η/Im a)^{1-κ/8}
(Im a/|a|)^{8/κ-1}` for `0 < κ < 8` and `0 < η < Im a`. -/
theorem prob_logCR_le_ge (hB : IsBrownianReal B P) {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    {a : ℂ} (ha : 0 < a.im) {η : ℝ} (hη : 0 < η) (hηa : η < a.im) :
    ENNReal.ofReal ((η / a.im) ^ (1 - κ / 8) * (a.im / ‖a‖) ^ (8 / κ - 1)) ≤
      P {ω | ∃ t : ℝ, 0 ≤ t ∧ a ∉ fwdHull (drive κ B ω) t ∧
        fwdLogCR (drive κ B ω) t a ≤ Real.log η} := by
  obtain ⟨G, hGm, hGc, hG0, hGbr, hGeq⟩ := exists_good_version0 hB
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hβ : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
  set p := P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ a ∉ fwdHull (drive κ G ω) t ∧
    fwdLogCR (drive κ G ω) t a ≤ Real.log η} with hp
  have hset : P {ω | ∃ t : ℝ, 0 ≤ t ∧ a ∉ fwdHull (drive κ B ω) t ∧
      fwdLogCR (drive κ B ω) t a ≤ Real.log η} = ENNReal.ofReal p := by
    rw [hp, ofReal_measureReal]
    refine measure_congr (hGeq.mono fun ω h => ?_)
    have hdr : drive κ G ω = drive κ B ω := funext fun s => by simp [drive, h]
    show (∃ t : ℝ, _) = (∃ t : ℝ, _)
    rw [hdr]
  rw [hset]
  refine ENNReal.ofReal_le_ofReal ?_
  have han : 0 < ‖a‖ := ha.trans_le (Complex.im_le_norm a)
  set Q := Real.exp ((κ / 8 - 1) * Real.log η) with hQ
  have hlim : Tendsto (fun s : ℝ => Q * (p + s ^ (8 / κ - 1))) (𝓝[>] 0) (𝓝 (Q * (p + 0))) := by
    refine (tendsto_const_nhds.add ?_).const_mul Q
    have h := (Real.continuousAt_rpow_const (0 : ℝ) (8 / κ - 1) (Or.inr hβ.le)).tendsto
    rw [Real.zero_rpow hβ.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle : opPhiM κ (a, Real.log a.im) ≤ Q * (p + 0) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha han)] with s hs
    exact opPhiM_le_measureReal_add hGbr.toIsPreBrownianReal hGm hGc hG0 hκ hκ8 ha hη hηa hs.1 hs.2
  rw [add_zero, opPhiM_eq] at hle
  have e1 : Real.exp ((κ / 8 - 1) * Real.log a.im) = (a.im ^ (1 - κ / 8))⁻¹ := by
    rw [← Real.rpow_neg ha.le, Real.rpow_def_of_pos ha]; congr 1; ring
  have e2 : Q = (η ^ (1 - κ / 8))⁻¹ := by
    rw [hQ, ← Real.rpow_neg hη.le, Real.rpow_def_of_pos hη]; congr 1; ring
  have h1 : 0 < η ^ (1 - κ / 8) := Real.rpow_pos_of_pos hη _
  have hle' := mul_le_mul_of_nonneg_left hle h1.le
  dsimp only at hle'
  rw [e1, e2, mul_inv_cancel_left₀ h1.ne'] at hle'
  refine le_of_eq_of_le ?_ hle'
  rw [Real.div_rpow hη.le ha.le]; ring

end IGBlueprint.Lib.ExtBeffara
