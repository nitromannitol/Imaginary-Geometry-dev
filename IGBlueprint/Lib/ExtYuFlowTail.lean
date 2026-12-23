import IGBlueprint.Lib.ExtYuFlowDet
import IGBlueprint.Lib.ExtZhanSuper
import IGBlueprint.Lib.ExtZhanShift

/-! # The image of `0⁺` under the plain flow: `∫ Z ^ (-(2 + s))` is finite at infinity -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM toCPath measurable_toCPath measurable_canonBM continuous_canonBM
  map_toCPath_eq)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan

variable {κ s q : ℝ}

/-- The generator on a power of one coordinate. -/
theorem gen_pow {y : Unit → ℝ} (hy : ∀ i, 0 < y i) :
    gen κ (fun y : Unit → ℝ => y () ^ (-s)) y =
      -(s * (2 - κ * (1 + s) / 2) * y () ^ (-(2 + s))) := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hd : ∀ (r : ℝ) (z : Unit → ℝ), 0 < z () →
      HasFDerivAt (fun y : Unit → ℝ => y () ^ r) ((r * z () ^ (r - 1)) • p) z := fun r z hz => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ r) (r * z () ^ (r - 1)) (z ()) :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    exact h1.comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℝ) () z)
  have h0 := hy ()
  have ho : ∀ᶠ z in 𝓝 y, 0 < z () := (continuous_apply ()).continuousAt.eventually (lt_mem_nhds h0)
  have h2 : HasFDerivAt (fderiv ℝ fun y : Unit → ℝ => y () ^ (-s))
      (((-s) • ((-s - 1) * y () ^ (-s - 1 - 1)) • p).smulRight p) y := by
    have h3 : HasFDerivAt (fun z : Unit → ℝ => (-s * z () ^ (-s - 1)) • p)
        (((-s) • ((-s - 1) * y () ^ (-s - 1 - 1)) • p).smulRight p) y :=
      ((hd (-s - 1) y h0).const_mul (-s)).smul_const p
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [ho] with z hz using (hd (-s) z hz).fderiv
  rw [gen, h2.fderiv, (hd (-s) y h0).fderiv]
  have e1 : y () ^ (-s - 1) = y () ^ (-(2 + s)) * y () := by
    rw [show -s - 1 = -(2 + s) + 1 by ring, Real.rpow_add h0, Real.rpow_one]
  have e2 : -s - 1 - 1 = -(2 + s) := by ring
  rw [e2, e1]
  have := h0.ne'
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, p, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  field_simp
  ring

/-- **Almost surely `∫₀^∞ X ^ (-(2 + s))` is finite.** -/
theorem frame_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hs : 0 < s) (hs1 : κ * (1 + s) < 4)
    (hq : 0 < q) :
    ∀ᵐ ω ∂P, ∃ M, ∀ t, 0 ≤ t → ∫ r in (0 : ℝ)..t, X (drive κ B ω) q r ^ (-(2 + s)) ≤ M := by
  have hP := fr.bm.isProbabilityMeasure'
  set c := s * (2 - κ * (1 + s) / 2) with hc
  have hc0 : 0 < c := mul_pos hs (by linarith)
  let x : Unit → ℝ := fun _ => q
  have hx : ∀ i, 0 < x i := fun _ => hq
  have hpow : ∀ (r : ℝ) (n : ℕ), ContDiffOn ℝ n (fun y : Unit → ℝ => y () ^ r) {y | ∀ i, 0 < y i} :=
    fun r n y hy => ((contDiff_apply ℝ ℝ ()).contDiffAt.rpow_const_of_ne (hy ()).ne').contDiffWithinAt
  have hsub : Ord x ⊆ {y | ∀ i, 0 < y i} := fun y hy => hy.1
  have hGc : ContinuousOn (fun y : Unit → ℝ => c * y () ^ (-(2 + s))) {y | ∀ i, 0 < y i} :=
    continuousOn_const.mul (hpow _ 0).continuousOn
  have hI : ∀ ω (n : ℝ), 0 ≤ n → (∫ r in (0 : ℝ)..n, disc (drive κ B ω) x (fun _ => 0)
      (fun y => c * y () ^ (-(2 + s))) r) = c * ∫ r in (0 : ℝ)..n, X (drive κ B ω) q r ^ (-(2 + s)) :=
    fun ω n _ => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp [disc, acc, Xv, x]
  have hint : ∀ ω (a b : ℝ), 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun r => X (drive κ B ω) q r ^ (-(2 + s))) volume a b := fun ω a b ha hb =>
    intervalIntegrable_of_Ici (((fr.alive ω).contOn hq).rpow_const fun r hr =>
      Or.inl ((fr.alive ω).X_pos hq hr).ne') ha hb
  have hmon : ∀ ω (a b : ℝ), 0 ≤ a → a ≤ b → (∫ r in (0 : ℝ)..a, X (drive κ B ω) q r ^ (-(2 + s))) ≤
      ∫ r in (0 : ℝ)..b, X (drive κ B ω) q r ^ (-(2 + s)) := fun ω a b ha hab => by
    refine intervalIntegral.integral_mono_interval le_rfl ha hab ?_ (hint ω 0 b le_rfl (ha.trans hab))
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
      Real.rpow_nonneg ((fr.alive ω).X_pos hq hr.1.le).le _)
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (c * ∫ r in (0 : ℝ)..n, X (drive κ B ω) q r ^ (-(2 + s)))
  have hgm : ∀ n, Measurable (g n) := fun n => by
    have h1 := (fr.measurable_acc hx hGc n).mono (𝓕.le n) le_rfl
    have e : g n = fun ω => ENNReal.ofReal (acc (drive κ B ω) x (fun y => c * y () ^ (-(2 + s))) (n : ℝ≥0)) := by
      funext ω
      simp only [g, acc, Xv, x, intervalIntegral.integral_const_mul, NNReal.coe_natCast]
    rw [e]; exact h1.ennreal_ofReal
  have hb : ∀ n, ∫⁻ ω, g n ω ∂P ≤ ENNReal.ofReal (q ^ (-s)) := fun n => by
    have h := fr.super hκ hx (F := fun y => y () ^ (-s)) (R := fun _ => 0)
      (G := fun y => c * y () ^ (-(2 + s))) ((hpow (-s) 3).mono hsub) continuousOn_const
      (fun y hy => Real.rpow_nonneg (hy.1 ()).le _) (hGc.mono hsub)
      (fun y hy => mul_nonneg hc0.le (Real.rpow_nonneg (hy.1 ()).le _))
      (fun y hy => by rw [gen_pow hy.1, zero_mul, sub_zero])
      (T := n) (τ := fun _ => n) (isStoppingTime_const 𝓕 (n : ℝ≥0)) fun _ => le_rfl
    refine le_trans (le_trans (le_of_eq ?_) le_add_self) h
    refine lintegral_congr fun ω => ?_
    simp only [g]
    rw [hI ω _ (NNReal.coe_nonneg _), NNReal.coe_natCast]
  have hfin : ∀ᵐ ω ∂P, (⨆ n, g n ω) < ⊤ := by
    refine ae_lt_top (Measurable.iSup hgm) (ne_of_lt ?_)
    rw [lintegral_iSup hgm fun n k hnk ω => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hmon ω _ _ n.cast_nonneg (by exact_mod_cast hnk)) hc0.le)]
    exact (iSup_le hb).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hfin] with ω hω
  refine ⟨(⨆ n, g n ω).toReal / c, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [le_div_iff₀ hc0, mul_comm]
  exact (mul_le_mul_of_nonneg_left (hmon ω t n ht hn) hc0.le).trans
    ((ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (le_iSup (fun n => g n ω) n))

variable {μ : Measure CPath}

/-- The same for almost every path of the canonical space, all rational starting points at once. -/
theorem canon_tail (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) (hs : 0 < s)
    (hs1 : κ * (1 + s) < 4) : ∀ᵐ c ∂μ, Alive (drive κ canonBM c) ∧ ∀ q : ℚ, 0 < (q : ℝ) →
      ∃ M, ∀ t, 0 ≤ t → ∫ r in (0 : ℝ)..t, X (drive κ canonBM c) q r ^ (-(2 + s)) ≤ M := by
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨G, hGm, hG0, hG, 𝓕, tf⟩ := exists_goodset hκ hκ4 hμ
  have h1 : ∀ᵐ (ω : G) ∂(μ.comap (Subtype.val : G → CPath)), ∀ q : ℚ, 0 < (q : ℝ) →
      ∃ M, ∀ t, 0 ≤ t → ∫ r in (0 : ℝ)..t, X (drive κ canonBM (ω : CPath)) q r ^ (-(2 + s)) ≤ M := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [frame_tail tf.toFrame hκ hs hs1 hq] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hq
  have he := MeasurableEmbedding.subtype_coe hGm
  have h2 := (he.ae_map_iff (p := fun c : CPath => ∀ q : ℚ, 0 < (q : ℝ) →
      ∃ M, ∀ t, 0 ≤ t → ∫ r in (0 : ℝ)..t, X (drive κ canonBM c) q r ^ (-(2 + s)) ≤ M)).2 h1
  have hG1 : ∀ᵐ c ∂μ, c ∈ G := by rw [ae_iff]; exact hG0
  rw [he.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hG1] at h2
  filter_upwards [h2, hG1] with c hc hcG using ⟨(hG c hcG).1, hc⟩

/-- Restarting the driving path. -/
theorem ae_shift (hμ : IsBrownianReal canonBM μ) (t₀ : ℝ≥0) {p : CPath → Prop} (h : ∀ᵐ c ∂μ, p c) :
    ∀ᵐ c ∂μ, ∃ c', p c' ∧ ∀ t, canonBM t c' = canonBM (t₀ + t) c - canonBM t₀ c := by
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hc : ∀ c : CPath, Continuous fun t => canonBM (t₀ + t) c - canonBM t₀ c := fun c =>
    ((continuous_canonBM c).comp (continuous_const.add continuous_id)).sub continuous_const
  have hm : ∀ t, Measurable fun c : CPath => canonBM (t₀ + t) c - canonBM t₀ c := fun t =>
    (measurable_canonBM _).sub (measurable_canonBM _)
  have e := map_toCPath_eq (hμ.toIsPreBrownianReal.shift t₀) hμ.toIsPreBrownianReal hm
    measurable_canonBM hc continuous_canonBM
  have e2 : (toCPath canonBM continuous_canonBM) = (id : CPath → CPath) := rfl
  rw [e2, Measure.map_id] at e
  have h1 := ae_of_ae_map (measurable_toCPath hm hc).aemeasurable (p := p) (by rw [e]; exact h)
  filter_upwards [h1] with c hc' using ⟨_, hc', fun t => rfl⟩

theorem alive_tk {W : ℝ → ℝ} (h : Alive W) (hq : 0 < q) : Tk W q fun t => X W q (max t 0) := by
  have hc : Continuous fun t => X W q (max t 0) :=
    (h.contOn hq).comp_continuous (continuous_id.max continuous_const) fun t => mem_Ici.2 (le_max_right _ _)
  have hp : ∀ t, 0 < X W q (max t 0) := fun t => h.X_pos hq (le_max_right _ _)
  refine ⟨hc, by simp [h.X_zero hq], fun t _ => hp t, fun t _ =>
    (continuous_const.div hc fun t => (hp t).ne').intervalIntegrable _ _, fun t ht => ?_⟩
  rw [max_eq_left ht, h.X_eq hq ht, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht] at hr
  simp only [max_eq_left hr.1]; ring

/-- **The image of `0⁺`: `∫ Z ^ (-(2 + s))` over `[t₀, ∞)` is finite.** -/
theorem zero_tail (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) (hs : 0 < s)
    (hs1 : κ * (1 + s) < 4) {t₀ : ℝ} (ht₀ : 0 < t₀) : ∀ᵐ c ∂μ, ∀ Z, Tk (drive κ canonBM c) 0 Z →
      ∃ M, ∀ t, t₀ ≤ t → ∫ r in t₀..t, Z r ^ (-(2 + s)) ≤ M := by
  filter_upwards [ae_shift hμ t₀.toNNReal (canon_tail hκ hκ4 hμ hs hs1)] with c ⟨c', ⟨hal, hc'⟩, hcc⟩ Z hZ
  obtain ⟨q, hq0, hqZ⟩ := exists_rat_btwn (hZ.pos t₀ ht₀)
  obtain ⟨M, hM⟩ := hc' q hq0
  have hdr : ∀ r, 0 ≤ r → drive κ canonBM c' r = drive κ canonBM c (t₀ + r) - drive κ canonBM c t₀ :=
    fun r hr => by
      simp only [drive, hcc, Real.toNNReal_add ht₀.le hr]; ring
  have hc : Continuous fun r => Z (t₀ + r) := hZ.cont.comp (continuous_const.add continuous_id)
  have hp : ∀ r, 0 ≤ r → 0 < Z (t₀ + r) := fun r hr => hZ.pos _ (by linarith)
  have hi : ∀ r, 0 ≤ r → IntervalIntegrable (fun s => 1 / Z (t₀ + s)) volume 0 r := fun r hr => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr]
    exact continuousOn_const.div hc.continuousOn fun s hs => (hp s hs.1).ne'
  have hsh : Tk (drive κ canonBM c') (Z t₀) fun r => Z (t₀ + r) := by
    refine ⟨hc, by simp, fun r hr => hp r hr.le, hi, fun r hr => ?_⟩
    have h1 := hZ.eq (t₀ + r) (by linarith)
    have h2 := hZ.eq t₀ ht₀.le
    have h4 : (∫ s in (0 : ℝ)..r, 1 / Z (t₀ + s)) = ∫ s in t₀..(t₀ + r), 1 / Z s := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := r) (fun s => 1 / Z s) t₀
      simpa using this
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hZ.int t₀ ht₀.le)
      ((hZ.int t₀ ht₀.le).symm.trans (hZ.int (t₀ + r) (by linarith)))
    rw [hdr r hr, h4]; linarith
  refine ⟨M, fun t ht => le_trans ?_ (hM (t - t₀) (by linarith))⟩
  have e : (∫ r in t₀..t, Z r ^ (-(2 + s))) = ∫ r in (0 : ℝ)..(t - t₀), Z (t₀ + r) ^ (-(2 + s)) := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := t - t₀) (fun r => Z r ^ (-(2 + s))) t₀
    simpa using this.symm
  rw [e]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun r hr => ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact hc.continuousOn.rpow_const fun r hr => Or.inl (hp r hr.1).ne'
  · exact intervalIntegrable_of_Ici ((hal.contOn hq0).rpow_const fun r hr =>
      Or.inl (hal.X_pos hq0 hr).ne') le_rfl (by linarith)
  · have h1 := mono (pushed_self _) hqZ.le (alive_tk hal hq0) hsh hr.1
    simp only [max_eq_left hr.1] at h1
    exact Real.rpow_le_rpow_of_nonpos (hal.X_pos hq0 hr.1) h1 (by linarith)

end IGBlueprint.Lib.ExtYuFlow
