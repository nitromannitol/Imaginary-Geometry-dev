/-
Facts on the forward Loewner flow of one point, for a driving function with force points and the
drift of a singularity, used by the one point estimate of the area rate.
-/
import IGBlueprint.Lib.PrintedR4ADrift
import QuantumZipper.Proofs.Thm11.AddendumMartPath
import QuantumZipper.Proofs.RS.HullBasics

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open QuantumZipper QuantumZipper.RS

/-- The flow up to time `t` only sees the driving function up to time `t`. -/
theorem flow_congr {V V' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc (0 : ℝ) t, V s = V' s)
    (z : ℂ) : (∀ s ∈ Icc (0 : ℝ) t, fwdMap V s z = fwdMap V' s z) ∧
      logDerivFwd V t z = logDerivFwd V' t z := by
  have key : ∀ s ∈ Icc (0 : ℝ) t, fwdMap V s z = fwdMap V' s z := by
    intro s hs
    have e : (fun u => IsForwardSol V z s u) = fun u => IsForwardSol V' z s u := by
      funext u
      refine propext (and_congr_right fun _ => forall₂_congr fun r hr => ?_)
      rw [h r ⟨hr.1, hr.2.trans hs.2⟩]
    have g : ∀ p q : (ℝ → ℂ) → Prop, p = q →
        (if h : ∃ u, p u then h.choose s else 0) = (if h : ∃ u, q u then h.choose s else 0) := by
      intro p q hpq
      subst hpq
      rfl
    exact g _ _ e
  refine ⟨key, ?_⟩
  unfold logDerivFwd
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  show 2 / fwdMap V s z ^ 2 = 2 / fwdMap V' s z ^ 2
  rw [key s hs]

/-- A point with positive height in the forward map has not been swallowed. -/
theorem mem_of_im_pos {V : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 < w.im)
    (hV : Continuous V) (h : 0 < (fwdMap V t w).im) : w ∈ H \ fwdHull V t := by
  have hex : ∃ u, IsForwardSol V w t u := by
    by_contra hc
    rw [fwdMap, dif_neg hc] at h
    simp at h
  exact ⟨hw, fun hK => absurd hK.2 (not_le.2 (Thm11Asm.ofReal_lt_swallowTime_of_sol hV hw ht hex))⟩

/-- A point which is not swallowed at time `t` is not swallowed a bit later. -/
theorem exists_later {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (h : w ∈ H \ fwdHull V t) : ∃ t', t < t' ∧ w ∈ H \ fwdHull V t' := by
  obtain ⟨hw, T, hT, u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).mp h
  have hT0 : 0 ≤ T := ht.trans hT.le
  exact ⟨T, hT, hw, fun hK =>
    absurd hK.2 (not_le.2 (Thm11Asm.ofReal_lt_swallowTime_of_sol hV hw hT0 ⟨u, hu⟩))⟩

/-- The flow of a point which is not swallowed: its integral equations. -/
theorem flow_data {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (h : w ∈ H \ fwdHull V t) :
    ContinuousOn (fun s => fwdMap V s w) (Icc 0 t) ∧
      (∀ s ∈ Icc (0 : ℝ) t, 0 < (fwdMap V s w).im) ∧
      ∀ s ∈ Icc (0 : ℝ) t,
        fwdMap V s w + (V s : ℂ) = w + ∫ r in (0 : ℝ)..s, 2 / fwdMap V r w := by
  obtain ⟨hw, T, hT, u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).mp h
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right hT.le
  have he : ∀ s ∈ Icc (0 : ℝ) t, fwdMap V s w = u s := fun s hs => fwdMap_eq hV hw hu (hsub hs)
  refine ⟨(hu.1.mono hsub).congr he, fun s hs => ?_, fun s hs => ?_⟩
  · exact (im_fwdMap_le_of_le hV hs.1 hs.2 h).2.trans_le (im_fwdMap_le_of_le hV hs.1 hs.2 h).1
  · have h1 := (hu.2 s (hsub hs)).2
    rw [he s hs, h1]
    have : ∫ r in (0 : ℝ)..s, 2 / fwdMap V r w = ∫ r in (0 : ℝ)..s, 2 / u r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      show 2 / fwdMap V r w = 2 / u r
      rw [he r ⟨hr.1, hr.2.trans hs.2⟩]
    rw [this]
    ring

/-- The height of the forward map is continuous in time, through the swallowing time. -/
theorem continuousOn_height {V : ℝ → ℝ} (hV : Continuous V) {w : ℂ} (hw : 0 < w.im) :
    ContinuousOn (fun t => (fwdMap V t w).im) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (fwdMap V s w).im := by
    intro s hs
    by_cases h : ∃ u, IsForwardSol V w s u
    · obtain ⟨u, hu⟩ := h
      rw [fwdMap_eq hV hw hu ⟨hs, le_rfl⟩]
      exact ((im_isForwardSol_le hV hw hu).2 s ⟨hs, le_rfl⟩).le
    · rw [fwdMap, dif_neg h]
      simp
  by_cases halive : w ∈ H \ fwdHull V t
  · obtain ⟨t', htt', h'⟩ := exists_later hV ht halive
    have hc := (flow_data hV (ht.trans htt'.le) h').1
    have h1 : ContinuousWithinAt (fun s => fwdMap V s w) (Ici 0) t :=
      (hc t ⟨ht, htt'.le⟩).mono_of_mem_nhdsWithin
        (by
          rw [← Ici_inter_Iic]
          exact inter_mem_nhdsWithin _ (Iic_mem_nhds htt'))
    exact Complex.continuous_im.continuousAt.comp_continuousWithinAt h1
  · have hK : w ∈ fwdHull V t := by
      by_contra h
      exact halive ⟨hw, h⟩
    have hsw := FwdClock.swallowTime_eq_of_mem_fwdHull hV hK
    set σ := (swallowTime V w).toReal with hσ
    have hfin : swallowTime V w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK.2
    have hσe : swallowTime V w = ENNReal.ofReal σ := (ENNReal.ofReal_toReal hfin).symm
    have hσt : σ ≤ t := ENNReal.toReal_le_of_le_ofReal ht hK.2
    have hzero : ∀ s : ℝ, σ ≤ s → (fwdMap V s w).im = 0 := by
      intro s hs
      have hs0 : 0 ≤ s := ENNReal.toReal_nonneg.trans hs
      rw [fwdMap, dif_neg]
      · simp
      intro hex
      have := Thm11Asm.ofReal_lt_swallowTime_of_sol hV hw hs0 hex
      rw [hσe] at this
      exact absurd (ENNReal.ofReal_lt_ofReal_iff'.1 this).1 (not_lt.2 hs)
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨r, hr0, hrσ, hrε⟩ := FwdClock.exists_im_fwdMap_lt_of_swallowTime hV hw hσe hε
    refine ⟨t - r, by linarith, fun s (hs : 0 ≤ s) hd => ?_⟩
    have hrs : r < s := by
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.1]
    rw [hzero t hσt, Real.dist_eq, sub_zero, abs_of_nonneg (h0 s hs)]
    by_cases hsσ : σ ≤ s
    · rw [hzero s hsσ]
      exact hε
    have halive' : w ∈ H \ fwdHull V s := by
      refine ⟨hw, fun h => hsσ ?_⟩
      exact ENNReal.toReal_le_of_le_ofReal hs h.2
    exact (im_fwdMap_le_of_le hV hr0 hrs.le halive').1.trans_lt hrε

/-- The real part of `log f_t'` as an integral. -/
theorem re_logDerivFwd {V : ℝ → ℝ} (hV : Continuous V) {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (h : w ∈ H \ fwdHull V t) :
    (logDerivFwd V t w).re = ∫ r in (0 : ℝ)..t, -(2 / fwdMap V r w ^ 2).re := by
  obtain ⟨hc, hpos, -⟩ := flow_data hV ht h
  have hint : IntervalIntegrable (fun r => 2 / fwdMap V r w ^ 2) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    refine continuousOn_const.div (hc.pow 2) fun r hr => pow_ne_zero _ fun h0 => ?_
    have := hpos r hr
    rw [h0] at this
    simp at this
  have h1 := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at h1
  rw [logDerivFwd, Complex.neg_re, intervalIntegral.integral_neg, h1]

/-- A function whose integrals of the norm up to all times below `σ` are bounded is integrable up to
`σ`, with the same bound. -/
theorem integrable_of_bound {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {σ C : ℝ} (hσ : 0 ≤ σ)
    (hC : 0 ≤ C)
    (h : ∀ t, 0 ≤ t → t < σ → IntervalIntegrable f volume 0 t ∧ ∫ r in (0 : ℝ)..t, ‖f r‖ ≤ C) :
    IntervalIntegrable f volume 0 σ ∧ ∫ r in (0 : ℝ)..σ, ‖f r‖ ≤ C := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simp [hC]
  set b : ℕ → ℝ := fun n => σ - σ / (n + 2) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    have : σ / (n + 2) ≤ σ := div_le_self hσ.le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    simp only [hb]
    linarith
  have hbσ : ∀ n, b n < σ := fun n => by
    have : 0 < σ / ((n : ℝ) + 2) := by positivity
    simp only [hb]
    linarith
  have hbl : Tendsto b atTop (𝓝 σ) := by
    have h1 : Tendsto (fun n : ℕ => σ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hb] using tendsto_const_nhds.sub h1
  have hint : IntegrableOn f (Ioc 0 σ) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := C) (l := atTop)
      (a := fun _ => (0 : ℝ)) (b := b) (fun n => ?_) tendsto_const_nhds hbl
      (Eventually.of_forall fun n => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb0 n)).1 (h _ (hb0 n) (hbσ n)).1
    · have h2 := (h _ (hb0 n) (hbσ n)).2
      rwa [intervalIntegral.integral_of_le (hb0 n)] at h2
  have hii : IntervalIntegrable f volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le).2 hint
  refine ⟨hii, ?_⟩
  have hc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, ‖f r‖) (uIcc 0 σ) :=
    intervalIntegral.continuousOn_primitive_interval' hii.norm left_mem_uIcc
  have hl : Tendsto (fun n => ∫ r in (0 : ℝ)..(b n), ‖f r‖) atTop
      (𝓝 (∫ r in (0 : ℝ)..σ, ‖f r‖)) := by
    refine (hc σ right_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hbl, ?_⟩)
    refine Eventually.of_forall fun n => ?_
    rw [uIcc_of_le hσ.le]
    exact ⟨hb0 n, (hbσ n).le⟩
  exact le_of_tendsto' hl fun n => (h _ (hb0 n) (hbσ n)).2

end IGBlueprint.PrintedIV.AreaRate
