import InteractingSLE.Spec.Sec2.TwoSeedLawBridge

/-!
# Node 8.2, D1a: a two-mark path whose right mark starts at `e > 0`

Leo's pathwise lemmas on two marks assume that both start at `0`. A path with marks started at
`(0⁻, e)` is the end of a path with marks started at `(0⁻, 0⁺)`: put in front of it Leo's explicit
construction from the angle `preU e u = min (1/2) |log e - u|`, stopped when the separation is `e`;
the angle is `0` there, so the driving point sits on the left mark.

* `cat_path`: the concatenation satisfies `IsIntegratedSLEPath` with both marks started at `0`;
* `near_*`: the facts on hitting times, angle, coordinates and generator used by Leo's martingale
  argument, for the start `(0⁻, e)` and the levels above `e`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.TwoSeed

namespace IGBlueprint.Lib.N8_2NearPath

/-! ### The prefix -/

/-- The angle of the prefix: it vanishes exactly at `log e`. -/
def preU (e v : ℝ) : ℝ := min (1 / 2) |log e - v|

theorem continuous_preU (e : ℝ) : Continuous (preU e) :=
  continuous_const.min (continuous_const.sub continuous_id).abs

theorem preU_mem (e v : ℝ) : preU e v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (abs_nonneg _), (min_le_left _ _).trans (by norm_num)⟩

theorem preU_log (e : ℝ) : preU e (log e) = 0 := by simp [preU]

theorem volume_preU (e : ℝ) : volume {v | preU e v = 0 ∨ preU e v = 1} = 0 := by
  refine measure_mono_null (t := {log e}) ?_ (measure_singleton _)
  rintro v (h | h)
  · unfold preU at h
    rcases min_choice (1 / 2 : ℝ) |log e - v| with h' | h'
    · rw [h'] at h; norm_num at h
    · rw [h'] at h
      have := abs_eq_zero.1 h
      rw [mem_singleton_iff]; linarith
  · exfalso
    have h2 : preU e v ≤ 1 / 2 := min_le_left _ _
    rw [h] at h2; norm_num at h2

theorem tendsto_clock_preU (e : ℝ) : Tendsto (clock (preU e)) atTop atTop := by
  have hC : 0 < exp (2 * (log e + 1 / 2)) / 8 := by positivity
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_atTop_add_const_right atTop (-(log e + 1 / 2)) tendsto_id).atTop_mul_const hC)
  filter_upwards [eventually_ge_atTop (log e + 1 / 2)] with u hu
  have h1 := clock_sub (continuous_preU e) (preU_mem e) (log e + 1 / 2) u
  have h2 := clock_nonneg (preU_mem e) (log e + 1 / 2)
  have h3 : (u - (log e + 1 / 2)) * (exp (2 * (log e + 1 / 2)) / 8) ≤
      ∫ v in (log e + 1 / 2)..u, clockDensity (preU e) v := by
    have h := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const (μ := volume) (c := exp (2 * (log e + 1 / 2)) / 8))
      ((continuous_clockDensity (continuous_preU e)).intervalIntegrable _ _) (fun v hv => ?_)
    · rwa [intervalIntegral.integral_const, smul_eq_mul] at h
    · have hU : preU e v = 1 / 2 := min_eq_left (by
        rw [abs_sub_comm]
        exact le_trans (by linarith [hv.1]) (le_abs_self _))
      have hexp := exp_le_exp.2 (show 2 * (log e + 1 / 2) ≤ 2 * v by linarith [hv.1])
      rw [clockDensity, hU]
      linarith
  simp only [id]
  linarith

/-- The length of the prefix. -/
def preT (e : ℝ) : ℝ≥0 := (clock (preU e) (log e)).toNNReal

theorem coe_preT (e : ℝ) : (preT e : ℝ) = clock (preU e) (log e) :=
  Real.coe_toNNReal _ (clock_nonneg (preU_mem e) _)

theorem preT_pos (e : ℝ) : 0 < preT e := by
  rw [← NNReal.coe_pos, coe_preT]
  exact clock_pos (continuous_preU e) (preU_mem e) (volume_preU e) _

theorem pre_gapL (e : ℝ) : wPath (preU e) (preT e) = vLPath (preU e) 0 (preT e) := by
  have h := phys_driver_sub_phys_lowerL_clock (continuous_preU e) (preU_mem e) (volume_preU e)
    (tendsto_clock_preU e) (log e)
  rw [preU_log, mul_zero, ← coe_preT] at h
  exact sub_eq_zero.1 h

theorem pre_gapR {e : ℝ} (he : 0 < e) :
    vRPath (preU e) 0 (preT e) = wPath (preU e) (preT e) + e := by
  have h := phys_upperL_sub_phys_driver_clock (continuous_preU e) (preU_mem e) (volume_preU e)
    (tendsto_clock_preU e) (log e)
  rw [preU_log, sub_zero, mul_one, exp_log he, ← coe_preT] at h
  exact (sub_eq_iff_eq_add'.1 h)

theorem pre_path (e : ℝ) {κ : ℝ} (hκ : 0 < κ) {ρL ρR : Fin 1 → ℝ} (hρL : ∀ i, -2 < ρL i)
    (hρR : ∀ i, -2 < ρR i) :
    IsIntegratedSLEPath κ (fun _ => 0) (fun _ => 0) ρL ρR (wPath (preU e)) (vLPath (preU e))
      (vRPath (preU e)) (bPath κ ρL ρR (preU e)) ⊤ :=
  isIntegratedSLEPath_twoSeed (continuous_preU e) (preU_mem e) (volume_preU e)
    (tendsto_clock_preU e) hκ hρL hρR

/-! ### Concatenation -/

/-- `p` up to time `T`, then the increments of `f`. -/
def cat (T : ℝ≥0) (p f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := p (min t T) + (f (t - T) - f 0)

theorem cat_of_le {T t : ℝ≥0} (p f : ℝ≥0 → ℝ) (h : t ≤ T) : cat T p f t = p t := by
  rw [cat, min_eq_left h, tsub_eq_zero_of_le h, sub_self, add_zero]

theorem cat_of_ge {T t : ℝ≥0} (p f : ℝ≥0 → ℝ) (h : T ≤ t) :
    cat T p f t = p T + (f (t - T) - f 0) := by rw [cat, min_eq_right h]

theorem cat_add (T s : ℝ≥0) (p f : ℝ≥0 → ℝ) : cat T p f (T + s) = p T + (f s - f 0) := by
  rw [cat_of_ge p f le_self_add, add_tsub_cancel_left]

theorem toNNReal_sub_coe (T : ℝ≥0) (s : ℝ) : (s - T).toNNReal = s.toNNReal - T := by
  rw [NNReal.sub_def]
  rcases le_total 0 s with hs | hs
  · rw [Real.coe_toNNReal _ hs]
  · rw [Real.toNNReal_of_nonpos hs, NNReal.coe_zero, Real.toNNReal_of_nonpos,
      Real.toNNReal_of_nonpos]
    · linarith [T.coe_nonneg]
    · linarith [T.coe_nonneg]

theorem toNNReal_add_neg (T : ℝ≥0) (s : ℝ) : (s + -(T : ℝ)).toNNReal = s.toNNReal - T := by
  rw [← sub_eq_add_neg, toNNReal_sub_coe]

theorem le_toNNReal {T : ℝ≥0} {s : ℝ} (h : (T : ℝ) ≤ s) : T ≤ s.toNNReal := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (T.coe_nonneg.trans h)]; exact h

theorem integral_cat {T t : ℝ≥0} {Fp F F' : ℝ → ℝ} (h1 : ∀ s : ℝ, s ≤ T → F' s = Fp s)
    (h2 : ∀ s : ℝ, (T : ℝ) ≤ s → F' s = F (s - T))
    (hFp : IntervalIntegrable Fp volume 0 (min t T : ℝ≥0))
    (hF : IntervalIntegrable F volume 0 (t - T : ℝ≥0)) :
    IntervalIntegrable F' volume 0 t ∧
      ∫ s in (0 : ℝ)..t, F' s =
        (∫ s in (0 : ℝ)..(min t T : ℝ≥0), Fp s) + ∫ s in (0 : ℝ)..(t - T : ℝ≥0), F s := by
  rcases le_total t T with ht | ht
  · rw [min_eq_left ht] at hFp ⊢
    rw [tsub_eq_zero_of_le ht, NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    have heq : ∀ s ∈ uIcc (0 : ℝ) t, F' s = Fp s := fun s hs => h1 s (by
      rw [uIcc_of_le t.coe_nonneg] at hs
      exact hs.2.trans (by exact_mod_cast ht))
    exact ⟨hFp.congr fun s hs => (heq s (uIoc_subset_uIcc hs)).symm,
      intervalIntegral.integral_congr heq⟩
  · rw [min_eq_right ht] at hFp ⊢
    have hcast : ((t - T : ℝ≥0) : ℝ) = t - T := NNReal.coe_sub ht
    have hTt : (T : ℝ) ≤ t := by exact_mod_cast ht
    have hA : ∀ s ∈ uIcc (0 : ℝ) T, F' s = Fp s := fun s hs => h1 s (by
      rw [uIcc_of_le T.coe_nonneg] at hs; exact hs.2)
    have hB : ∀ s ∈ uIcc (T : ℝ) t, F' s = F (s - T) := fun s hs => h2 s (by
      rw [uIcc_of_le hTt] at hs; exact hs.1)
    have hFs : IntervalIntegrable (fun s => F (s - T)) volume T t := by
      have := hF.comp_sub_right (T : ℝ)
      rwa [zero_add, hcast, sub_add_cancel] at this
    have hIA : IntervalIntegrable F' volume 0 T :=
      hFp.congr fun s hs => (hA s (uIoc_subset_uIcc hs)).symm
    have hIB : IntervalIntegrable F' volume T t :=
      hFs.congr fun s hs => (hB s (uIoc_subset_uIcc hs)).symm
    refine ⟨hIA.trans hIB, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hIA hIB,
      intervalIntegral.integral_congr hA, intervalIntegral.integral_congr hB,
      intervalIntegral.integral_comp_sub_right F (T : ℝ), sub_self, hcast]

theorem continuousOn_cat {T : ℝ≥0} {ζ : ℝ≥0∞} {p f : ℝ≥0 → ℝ}
    (hp : ContinuousOn p {t | (t : ℝ≥0∞) < ⊤}) (hf : ContinuousOn f {t | (t : ℝ≥0∞) < ζ})
    (hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T + ζ → ((t - T : ℝ≥0) : ℝ≥0∞) < ζ) :
    ContinuousOn (cat T p f) {t | (t : ℝ≥0∞) < T + ζ} := by
  have hp' : Continuous p := by
    rw [← continuousOn_univ]
    exact hp.mono fun t _ => ENNReal.coe_lt_top
  exact (hp'.comp (continuous_id.min continuous_const)).continuousOn.add
    ((hf.comp (continuous_id.sub continuous_const).continuousOn fun t ht => hlt t ht).sub
      continuousOn_const)

theorem two_div_sub (a c : ℝ) : 2 / (a - c) = -2 * (c - a)⁻¹ := by
  rw [← neg_sub c a, div_neg, div_eq_mul_inv, neg_mul]

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞}

theorem lifetime_pos (h : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR w vL vR b ζ)
    (hρL : ∀ i, -2 < ρL i) (hρR : ∀ i, -2 < ρR i) : 0 < ζ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := h
  exact pos_iff_ne_zero.2 fun hz => not_thresholdCondition_fin_one hρL hρR _ _ _ (h0 hz)

/-- **Concatenation.** A path with marks `(0⁻, 0⁺)`, stopped at a time when the driving point is on
the left mark and the separation is `e`, followed by a path with marks `(0⁻, e)`. -/
theorem cat_path {T : ℝ≥0} (hT : 0 < T) {wp : ℝ≥0 → ℝ} {vLp vRp : Fin 1 → ℝ≥0 → ℝ} {bp : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => 0) ρL ρR wp vLp vRp bp ⊤)
    (hpL : ∀ i, wp T = vLp i T) (hpR : ∀ i, vRp i T = wp T + e)
    (h : IsIntegratedSLEPath κ (fun _ => 0) (fun _ => e) ρL ρR w vL vR b ζ)
    (hρL : ∀ i, -2 < ρL i) (hρR : ∀ i, -2 < ρR i) :
    IsIntegratedSLEPath κ (fun _ => 0) (fun _ => 0) ρL ρR (cat T wp w)
      (fun i => cat T (vLp i) (vL i)) (fun i => cat T (vRp i) (vR i)) (cat T bp b) (T + ζ) := by
  have hζ := lifetime_pos h hρL hρR
  obtain ⟨hw0, hL0, hR0, hcw, hcL, hcR, -, hLw, hwR, -, hiL, hiR, hweq, hLeq, hReq, hcolL, hcolR,
    -, -, hthr⟩ := h
  obtain ⟨pw0, pL0, pR0, pcw, pcL, pcR, -, pLw, pwR, -, piL, piR, pweq, pLeq, pReq, pcolL, pcolR,
    -, -, -⟩ := hp
  replace hL0 : ∀ i, vL i 0 = 0 := hL0
  replace hR0 : ∀ i, vR i 0 = e := hR0
  replace pL0 : ∀ i, vLp i 0 = 0 := pL0
  replace pR0 : ∀ i, vRp i 0 = 0 := pR0
  have htop : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ⊤ := fun t => ENNReal.coe_lt_top
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T + ζ → ((t - T : ℝ≥0) : ℝ≥0∞) < ζ := by
    intro t ht
    rcases le_total t T with h' | h'
    · rw [tsub_eq_zero_of_le h']; simpa using hζ
    · have h1 : (t : ℝ≥0∞) = T + (t - T : ℝ≥0) := by
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le h']
      rw [h1] at ht
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 ht
  -- the gaps in `ℝ≥0`
  have gL1 : ∀ (t : ℝ≥0) i, t ≤ T → cat T wp w t - cat T (vLp i) (vL i) t = wp t - vLp i t :=
    fun t i ht => by rw [cat_of_le _ _ ht, cat_of_le _ _ ht]
  have gL2 : ∀ (t : ℝ≥0) i, T ≤ t →
      cat T wp w t - cat T (vLp i) (vL i) t = w (t - T) - vL i (t - T) := fun t i ht => by
    rw [cat_of_ge _ _ ht, cat_of_ge _ _ ht, hw0, hL0, hpL i]; ring
  have gR1 : ∀ (t : ℝ≥0) i, t ≤ T → cat T wp w t - cat T (vRp i) (vR i) t = wp t - vRp i t :=
    fun t i ht => by rw [cat_of_le _ _ ht, cat_of_le _ _ ht]
  have gR2 : ∀ (t : ℝ≥0) i, T ≤ t →
      cat T wp w t - cat T (vRp i) (vR i) t = w (t - T) - vR i (t - T) := fun t i ht => by
    rw [cat_of_ge _ _ ht, cat_of_ge _ _ ht, hw0, hR0, hpR i]; ring
  -- inverse gaps
  have IL : ∀ (t : ℝ≥0), (t : ℝ≥0∞) < T + ζ → ∀ i (c : ℝ),
      IntervalIntegrable (fun s : ℝ => c * (cat T wp w s.toNNReal -
        cat T (vLp i) (vL i) s.toNNReal)⁻¹) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, c * (cat T wp w s.toNNReal - cat T (vLp i) (vL i) s.toNNReal)⁻¹ =
        (∫ s in (0 : ℝ)..(min t T : ℝ≥0), c * (wp s.toNNReal - vLp i s.toNNReal)⁻¹) +
        ∫ s in (0 : ℝ)..(t - T : ℝ≥0), c * (w s.toNNReal - vL i s.toNNReal)⁻¹ := by
    intro t ht i c
    refine integral_cat (F := fun s : ℝ => c * (w s.toNNReal - vL i s.toNNReal)⁻¹)
      (fun s hs => ?_) (fun s hs => ?_) ((piL _ (htop _) i).const_mul c)
      ((hiL _ (hlt t ht) i).const_mul c)
    · simp only [gL1 _ i (Real.toNNReal_le_iff_le_coe.2 hs)]
    · simp only [gL2 _ i (le_toNNReal hs), toNNReal_sub_coe]
  have IR : ∀ (t : ℝ≥0), (t : ℝ≥0∞) < T + ζ → ∀ i (c : ℝ),
      IntervalIntegrable (fun s : ℝ => c * (cat T wp w s.toNNReal -
        cat T (vRp i) (vR i) s.toNNReal)⁻¹) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, c * (cat T wp w s.toNNReal - cat T (vRp i) (vR i) s.toNNReal)⁻¹ =
        (∫ s in (0 : ℝ)..(min t T : ℝ≥0), c * (wp s.toNNReal - vRp i s.toNNReal)⁻¹) +
        ∫ s in (0 : ℝ)..(t - T : ℝ≥0), c * (w s.toNNReal - vR i s.toNNReal)⁻¹ := by
    intro t ht i c
    refine integral_cat (F := fun s : ℝ => c * (w s.toNNReal - vR i s.toNNReal)⁻¹)
      (fun s hs => ?_) (fun s hs => ?_) ((piR _ (htop _) i).const_mul c)
      ((hiR _ (hlt t ht) i).const_mul c)
    · simp only [gR1 _ i (Real.toNNReal_le_iff_le_coe.2 hs)]
    · simp only [gR2 _ i (le_toNNReal hs), toNNReal_sub_coe]
  have hb0 : Real.sqrt κ * b 0 = 0 := by
    have h0 := hweq 0 (by simpa using hζ)
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero, add_zero]
      at h0
    rw [← h0, hw0]
  refine ⟨?_, fun i => ?_, fun i => ?_, continuousOn_cat pcw hcw hlt,
    fun i => continuousOn_cat (pcL i) (hcL i) hlt, fun i => continuousOn_cat (pcR i) (hcR i) hlt,
    fun _ _ i j _ => by rw [Subsingleton.elim i j], fun t ht i => ?_, fun t ht i => ?_,
    fun _ _ i j _ => by rw [Subsingleton.elim i j], fun t ht i => ?_, fun t ht i => ?_,
    fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_, fun i => ?_, fun i => ?_,
    fun t _ => not_thresholdCondition_fin_one hρL hρR _ _ _, fun h0 => ?_, ?_⟩
  · rw [cat_of_le _ _ zero_le, pw0]
  · exact (cat_of_le _ _ zero_le).trans (pL0 i)
  · exact (cat_of_le _ _ zero_le).trans (pR0 i)
  · refine sub_nonneg.1 ?_
    rcases le_total t T with h' | h'
    · rw [gL1 t i h']; exact sub_nonneg.2 (pLw t (htop t) i)
    · rw [gL2 t i h']; exact sub_nonneg.2 (hLw _ (hlt t ht) i)
  · refine sub_nonpos.1 ?_
    rcases le_total t T with h' | h'
    · rw [gR1 t i h']; exact sub_nonpos.2 (pwR t (htop t) i)
    · rw [gR2 t i h']; exact sub_nonpos.2 (hwR _ (hlt t ht) i)
  · simpa only [one_mul] using (IL t ht i 1).1
  · simpa only [one_mul] using (IR t ht i 1).1
  · -- the driving equation
    have h1 := pweq (min t T) (htop _)
    have h2 := hweq (t - T) (hlt t ht)
    simp only [Fin.sum_univ_one, div_eq_mul_inv] at h1 h2 ⊢
    rw [(IL t ht 0 (ρL 0)).2, (IR t ht 0 (ρR 0)).2]
    simp only [cat]
    linear_combination h1 + h2 - hw0 + hb0
  · -- the left mark
    have h1 := pLeq (min t T) (htop _) i
    have h2 := hLeq (t - T) (hlt t ht) i
    simp only [two_div_sub] at h1 h2 ⊢
    rw [(IL t ht i (-2)).2]
    simp only [cat]
    linear_combination h1 + h2 - hL0 i
  · -- the right mark
    have h1 := pReq (min t T) (htop _) i
    have h2 := hReq (t - T) (hlt t ht) i
    simp only [two_div_sub] at h1 h2 ⊢
    rw [(IR t ht i (-2)).2]
    simp only [cat]
    linear_combination h1 + h2 - hR0 i
  · -- the left collision set
    refine measure_mono_null (t := {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ⊤ ∧
      wp s.toNNReal = vLp i s.toNNReal} ∪ (fun s : ℝ => s + -(T : ℝ)) ⁻¹' {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vL i s.toNNReal}) ?_
      (measure_union_null (pcolL i) (by rw [measure_preimage_add_right]; exact hcolL i))
    rintro s ⟨hs0, hsζ, hs⟩
    rcases le_total s T with h' | h'
    · refine Or.inl ⟨hs0, htop _, sub_eq_zero.1 ?_⟩
      rw [← gL1 _ i (Real.toNNReal_le_iff_le_coe.2 h')]; exact sub_eq_zero.2 hs
    · refine Or.inr ⟨by simpa using h', ?_, sub_eq_zero.1 ?_⟩
      · show (((s + -(T : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ
        rw [toNNReal_add_neg]; exact hlt _ hsζ
      · show w (s + -(T : ℝ)).toNNReal - vL i (s + -(T : ℝ)).toNNReal = 0
        rw [toNNReal_add_neg, ← gL2 _ i (le_toNNReal h')]
        exact sub_eq_zero.2 hs
  · -- the right collision set
    refine measure_mono_null (t := {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ⊤ ∧
      wp s.toNNReal = vRp i s.toNNReal} ∪ (fun s : ℝ => s + -(T : ℝ)) ⁻¹' {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vR i s.toNNReal}) ?_
      (measure_union_null (pcolR i) (by rw [measure_preimage_add_right]; exact hcolR i))
    rintro s ⟨hs0, hsζ, hs⟩
    rcases le_total s T with h' | h'
    · refine Or.inl ⟨hs0, htop _, sub_eq_zero.1 ?_⟩
      rw [← gR1 _ i (Real.toNNReal_le_iff_le_coe.2 h')]; exact sub_eq_zero.2 hs
    · refine Or.inr ⟨by simpa using h', ?_, sub_eq_zero.1 ?_⟩
      · show (((s + -(T : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ
        rw [toNNReal_add_neg]; exact hlt _ hsζ
      · show w (s + -(T : ℝ)).toNNReal - vR i (s + -(T : ℝ)).toNNReal = 0
        rw [toNNReal_add_neg, ← gR2 _ i (le_toNNReal h')]
        exact sub_eq_zero.2 hs
  · exact absurd (ENNReal.coe_eq_zero.1 (add_eq_zero.1 h0).1) hT.ne'
  · -- maximality
    intro S hS hSe w₀ vL₀ vR₀ hlim
    exfalso
    have hζt : ζ ≠ ⊤ := by
      rintro rfl
      rw [add_top] at hSe
      exact ENNReal.coe_ne_top hSe
    lift ζ to ℝ≥0 using hζt with Z
    have hSZ : S = T + Z := by exact_mod_cast hSe
    subst hSZ
    have hZ : 0 < Z := by exact_mod_cast hζ
    have hmap : Tendsto (fun s : ℝ≥0 => T + s) (𝓝[<] Z) (𝓝[<] (T + Z)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' Z _ rfl).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => by
          simpa using (show s < Z from hs)⟩
    have hl := hlim.comp hmap
    have hl1 : Tendsto (fun s => cat T wp w (T + s)) (𝓝[<] Z) (𝓝 w₀) := hl.fst_nhds
    have hl2 : ∀ i, Tendsto (fun s => cat T (vLp i) (vL i) (T + s)) (𝓝[<] Z) (𝓝 (vL₀ i)) :=
      fun i => tendsto_pi_nhds.1 hl.snd_nhds.fst_nhds i
    have hl3 : ∀ i, Tendsto (fun s => cat T (vRp i) (vR i) (T + s)) (𝓝[<] Z) (𝓝 (vR₀ i)) :=
      fun i => tendsto_pi_nhds.1 hl.snd_nhds.snd_nhds i
    refine not_thresholdCondition_fin_one hρL hρR _ _ _
      (hthr Z hZ rfl (w₀ - wp T) (fun i => vL₀ i - vLp i T) (fun i => vR₀ i - vRp i T + e)
        (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
          (tendsto_pi_nhds.2 fun i => ?_))))
    · refine (hl1.sub_const (wp T)).congr fun s => ?_
      rw [cat_add, hw0]; ring
    · refine ((hl2 i).sub_const (vLp i T)).congr fun s => ?_
      rw [cat_add, hL0]; ring
    · refine (((hl3 i).sub_const (vRp i T)).add_const e).congr fun s => ?_
      rw [cat_add, hR0]; ring

end IGBlueprint.Lib.N8_2NearPath
