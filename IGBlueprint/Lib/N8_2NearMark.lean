import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2NearHit

/-!
Cards 05, 06 and 08 of node 8.2: the mark flow identified in the level variable, the clock
identity for a path with one near mark, and the Lipschitz dependence of the mark on its start.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach

section Entrance

theorem mark_eq_of_level {R : ℝ≥0} (V : C(Icc (0 : ℝ≥0) R, ℝ)) {t₁ : ℝ≥0} {l : ℝ → ℝ}
    (hlc : ContinuousOn l (Icc 0 t₁)) (hlm : ∀ t ∈ Icc (0:ℝ) t₁, l t ∈ Icc (0:ℝ) R) (hl1 : l t₁ = R)
    (h8 : 8 * (t₁:ℝ) ≤ (R:ℝ) ^ 2) {w : ℝ≥0 → ℝ}
    (hwc : ContinuousOn (fun s : ℝ => w s.toNNReal) (Icc 0 t₁))
    (hdrv : ∀ s ∈ Ioc (0:ℝ) t₁, drv V (l s) = w s.toNNReal)
    (hconv : ∀ H : ℝ → ℝ, Measurable H → (∀ z, 0 ≤ H z) → (∃ Bd, ∀ z, H z ≤ Bd) →
      ∀ t ∈ Icc (0:ℝ) t₁, ∫ z in (0:ℝ)..l t, coef V z * H z = ∫ s in (0:ℝ)..t, 2 * H (l s))
    {δ : ℝ} {F : ℝ → ℝ} (hF : IsCut δ F) (hk : (R:ℝ) ^ 2 / (4 * δ ^ 2) < 1)
    (hsign : (∀ x, F x ≤ 0) ∨ ∀ x, 0 ≤ F x) {Y : ℝ≥0 → ℝ} {x₀ : ℝ}
    (hYc : ContinuousOn (fun s : ℝ => Y s.toNNReal) (Icc 0 t₁))
    (hY : ∀ t ≤ t₁, Y t = x₀ + ∫ s in (0:ℝ)..t, 2 * F (Y s.toNNReal - w s.toNNReal)) :
    Y t₁ = mark F x₀ V R := by
  have hδ := hF.pos
  have hRpos : (0 : ℝ) ≤ R := NNReal.coe_nonneg R
  have hmemt : ∀ t : ℝ≥0, t ≤ t₁ → (t:ℝ) ∈ Icc (0:ℝ) t₁ := fun t ht =>
    ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  have hconv' : ∀ (g : ℝ → ℝ), Measurable g → ∀ t ≤ t₁,
      ∫ z in (0 : ℝ)..l t, coef V z * F (g z - drv V z) =
        ∫ s in (0 : ℝ)..t, 2 * F (g (l s) - w s.toNNReal) := by
    intro g hg t ht
    have hHm : Measurable fun z => F (g z - drv V z) :=
      hF.cont.measurable.comp (hg.sub (measurable_drv V))
    have hcongr : ∫ s in (0 : ℝ)..t, 2 * F (g (l s) - w s.toNNReal) =
        ∫ s in (0 : ℝ)..t, 2 * F (g (l s) - drv V (l s)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
      rw [hdrv s ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩]
    rw [hcongr]
    rcases hsign with hneg | hpos
    · have e := hconv (fun z => -F (g z - drv V z)) hHm.neg
        (fun z => by linarith [hneg (g z - drv V z)]) ⟨1 / δ, fun z => by
          have := hF.bound (g z - drv V z); rw [abs_le] at this; linarith [this.1]⟩ t (hmemt t ht)
      simp only [mul_neg, intervalIntegral.integral_neg, neg_inj] at e
      exact e
    · exact hconv (fun z => F (g z - drv V z)) hHm (fun z => hpos _) ⟨1 / δ, fun z => by
        have := hF.bound (g z - drv V z); rw [abs_le] at this; linarith [this.2]⟩ t (hmemt t ht)
  have h8' : ∀ t ≤ t₁, 8 * (t : ℝ) ≤ (R : ℝ) ^ 2 := fun t ht =>
    le_trans (by have : (t:ℝ) ≤ t₁ := by exact_mod_cast ht
                 linarith) h8
  set c₀ : ℝ := (R : ℝ) ^ 2 / (4 * δ) with hc₀
  set k : ℝ := (R : ℝ) ^ 2 / (4 * δ ^ 2) with hkdef
  have hmeasF : ∀ (G : ℝ → ℝ), ContinuousOn G (Icc 0 t₁) → ∀ t ≤ t₁,
      IntervalIntegrable (fun s => 2 * F (G s - w s.toNNReal)) volume 0 t := by
    intro G hG t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)]
    exact (continuousOn_const.mul (hF.cont.comp_continuousOn ((hG.sub hwc).mono
      (Icc_subset_Icc le_rfl (by exact_mod_cast ht)))))
  have hpicc : ∀ n, ContinuousOn (fun s : ℝ => pic F x₀ V n (l s)) (Icc 0 t₁) := fun n =>
    (continuous_pic hF x₀ V n).comp_continuousOn hlc
  have key : ∀ n : ℕ, ∀ t ≤ t₁, |Y t - pic F x₀ V n (l t)| ≤ c₀ * k ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pic, pow_zero, mul_one]
      rw [hY t ht, add_sub_cancel_left]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => 2 * F (Y s.toNNReal - w s.toNNReal)) (C := 2 / δ) fun s _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_two]
          have := hF.bound (Y s.toNNReal - w s.toNNReal)
          calc 2 * |F (Y s.toNNReal - w s.toNNReal)| ≤ 2 * (1 / δ) := by gcongr
            _ = 2 / δ := by ring
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hb
      refine hb.trans ?_
      rw [hc₀, div_mul_eq_mul_div, div_le_div_iff₀ hδ (by positivity)]
      nlinarith [h8' t ht]
    | succ n ih =>
      intro t ht
      have e1 : pic F x₀ V (n + 1) (l t) = x₀ + ∫ s in (0 : ℝ)..t,
          2 * F (pic F x₀ V n (l s) - w s.toNNReal) := by
        simp only [pic]
        rw [hconv' _ (continuous_pic hF x₀ V n).measurable t ht]
      rw [hY t ht, e1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hmeasF _ hYc t ht) (hmeasF _ (hpicc n) t ht)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := 2 / δ ^ 2 * (c₀ * k ^ n))
        (f := fun s => 2 * F (Y s.toNNReal - w s.toNNReal) -
          2 * F (pic F x₀ V n (l s) - w s.toNNReal)) fun s hs => by
          rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
          have hst : s.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (by exact_mod_cast ht))
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_two]
          have h1 := hF.lip (Y s.toNNReal - w s.toNNReal)
            (pic F x₀ V n (l s) - w s.toNNReal)
          rw [sub_sub_sub_cancel_right] at h1
          have h2 := ih s.toNNReal hst
          rw [Real.coe_toNNReal s hs.1.le] at h2
          calc 2 * |F (Y s.toNNReal - w s.toNNReal) - F (pic F x₀ V n (l s) - w s.toNNReal)|
              ≤ 2 * (|Y s.toNNReal - pic F x₀ V n (l s)| / δ ^ 2) := by gcongr
            _ ≤ 2 * (c₀ * k ^ n / δ ^ 2) := by gcongr
            _ = 2 / δ ^ 2 * (c₀ * k ^ n) := by ring
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hb
      refine hb.trans ?_
      have hck : 0 ≤ c₀ * k ^ n := by positivity
      calc 2 / δ ^ 2 * (c₀ * k ^ n) * (t : ℝ) ≤ 2 / δ ^ 2 * (c₀ * k ^ n) * ((R : ℝ) ^ 2 / 8) := by
            gcongr; linarith [h8' t ht]
        _ = c₀ * k ^ n * (2 / δ ^ 2 * ((R : ℝ) ^ 2 / 8)) := by ring
        _ = c₀ * k ^ n * k := by
            congr 1; rw [hkdef]; field_simp; ring
        _ = c₀ * k ^ (n + 1) := by ring
  -- the limit
  have hk0 : 0 ≤ k := by positivity
  have hk8 : (R : ℝ) ^ 2 / (8 * δ ^ 2) < 1 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)) hk
  have hRmem : (R : ℝ) ∈ Icc (0 : ℝ) R := ⟨hRpos, le_rfl⟩
  have hlim1 : Tendsto (fun n => pic F x₀ V n R) atTop (𝓝 (Y t₁)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n => c₀ * k ^ n) (fun n => dist_nonneg) (fun n => ?_) ?_
    · rw [Real.dist_eq, abs_sub_comm, ← hl1]; exact key n t₁ le_rfl
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).const_mul c₀
  exact tendsto_nhds_unique hlim1 (tendsto_pic_mark hF hk8 x₀ V hRmem)


theorem abs_mark_sub_mark_le {R : ℝ≥0} {δ : ℝ} {F : ℝ → ℝ} (hF : IsCut δ F)
    (hk : (R:ℝ) ^ 2 / (8 * δ ^ 2) < 1) (V : C(Icc (0 : ℝ≥0) R, ℝ)) (x x' : ℝ) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) R) :
    |mark F x V y - mark F x' V y| ≤ (1 - (R:ℝ) ^ 2 / (8 * δ ^ 2))⁻¹ * |x - x'| := by
  have hδ := hF.pos
  set q : ℝ := (R:ℝ) ^ 2 / (8 * δ ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have h1q : 0 < 1 - q := by linarith
  set B : ℝ := (1 - q)⁻¹ * |x - x'| with hB
  have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.2 h1q.le) (abs_nonneg _)
  have hfix : |x - x'| + q * B = B := by
    rw [hB]; field_simp; ring
  have key : ∀ n, ∀ z ∈ Icc (0:ℝ) R, |pic F x V n z - pic F x' V n z| ≤ B := by
    intro n
    induction n with
    | zero =>
      intro z _
      show |x - x'| ≤ B
      linarith [mul_nonneg hq0 hB0]
    | succ n ih =>
      intro z hz
      have h2 := abs_integral_coef_sub_le hF V
        (a := fun u => pic F x V n u - drv V u) (b := fun u => pic F x' V n u - drv V u)
        ((continuous_pic hF x V n).measurable.sub (measurable_drv V))
        ((continuous_pic hF x' V n).measurable.sub (measurable_drv V)) hz.1 (M := B) fun u hu => by
          rw [sub_sub_sub_cancel_right]
          exact ih u ⟨hu.1, hu.2.trans hz.2⟩
      have h3 : z ^ 2 / (8 * δ ^ 2) * B ≤ q * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 2) (by positivity)
      simp only [pic]
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (h2.trans h3)).trans_eq hfix)
  exact le_of_tendsto (((tendsto_pic_mark hF hk x V hy).sub (tendsto_pic_mark hF hk x' V hy)).abs)
    (Eventually.of_forall fun n => key n y hy)

variable {κ e : ℝ} {ρL ρR : Fin 1 → ℝ} {w : ℝ≥0 → ℝ} {vL vR : Fin 1 → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞}

theorem near_integral_coef_mul_eq {R : ℝ≥0} {U : ℝ → ℝ} (he : 0 < e) (hκ : 0 < κ) (hρL : -2 < ρL 0)
    (hρR : -2 < ρR 0)
    (h : IsIntegratedSLEPath κ (fun _ : Fin 1 => 0) (fun _ => e) ρL ρR w vL vR b ζ)
    (hb : Continuous b) (hUc : Continuous U) (hU01 : ∀ v, U v ∈ Icc (0:ℝ) 1)
    (hUeq : ∀ u, U u = logAngle w vL vR ζ u) {t₀ : ℝ≥0} (ht₀ : (t₀ : ℝ≥0∞) < ζ)
    (hR : sepN vL vR t₀ ≤ R) {H : ℝ → ℝ} (hHm : Measurable H) (hH0 : ∀ z, 0 ≤ H z) {Bd : ℝ}
    (hHb : ∀ z, H z ≤ Bd) :
    ∫ z in (0:ℝ)..sepN vL vR t₀, coef (vPath (R := R) U hUc) z * H z =
      ∫ s in (0:ℝ)..t₀, 2 * H (sepN vL vR s.toNNReal) := by
  have h' := N8_2NearHit.near_cat he hκ hρL hρR h
  have hbc := N8_2NearHit.continuous_catB hκ (N8_2NearHit.fin1 hρL) (N8_2NearHit.fin1 hρR) e hb
  obtain ⟨hU'c, hU'01, -, -⟩ := logAngle_spec h' hbc (N8_2NearHit.fin1 hρL) (N8_2NearHit.fin1 hρR)
  set U' := logAngle (N8_2NearHit.catW e w) (N8_2NearHit.catL e vL) (N8_2NearHit.catR e vR)
    (N8_2NearPath.preT e + ζ) with hU'
  set H' : ℝ → ℝ := (Ioi e).indicator H with hH'
  have hBd : 0 ≤ Bd := (hH0 0).trans (hHb 0)
  set T := N8_2NearPath.preT e with hT
  have ht : ((T + t₀ : ℝ≥0) : ℝ≥0∞) < T + ζ := N8_2NearHit.add_lt_add_life ht₀
  have hcat : ∀ s, sepN (N8_2NearHit.catL e vL) (N8_2NearHit.catR e vR) (T + s) = sepN vL vR s :=
    fun s => N8_2NearHit.sepN_cat he h s
  have key := integral_coef_mul_eq h' hU'c hU'01 (fun u => rfl) (t₀ := T + t₀) ht
    (R := R) (by rw [hcat]; exact hR) (H := H') (hHm.indicator measurableSet_Ioi)
    (fun z => indicator_nonneg (fun z _ => hH0 z) z) (Bd := Bd)
    (fun z => (indicator_le_self' (fun z _ => hH0 z) z).trans (hHb z))
  rw [hcat] at key
  have hℓ0 : 0 ≤ sepN vL vR t₀ := he.le.trans (N8_2NearHit.near_le_sepN he hκ hρL hρR h ht₀)
  have hleft : ∫ z in (0:ℝ)..sepN vL vR t₀, coef (vPath (R := R) U hUc) z * H z =
      ∫ z in (0:ℝ)..sepN vL vR t₀, coef (vPath (R := R) U' hU'c) z * H' z := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz => ?_)
    rw [uIoc_of_le hℓ0] at hz
    have hzR : z ∈ Icc (0:ℝ) R := ⟨hz.1.le, hz.2.trans hR⟩
    have hang : ∀ (W : ℝ → ℝ) (hW : Continuous W), (∀ v, W v ∈ Icc (0:ℝ) 1) →
        ang (vPath (R := R) W hW) z = W (Real.log z) := by
      intro W hW hW01
      have hc : ∀ x ∈ Icc (0:ℝ) 1, clamp01 x = x := fun x hx => by
        unfold clamp01
        rw [min_eq_right hx.2, max_eq_right hx.1]
      rw [ang, evR_vPath hW hzR, hc _ (hW01 _), mul_div_cancel_left₀ _ hz.1.ne', hc _ (hW01 _)]
    by_cases hze : z ≤ e
    · have h0 : U (Real.log z) = 0 := by
        rw [hUeq]
        exact N8_2NearHit.near_logAngle_of_le he hρL hρR h (Real.log_le_log hz.1 hze)
      have h1 : H' z = 0 := indicator_of_notMem (not_lt.2 hze) _
      simp only [coef, hang U hUc hU01, h0, h1, zero_mul, mul_zero]
    · have hze' : e < z := not_le.1 hze
      have h0 : U (Real.log z) = U' (Real.log z) := by
        rw [hUeq, hU']
        exact (N8_2NearHit.near_logAngle_of_ge he hκ hρL hρR h hb (Real.log_le_log he hze'.le)).symm
      have h1 : H' z = H z := indicator_of_mem (s := Ioi e) hze' _
      simp only [coef, hang U hUc hU01, hang U' hU'c hU'01, h0, h1]
  rw [hleft, key]
  have hTt : (((T + t₀ : ℝ≥0)) : ℝ) = (T:ℝ) + t₀ := by push_cast; ring
  have hT0 : (0:ℝ) ≤ T := NNReal.coe_nonneg T
  have ht0 : (0:ℝ) ≤ t₀ := NNReal.coe_nonneg t₀
  set f : ℝ → ℝ := fun s => 2 * H' (sepN (N8_2NearHit.catL e vL) (N8_2NearHit.catR e vR) s.toNNReal)
    with hf
  have hzero : ∀ s ∈ Ioc (0:ℝ) T, f s = 0 := by
    intro s hs
    have h1 : sepN (N8_2NearHit.catL e vL) (N8_2NearHit.catR e vR) s.toNNReal ≤ e := by
      have h2 := le_sepN_of_le h' ht (s₁ := s.toNNReal) (s₂ := T)
        (Real.toNNReal_le_iff_le_coe.2 hs.2) le_self_add
      have h3 := hcat 0
      rw [add_zero, N8_2NearHit.near_sepN_zero h] at h3
      exact h2.trans h3.le
    simp only [hf, hH', indicator_of_notMem (show _ ∉ Ioi e from not_lt.2 h1), mul_zero]
  have h1 : ∫ s in (0:ℝ)..((T + t₀ : ℝ≥0) : ℝ), f s = ∫ s in (T:ℝ)..((T:ℝ) + t₀), f s := by
    rw [hTt, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc hT0 le_rfl) fun s hs => hzero s ⟨hs.1.1, ?_⟩
    by_contra hc
    exact hs.2 ⟨not_le.1 hc, hs.1.2⟩
  have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := (t₀:ℝ)) f (T:ℝ)
  rw [add_zero] at h2
  rw [h1, ← h2]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
  rw [uIoc_of_le ht0] at hs
  have h3 : ((T:ℝ) + s).toNNReal = T + s.toNNReal := by
    rw [Real.toNNReal_add hT0 hs.1.le, Real.toNNReal_coe]
  have h4 : e < sepN vL vR s.toNNReal := by
    have h5 := N8_2NearHit.near_sepN_lt he hκ hρL hρR h ht₀ (s₁ := 0) (s₂ := s.toNNReal)
      (Real.toNNReal_pos.2 hs.1) (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rwa [N8_2NearHit.near_sepN_zero h] at h5
  simp only [hf, hH', h3, hcat, indicator_of_mem (show _ ∈ Ioi e from h4)]

end Entrance

end IGBlueprint.Lib.N8_2Arc
