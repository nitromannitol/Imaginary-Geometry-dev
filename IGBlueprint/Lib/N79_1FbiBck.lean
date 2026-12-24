import IGBlueprint.Lib.N79_1FbiFlo
import IGBlueprint.Lib.N23_1FinMono
import IGBlueprint.Lib.WinDet

/-!
# Node 79.1, second line: the cotangent flow backwards in time

`gap_keep`: seen backwards the flow does not come nearer to a mark. `band`: a solution whose gap is at least `η` goes back by a time which depends on `η` only.
`birth_low`: it goes back to the time 0, or it runs into the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin GapPath WinDet

variable {W X : Angle} {s t : ℝ≥0} {Θ : ℝ → ℝ}

theorem nn_mem {u : ℝ} (hu : u ∈ Icc (s : ℝ) t) : s ≤ u.toNNReal ∧ u.toNNReal ≤ t ∧ ((u.toNNReal : ℝ≥0) : ℝ) = u := by
  have h0 : (0 : ℝ) ≤ u := s.coe_nonneg.trans hu.1
  exact ⟨(Real.le_toNNReal_iff_coe_le h0).2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2, Real.coe_toNNReal _ h0⟩

theorem cot_mono {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) (h : y ≤ x) : Real.cot (x / 2) ≤ Real.cot (y / 2) := by
  have sx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have sy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ sx sy]
  have h1 : 0 ≤ Real.sin (x / 2 - y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, hy.1])
  rw [Real.sin_sub] at h1
  linarith

/-- The distance to a mark, on either side (`σ = ± 1`), is at least the final one at all earlier times. -/
theorem gap_keep (hW : Continuous W) (hF : ForceEq W X) (h : Back W s t Θ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < σ * (W t + X t - Θ t)) : ∀ u ∈ Icc s t, σ * (W t + X t - Θ t) ≤ σ * (W u + X u - Θ u) := by
  intro a ha
  have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 h.le
  have hat : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 ha.2
  have hsa : (s : ℝ) ≤ a := NNReal.coe_le_coe.2 ha.1
  set d : ℝ → ℝ := fun u => σ * (W u.toNNReal + X u.toNNReal - Θ u) with hd
  have dn : ∀ u : ℝ≥0, d u = σ * (W u + X u - Θ u) := fun u => by simp only [hd, Real.toNNReal_coe]
  rw [← dn, ← dn] at *
  by_contra hlt
  rw [not_le] at hlt
  have hΘc : ContinuousOn Θ (Icc (s : ℝ) t) := fun u hu => (h.der u hu).continuousWithinAt
  have hdc : ContinuousOn d (Icc (a : ℝ) t) := continuousOn_const.mul
    ((((hW.add hF.cont).comp continuous_real_toNNReal).continuousOn).sub (hΘc.mono (Icc_subset_Icc_left hsa)))
  set m := max (d a) (d t / 2) with hm
  have hmt : m < d t := max_lt hlt (by linarith)
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hSc : IsCompact (Icc (a : ℝ) t ∩ d ⁻¹' Iic m) :=
    isCompact_Icc.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hSn : (Icc (a : ℝ) t ∩ d ⁻¹' Iic m).Nonempty := ⟨a, ⟨le_rfl, hat⟩, le_max_left (d a) (d t / 2)⟩
  have hcS := hSc.sSup_mem hSn
  have hub := fun x hx => le_csSup hSc.bddAbove (a := x) hx
  set c := sSup (Icc (a : ℝ) t ∩ d ⁻¹' Iic m) with hc
  obtain ⟨⟨hc1, hc2⟩, hcm⟩ := hcS
  have hcm : d c ≤ m := hcm
  have hpos : ∀ u ∈ Ioc c (t : ℝ), 0 < d u := fun u hu => by
    by_contra h0
    exact absurd (hub u ⟨⟨hc1.trans hu.1.le, hu.2⟩, (not_lt.1 h0).trans hm0.le⟩) (not_le.2 hu.1)
  have hc0 : 0 ≤ c := a.coe_nonneg.trans hc1
  have hsub : Icc c (t : ℝ) ⊆ Icc (s : ℝ) t := Icc_subset_Icc_left (hsa.trans hc1)
  set g : ℝ → ℝ := fun u => Real.cot ((Θ u - W u.toNNReal) / 2) with hg
  have hgc : ContinuousOn g (Icc c (t : ℝ)) := by
    have h1 : ContinuousOn (fun u : ℝ => (Θ u - W u.toNNReal) / 2) (Icc c (t : ℝ)) :=
      ((hΘc.mono hsub).sub (hW.comp continuous_real_toNNReal).continuousOn).div_const 2
    have := (Real.continuous_cos.comp_continuousOn h1).div (Real.continuous_sin.comp_continuousOn h1)
      fun u hu => sin_ne (h.gap u (hsub hu))
    exact this.congr fun u _ => by simp only [hg, Real.cot_eq_cos_div_sin, Function.comp, Pi.div_apply]
  have hgi : IntervalIntegrable g volume c t := hgc.intervalIntegrable_of_Icc hc2
  have hΘi : ∫ u in c..(t : ℝ), g u = Θ t - Θ c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc2 (hΘc.mono hsub)
      (fun u hu => ((h.der u (hsub (Ioo_subset_Icc_self hu))).mono hsub).hasDerivAt (Icc_mem_nhds hu.1 hu.2)) hgi
  have hci : ∀ v : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume 0 v :=
    fun v => GapContraction.intervalIntegrable_cot hF.cont (hF.coll v)
  have hcn : ((c.toNNReal : ℝ≥0) : ℝ) = c := Real.coe_toNNReal _ hc0
  have hci' := hci c.toNNReal
  rw [hcn] at hci'
  have hXi : IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume c t := hci'.symm.trans (hci t)
  have hXint : ∫ u in c..(t : ℝ), Real.cot (X u.toNNReal / 2) = (W t + X t) - (W c.toNNReal + X c.toNNReal) := by
    rw [hF.eqn t, hF.eqn c.toNNReal]
    have := intervalIntegral.integral_interval_sub_left (hci t) hci'
    unfold cotInt
    rw [hcn]
    linarith
  have hae : ∀ᵐ u ∂volume.restrict (Ioc c (t : ℝ)), σ * (Real.cot (X u.toNNReal / 2) - g u) ≤ 0 := by
    have h2 : ∀ᵐ u ∂volume.restrict (Ioc c (t : ℝ)), X u.toNNReal ∈ Ioo 0 (2 * π) :=
      ae_restrict_of_ae_restrict_of_subset (show Ioc c (t : ℝ) ⊆ Icc 0 (t : ℝ) from fun u hu => ⟨hc0.trans hu.1.le, hu.2⟩) (hF.coll t).1
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with u hu hmu
    have h3 := h.gap u (hsub (Ioc_subset_Icc_self hmu))
    have h4 := hpos u hmu
    simp only [hd] at h4
    rcases hσ with rfl | rfl
    · have := cot_mono hu h3 (by linarith)
      simp only [hg]; linarith
    · have := cot_mono h3 hu (by linarith)
      simp only [hg]; linarith
  have hint : ∫ u in c..(t : ℝ), σ * (Real.cot (X u.toNNReal / 2) - g u) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hc2]
    exact integral_nonpos_of_ae hae
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hXi hgi, hXint, hΘi] at hint
  have e1 : d t = σ * (W t + X t - Θ t) := dn t
  have e2 : d c = σ * (W c.toNNReal + X c.toNNReal - Θ c) := rfl
  have : d t ≤ d c := by rw [e1, e2]; linarith
  linarith

/-- Two pieces of the flow. -/
theorem Back.glue {v : ℝ≥0} {Θ₁ Θ₂ : ℝ → ℝ} (h1 : Back W s v Θ₁) (h2 : Back W v t Θ₂) (he : Θ₁ v = Θ₂ v) :
    Back W s t (fun r => if r ≤ v then Θ₁ r else Θ₂ r) := by
  have hsv : (s : ℝ) ≤ v := NNReal.coe_le_coe.2 h1.le
  have hvt : (v : ℝ) ≤ t := NNReal.coe_le_coe.2 h2.le
  refine ⟨h1.le.trans h2.le, fun u hu => ?_, fun u hu => ?_⟩
  · rcases lt_trichotomy u v with hv | hv | hv
    · have hm : Icc (s : ℝ) v ∈ 𝓝[Icc (s : ℝ) t] u := mem_nhdsWithin.2 ⟨Iio (v : ℝ), isOpen_Iio, hv, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
      rw [ite_eq_left hv.le]
      refine ((h1.der u ⟨hu.1, hv.le⟩).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq ?_ (ite_eq_left hv.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with y hy using ite_eq_left (le_of_lt hy)
    · subst hv
      have a1 : HasDerivWithinAt (fun r => if r ≤ (v : ℝ) then Θ₁ r else Θ₂ r) (Real.cot ((Θ₁ v - W (v : ℝ).toNNReal) / 2)) (Icc (s : ℝ) v) v :=
        (h1.der v ⟨hsv, le_rfl⟩).congr (fun y hy => ite_eq_left hy.2) (ite_eq_left le_rfl)
      have a2 : HasDerivWithinAt (fun r => if r ≤ (v : ℝ) then Θ₁ r else Θ₂ r) (Real.cot ((Θ₁ v - W (v : ℝ).toNNReal) / 2)) (Icc (v : ℝ) t) v := by
        rw [he]
        refine (h2.der v ⟨le_rfl, hvt⟩).congr (fun y hy => ?_) ((ite_eq_left le_rfl).trans he)
        rcases hy.1.eq_or_lt with h | h
        · rw [← h, ite_eq_left le_rfl, he]
        · exact ite_eq_right (not_le.2 h)
      rw [ite_eq_left le_rfl, ← Icc_union_Icc_eq_Icc hsv hvt]
      exact a1.union a2
    · have hm : Icc (v : ℝ) t ∈ 𝓝[Icc (s : ℝ) t] u := mem_nhdsWithin.2 ⟨Ioi (v : ℝ), isOpen_Ioi, hv, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
      rw [ite_eq_right (not_le.2 hv)]
      refine ((h2.der u ⟨hv.le, hu.2⟩).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq ?_ (ite_eq_right (not_le.2 hv))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv)] with y hy using ite_eq_right (not_le.2 hy)
  · split_ifs with hv
    · exact h1.gap u ⟨hu.1, hv⟩
    · exact h2.gap u ⟨(not_le.1 hv).le, hu.2⟩

/-- **A uniform step back.** -/
theorem band (hW : Continuous W) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v ≤ T, ∀ c : ℝ, c - W v ∈ Icc η (2 * π - η) → ∃ Θ : ℝ → ℝ, Back W (v - δ) v Θ ∧ Θ v = c := by
  by_cases hηπ : η ≤ π
  swap
  · exact ⟨1, one_pos, fun v _ c hc => absurd (hc.1.trans hc.2) (by linarith [not_le.1 hηπ])⟩
  set ε := η / 2 with hε
  have hε0 : 0 < ε := half_pos hη
  have hεπ : ε < π := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun u => W u.toNNReal
  have hg : Continuous g := hW.comp continuous_real_toNNReal
  let b : ℝ → ℝ := fun x => -gDrift 1 0 ε x
  obtain ⟨⟨K, hK⟩, M, hM⟩ := WinDet.admissible_one hε0 hεπ
  have hb : Admissible b := ⟨⟨K, hK.neg⟩, M, fun y => by simpa only [b, abs_neg] using hM y⟩
  have hM' : ∀ y, ‖b y‖ ≤ M := fun y => by simpa only [b, Real.norm_eq_abs, abs_neg] using hM y
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ₀, hδ₀, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 4) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (η / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hδ1 : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ2 : M * δ ≤ η / 4 := by
    have h1 : δ ≤ η / (4 * (M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδn : ((δ.toNNReal : ℝ≥0) : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  refine ⟨δ.toNNReal, Real.toNNReal_pos.2 hδ, fun v hv c hc => ?_⟩
  set y0 := c - W v with hy0
  let w : ℝ → ℝ := fun r => -(g (v - r) - g v)
  have hw : Continuous w := ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const).neg
  let Y := pathSol b y0 w
  let U := uncSol b y0 w
  have hU0 : U 0 = y0 := uncSol_zero hb hw
  have hU := uncSol_hasDerivWithinAt (x := y0) hb hw v.coe_nonneg
  have hgv : g v = W v := by simp only [g, Real.toNNReal_coe]
  have hvT : (v : ℝ) ≤ T := NNReal.coe_le_coe.2 hv
  have hin : ∀ r ∈ Icc 0 (v : ℝ), r ≤ δ → Y r ∈ Icc ε (2 * π - ε) := by
    intro r hr hrδ
    have h1 : ‖U r - U 0‖ ≤ M * ‖r - 0‖ :=
      (convex_Icc (0 : ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le (f := U) (fun x hx => hU x hx) (fun x _ => hM' _) ⟨le_rfl, v.coe_nonneg⟩ hr
    have h2 : dist (g (v - r)) (g v) < η / 4 := hδc _ ⟨by linarith [hr.2], by linarith [hr.1]⟩ _ ⟨v.coe_nonneg, hvT⟩ (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.1]; exact hrδ.trans_lt hδ1)
    rw [hU0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1] at h1
    have h1' : |U r - y0| ≤ η / 4 := h1.trans ((mul_le_mul_of_nonneg_left hrδ hM0).trans hδ2)
    rw [Real.dist_eq] at h2
    obtain ⟨a1, a2⟩ := abs_le.1 h1'
    obtain ⟨a3, a4⟩ := abs_lt.1 h2
    have e : Y r = U r + -(g (v - r) - g v) := rfl
    rw [e]
    constructor <;> linarith [hc.1, hc.2]
  let Θ : ℝ → ℝ := fun u => U (v - u) + W v
  have hrel (u : ℝ) : Θ u - W u.toNNReal = Y (v - u) := by
    change U (v - u) + W v - W u.toNNReal = U (v - u) + -(g (v - (v - u)) - g v)
    rw [hgv, sub_sub_cancel]
    ring
  set a : ℝ≥0 := v - δ.toNNReal with ha
  have hab : (v : ℝ) - δ ≤ a := by
    have : v ≤ a + δ.toNNReal := le_tsub_add
    have := NNReal.coe_le_coe.2 this
    rw [NNReal.coe_add, hδn] at this
    linarith
  have hr (u : ℝ) (hu : u ∈ Icc (a : ℝ) v) : (v : ℝ) - u ∈ Icc 0 (v : ℝ) ∧ (v : ℝ) - u ≤ δ :=
    ⟨⟨by linarith [hu.2], by linarith [hu.1, a.coe_nonneg]⟩, by linarith [hu.1]⟩
  refine ⟨Θ, ⟨tsub_le_self, fun u hu => ?_, fun u hu => ?_⟩, ?_⟩
  · have h1 := hU (v - u) (hr u hu).1
    have h2 : HasDerivWithinAt (fun u : ℝ => (v : ℝ) - u) (-1) (Icc (a : ℝ) v) u :=
      ((hasDerivAt_id u).const_sub (v : ℝ)).hasDerivWithinAt
    have h3 := (h1.comp u h2 (fun x hx => (hr x hx).1)).add_const (W v)
    refine h3.congr_deriv ?_
    change -gDrift 1 0 ε (Y (v - u)) * (-1) = _
    rw [hrel, gDrift_of_mem (hin _ (hr u hu).1 (hr u hu).2)]
    ring
  · have h := hin _ (hr u hu).1 (hr u hu).2
    rw [hrel]
    exact ⟨hε0.trans_le h.1, by linarith [h.2]⟩
  · change U (v - v) + W v = c
    rw [sub_self, hU0, hy0]; ring

/-- **The flow goes back to the time 0 or runs into the driver** at a time `a`, from below or from above. -/
theorem birth_of (hW : Continuous W) {θ : ℝ} (hθ : θ - W t ∈ Ioo 0 (2 * π)) :
    (∃ Θ, Back W 0 t Θ ∧ Θ t = θ) ∨ ∃ a < t, ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back W s t Θ ∧ Θ t = θ ∧
      (Θ s - W s < ε ∨ 2 * π - ε < Θ s - W s) := by
  by_cases h0 : ∃ Θ, Back W 0 t Θ ∧ Θ t = θ
  · exact Or.inl h0
  right
  set S : Set ℝ≥0 := {s | ∃ Θ, Back W s t Θ ∧ Θ t = θ} with hS
  have hbd : BddBelow S := OrderBot.bddBelow S
  have stay : ∀ s ∈ S, ∀ δ : ℝ≥0, 0 < δ → s - δ ∈ S → sInf S + δ ≤ s := by
    intro s _ δ _ hs'
    have h1 : sInf S ≤ s - δ := csInf_le hbd hs'
    by_cases h2 : s ≤ δ
    · rw [tsub_eq_zero_of_le h2] at hs'
      exact absurd hs' h0
    · exact (add_le_add_left h1 δ).trans (tsub_add_cancel_of_le (not_le.1 h2).le).le
  have htS : t ∈ S := by
    refine ⟨fun _ => θ, ⟨le_rfl, fun u hu => ?_, fun u hu => ?_⟩, rfl⟩
    · have : u = t := le_antisymm hu.2 hu.1
      subst this
      rw [Icc_self]
      rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self]; simp
    · have : u = t := le_antisymm hu.2 hu.1
      rw [this, Real.toNNReal_coe]; exact hθ
  refine ⟨sInf S, ?_, fun ε hε => ?_⟩
  · set η := min (θ - W t) (2 * π - (θ - W t)) with hη
    have hη0 : 0 < η := lt_min hθ.1 (by linarith [hθ.2])
    obtain ⟨δ, hδ, hb⟩ := band hW t hη0
    obtain ⟨Θ, h1, h2⟩ := hb t le_rfl θ ⟨min_le_left _ _, by linarith [min_le_right (θ - W t) (2 * π - (θ - W t))]⟩
    exact (lt_add_of_pos_right _ hδ).trans_le (stay t htS δ hδ ⟨Θ, h1, h2⟩)
  · obtain ⟨δ, hδ, hb⟩ := band hW t hε
    have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.2 hε
    obtain ⟨s, hsS, hs⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ (lt_add_of_pos_right (sInf S) (lt_min hδ hε'))
    have hsS' := hsS
    obtain ⟨Θ, h1, h2⟩ := hsS'
    refine ⟨s, csInf_le hbd hsS, ?_, Θ, h1, h2, ?_⟩
    · have := NNReal.coe_lt_coe.2 (hs.trans_le (add_le_add_right (min_le_right δ ε.toNNReal) _))
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at this
    · by_contra hcon
      push Not at hcon
      obtain ⟨Θ', g1, g2⟩ := hb s h1.le (Θ s) hcon
      have hg := g1.glue h1 g2
      have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 h1.le
      have hmem : s - δ ∈ S := by
        refine ⟨_, hg, ?_⟩
        rcases hst.eq_or_lt with h | h
        · rw [ite_eq_left h.ge, ← h2, ← h, g2]
        · rw [ite_eq_right (not_le.2 h), h2]
      have := stay s ⟨Θ, h1, h2⟩ δ hδ hmem
      exact absurd (this.trans_lt (hs.trans_le (add_le_add_right (min_le_left δ ε.toNNReal) _))) (lt_irrefl _)

end IGBlueprint.Lib.N79_1Fbi
