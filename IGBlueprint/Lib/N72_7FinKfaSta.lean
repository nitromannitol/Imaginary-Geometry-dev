import IGBlueprint.Lib.N72_7FinKfaExc
import IGBlueprint.Lib.N72_7FinKfaDefs

/-!
# Node 72.7, `FlankA`: the start and the end of the excursion

`start_gap`: just after the first visit of `1 + q` the gap is inside `(0, 2π)`. `free_right`: at this visit the line just to the right of `1 + q` is free. `two_acc`: when the path comes to `q`, and the
circle point of `q` was visited only once before (at `1 + q`), the tip is its only access (method of `N72_7FinKfbLat.one_acc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep continuous_coverTip traceSet_disjoint)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order Rfo)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Dense pocket tip_cv em_val em_zero')

variable {r : Radial} {t : ℝ≥0} {q y : ℝ}

theorem cv_cont (hA : AllGen r.W) : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _

theorem cv_zero (hA : AllGen r.W) : cv r 0 = ((0 : ℝ) : ℂ) := by
  unfold cv; rw [radialCoverTip_zero hA.cont (hA.gen0 0)]; simp

/-- The path keeps away from `q` up to the first visit of `1 + q`. -/
theorem away (hA : AllGen r.W) {t₁ : ℝ≥0} (hno : ∀ u ≤ t₁, cv r u ≠ q) : ∃ ε > 0, ∀ u ≤ t₁, ε ≤ dist (cv r u) q := by
  have hK : IsClosed (cv r '' Icc 0 t₁) := (isCompact_Icc.image (cv_cont hA)).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (q : ℂ) (by rintro ⟨u, hu, e⟩; exact hno u hu.2 e)
  exact ⟨ε, hε, fun u hu => not_lt.1 fun h => hb (a := cv r u) h ⟨u, ⟨bot_le, hu⟩, rfl⟩⟩

theorem Neu.no_foot {t₁ : ℝ≥0} (hN : Neu r t₁ (1 + q)) : ∀ u ≤ t₁, cv r u ≠ q := fun u hu e => by
  rcases hu.eq_or_lt with rfl | hu
  · have := hN.val; rw [e] at this; have : q = 1 + q := by exact_mod_cast this
    linarith
  · exact hN.new u hu (-1) (by rw [e]; push_cast; ring)

/-- **When the gap comes to `0`, the path goes beyond `1 + q`** if it is at `1 + q` and was not at `q`: impossible, if `q` is the foot. -/
theorem no_rise (h : Bas r) (hR : Rise r) (hq : Rfo r q) {u σ : ℝ≥0} (hu : u < σ) (hg : ∀ s ∈ Ico u σ, r.oneGap s ≠ 0) (h0 : r.oneGap σ = 0)
    (hσ : cv r σ = ((1 + q : ℝ) : ℂ)) (hno : ∀ s ≤ σ, cv r s ≠ q) : False := by
  have hp := Real.pi_pos
  have hA := h.gen
  obtain ⟨θ₀, t0, h1⟩ := right_real h h0 hσ (fun s hs e => hno s hs (by rw [e]; push_cast; ring)) one_pos
  obtain ⟨s, -, -, x, hx, e⟩ := hR u σ hu hg h0 (2 * π * θ₀) (by have := t0.1; positivity)
  have hx0 : 0 < x / (2 * π) := div_pos hx.1 (by linarith)
  have hx1 : 2 * π * (x / (2 * π)) = x := by field_simp
  have hxθ : x / (2 * π) ≤ θ₀ := by rw [div_le_iff₀ (by linarith)]; linarith [hx.2]
  obtain ⟨v, hv, hv1, hval⟩ := h1 (x / (2 * π)) ⟨hx0, hxθ⟩
  have h2 : cv r (σ + s) = v := by
    have h3 := inv_tip hA (σ + s)
    rw [N23_1Fin.coverInv_step hA (le_self_add : σ ≤ σ + s) (by simp), e, show r.W σ + x = r.W σ + 2 * π * (x / (2 * π)) by rw [hx1], hval] at h3
    push_cast at h3
    exact (mul_left_cancel₀ tpi_ne (add_left_cancel h3)).symm
  have hv2 : v = 1 + q := le_antisymm ((hq.2.2 _ v h2).2 ⟨by linarith [hv.1, hq.1.1], hv1.le⟩) hv.1
  refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo (em_diff (T := σ) hA) (em_bij hA).injOn (fun _ _ => rfl) (em_cont hA) hx0 ((r.W 0 + 2 * π * v : ℝ) : ℂ) fun θ hθ => ?_
  obtain ⟨w, hw, -, hwv⟩ := h1 θ ⟨hθ.1, hθ.2.le.trans hxθ⟩
  rw [em_val, hwv]
  have h4 : w ≤ v := by
    by_contra! hlt
    have := back_order hA hval hwv (by nlinarith)
    nlinarith [hθ.2]
  rw [le_antisymm h4 (hv2 ▸ hw.1)]

theorem exists_gap (h : Bas r) {a b : ℝ≥0} (hab : a < b) : ∃ u ∈ Ioo a b, r.oneGap u ≠ 0 := by
  by_contra! hn
  have h1 := (force h).ae_mem a.2 b.2
  have h2 : ∀ᵐ u ∂MeasureTheory.volume.restrict (Ioo (a : ℝ) b), False := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h1, MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu hm
    have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ (a.2.trans hm.1.le)
    exact hu.1.ne' (hn u.toNNReal ⟨NNReal.coe_lt_coe.1 (by rw [huc]; exact hm.1), NNReal.coe_lt_coe.1 (by rw [huc]; exact hm.2)⟩)
  rw [MeasureTheory.ae_iff] at h2
  simp only [not_false_eq_true, ofPred_true, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  have : (a : ℝ) < b := NNReal.coe_lt_coe.2 hab
  linarith

/-- **An excursion of the gap begins at the first visit of `1 + q`.** -/
theorem start_gap (h : Bas r) (hR : Rise r) (hq : Rfo r q) {t₁ : ℝ≥0} (hN : Neu r t₁ (1 + q)) : ∃ η > 0, ∀ s : ℝ≥0, t₁ < s → dist s t₁ < η → r.oneGap s ∈ Ioo 0 (2 * π) := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := force h
  obtain ⟨ε, hε, haw⟩ := away hA hN.no_foot
  set δ : ℝ := min ε (min (1 + q) (1 / 4)) with hδ
  have hδ0 : 0 < δ := lt_min hε (lt_min hN.mem.1 (by norm_num))
  have d1 : δ ≤ ε := min_le_left _ _
  have d2 : δ ≤ 1 + q := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₁, hη₁, hc1⟩ := Metric.continuousAt_iff.1 ((cv_cont hA).continuousAt (x := t₁)) δ hδ0
  obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousAt_iff.1 (hF.cont.continuousAt (x := t₁)) (2 * π) (by linarith)
  rw [hN.val] at hc1
  rw [gap_eq_zero h hN] at hc2
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hsd => ?_⟩
  have g2 : r.oneGap s < 2 * π := by
    have := hc2 (hsd.trans_le (min_le_right _ _)); rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans_lt this
  refine ⟨lt_of_le_of_ne (h.rng s).1 fun e => ?_, g2⟩
  -- the first zero after a time with gap `≠ 0`
  obtain ⟨u, hu, hu0⟩ := exists_gap h hs
  have hc : IsClosed {a ∈ Icc u s | r.oneGap a = 0} := isClosed_Icc.inter (isClosed_eq hF.cont continuous_const)
  have hm := hc.csInf_mem ⟨s, ⟨hu.2.le, le_rfl⟩, e.symm⟩ (OrderBot.bddBelow _)
  set s₀ := sInf {a ∈ Icc u s | r.oneGap a = 0}
  have hus : u < s₀ := lt_of_le_of_ne hm.1.1 fun e => hu0 (by rw [e]; exact hm.2)
  have ht₀ : t₁ < s₀ := hu.1.trans hus
  have hne : ∀ a ∈ Ico u s₀, r.oneGap a ≠ 0 := fun a ha e =>
    absurd (csInf_le (OrderBot.bddBelow _) (show a ∈ {a ∈ Icc u s | r.oneGap a = 0} from ⟨⟨ha.1, ha.2.le.trans hm.1.2⟩, e⟩)) (not_le.2 ha.2)
  have hnear : ∀ a, t₁ ≤ a → a ≤ s₀ → dist (cv r a) ((1 + q : ℝ) : ℂ) < δ := fun a h1 h2 => by
    refine hc1 (lt_of_le_of_lt ?_ (hsd.trans_le (min_le_left _ _)))
    have b1 := NNReal.coe_le_coe.2 h1
    have b2 := NNReal.coe_le_coe.2 (h2.trans hm.1.2)
    rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hre : ∀ a, t₁ ≤ a → a ≤ s₀ → |(cv r a).re - (1 + q)| < δ := fun a h1 h2 => by
    have := (Complex.abs_re_le_norm (cv r a - ((1 + q : ℝ) : ℂ))).trans_lt (by rw [← dist_eq_norm]; exact hnear a h1 h2)
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have hfoot : ∀ a ≤ s₀, cv r a ≠ q := fun a ha e => by
    rcases le_total a t₁ with h1 | h1
    · exact hN.no_foot a h1 e
    · have := hre a h1 ha; rw [e, Complex.ofReal_re] at this
      have := (abs_lt.1 this).1; linarith
  have hlift : ∀ a ≤ s₀, cv r a + 1 ≠ cv r s₀ := fun a ha e => by
    rcases le_total a t₁ with h1 | h1
    · have h2 := haw a h1
      have h3 := hnear s₀ ht₀.le le_rfl
      rw [← e, dist_eq_norm] at h3
      rw [dist_eq_norm] at h2
      rw [show cv r a + 1 - ((1 + q : ℝ) : ℂ) = cv r a - q by push_cast; ring] at h3
      linarith
    · have h2 := abs_lt.1 (hre a h1 ha)
      have h3 := abs_lt.1 (hre s₀ ht₀.le le_rfl)
      rw [← e, Complex.add_re, Complex.one_re] at h3
      linarith [h2.1, h3.2]
  -- the tip is on the line
  obtain ⟨θ₀, h0, h1⟩ := lift_real h hm.2 hlift
  have hemc : Tendsto (fun θ : ℝ => em r.W s₀ θ) (𝓝[Ioc 0 θ₀] 0) (𝓝 (radialCoverTip r.W s₀)) := by
    have := ((em_real (t := s₀) hA).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioc 0 θ₀))
    rwa [em_zero'] at this
  have hnb : (𝓝[Ioc (0 : ℝ) θ₀] 0).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT h0.1]; infer_instance
  let S : Set ℂ := {z | z.im = 0 ∧ r.W 0 + 2 * π * (1 + q) ≤ z.re ∧ z.re ≤ r.W 0 + 2 * π}
  have hS : IsClosed S := (isClosed_eq Complex.continuous_im continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const))
  have hmem : radialCoverTip r.W s₀ ∈ S := hS.mem_of_tendsto hemc (by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    obtain ⟨v, hv, e⟩ := h1 θ hθ
    have h2 := not_left h ht₀.le hN.val e (by rw [hm.2]; nlinarith [hθ.1]) (by nlinarith [hθ.2, h0.2]) fun a ha e2 => by
      have := abs_lt.1 (hre a ha.1 ha.2); rw [e2, Complex.ofReal_re] at this
      linarith [this.1, hv.2]
    rw [em_val, e]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; nlinarith, by rw [Complex.ofReal_re]; nlinarith [hv.2]⟩)
  set y₀ : ℝ := (cv r s₀).re with hy₀
  have ecv : radialCoverTip r.W s₀ = r.W 0 + 2 * π * cv r s₀ := tip_cv ..
  have him : (cv r s₀).im = 0 := by
    have := hmem.1
    rw [ecv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hy : cv r s₀ = (y₀ : ℂ) := Complex.ext (by simp [hy₀]) (by simpa using him)
  have h2 := hmem.2
  rw [ecv, hy, show (r.W 0 + 2 * π * y₀ : ℂ) = ((r.W 0 + 2 * π * y₀ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h2
  have h3 : 1 + q ≤ y₀ := by by_contra! hlt; nlinarith [h2.1]
  have h4 : y₀ ≤ 1 := by by_contra! hlt; nlinarith [h2.2]
  have h5 : y₀ = 1 + q := le_antisymm ((hq.2.2 s₀ y₀ hy).2 ⟨hN.mem.1.le.trans h3, h4⟩) h3
  exact no_rise h hR hq hus hne hm.2 (by rw [hy, h5]) hfoot

end IGBlueprint.Lib.N72_7Fin.Kfa
