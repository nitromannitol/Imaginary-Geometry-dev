import IGBlueprint.Lib.N72_7FinKfaLin
import IGBlueprint.Lib.N72_7FinKfl

/-!
# Node 72.7, `FlankA`: the excursion of the gap after the first visit of `1 + q`

`mark_step`: while the gap is inside `(0, 2π)`, the backward flow of the mark is the mark. `lift_real`: at gap `0` the accesses just right of the driver are on the line, if the tip is not at a copy
of the past. `not_left`: such an access has no value to the left of a point visited before.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuous_coverTip gap_mono_right continuousOn_coverStep)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order)
open IGBlueprint.Lib.N64_7Fin (label_right back_track step_self)
open IGBlueprint.Lib.N72_7Fin.Flk (tip_cv em_val em_zero')
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {t u c : ℝ≥0} {y z v : ℝ}

/-- The mark moves by the flow. -/
theorem mark_char (h : Bas r) {a : ℝ≥0} (hin : ∀ s ∈ Icc u (u + a), r.oneGap s ∈ Ioo 0 (2 * π)) :
    IsChar (shiftW r.W u) 0 a fun v => r.W (u + v.toNNReal) + r.oneGap (u + v.toNNReal) := by
  have hF := force h
  have hGc : Continuous fun v : ℝ≥0 => r.oneGap (u + v) := hF.cont.comp (continuous_const.add continuous_id)
  have hG : ∀ v ∈ Icc (0 : ℝ) a, r.oneGap (u + v.toNNReal) ∈ Ioo 0 (2 * π) := fun v hv =>
    hin _ ⟨le_self_add, add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hv.2) u⟩
  have h1 := N20_2.hasDerivWithinAt_cotInt hGc a.2 hG
  have h2 : ∀ v ∈ Icc (0 : ℝ) a, r.W (u + v.toNNReal) + r.oneGap (u + v.toNNReal) = r.W u + r.oneGap u + cotInt (fun v : ℝ≥0 => r.oneGap (u + v)) v.toNNReal := fun v hv => by
    have h3 := N35_2Fin.cotInt_sub hF.cont hF.coll (s := u) (t := u + v.toNNReal)
    have h4 : cotInt (fun v : ℝ≥0 => r.oneGap (u + v)) v.toNNReal = ∫ w in (u : ℝ)..(u + v.toNNReal : ℝ≥0), Real.cot (r.oneGap w.toNNReal / 2) := by
      have h5 := intervalIntegral.integral_comp_add_left (a := 0) (b := v) (fun w : ℝ => Real.cot (r.oneGap w.toNNReal / 2)) (u : ℝ)
      rw [add_zero] at h5
      rw [NNReal.coe_add, Real.coe_toNNReal _ hv.1, ← h5]
      unfold cotInt
      rw [Real.coe_toNNReal _ hv.1]
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hv.1] at hw
      simp only
      rw [RadSew.toNNReal_add hw.1]
    have h6 := hF.eqn (u + v.toNNReal)
    have h7 := hF.eqn u
    rw [h4, ← h3]; linarith
  intro v hv
  refine ⟨?_, ?_⟩
  · have h3 := ((h1 v hv).const_add (r.W u + r.oneGap u)).congr_of_mem h2 hv
    refine h3.congr_deriv ?_
    show _ = Real.cot ((r.W (u + v.toNNReal) + r.oneGap (u + v.toNNReal) - r.W (u + v.toNNReal)) / 2)
    rw [add_sub_cancel_left]
  · show r.W (u + v.toNNReal) + r.oneGap (u + v.toNNReal) - r.W (u + v.toNNReal) ∈ _
    rw [add_sub_cancel_left]; exact hG v hv

/-- **The backward flow of the mark is the mark**, while the gap is inside `(0, 2π)`. -/
theorem mark_step (h : Bas r) (huc : u ≤ c) (hin : ∀ s ∈ Icc u c, r.oneGap s ∈ Ioo 0 (2 * π)) :
    coverStep r.W u c ((r.W c + r.oneGap c : ℝ) : ℂ) = ((r.W u + r.oneGap u : ℝ) : ℂ) := by
  have hA := h.gen
  have hF := force h
  have hint : ∀ s ∈ Icc u c, ∃ n : ℤ, coverStep r.W s c ((r.W c + r.oneGap c : ℝ) : ℂ) = ((r.W s + r.oneGap s : ℝ) : ℂ) + 2 * π * n := fun s hs => by
    have h1 := mark_char h (u := s) (a := c - s) (by rw [add_tsub_cancel_of_le hs.2]; exact fun w hw => hin w ⟨hs.1.trans hw.1, hw.2⟩)
    have hWc : Continuous (shiftW r.W s) := hA.cont.comp (continuous_const.add continuous_id)
    have h2 := h1.inv_eq hWc (hA.gen s (c - s))
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, add_zero, add_tsub_cancel_of_le hs.2] at h2
    have h3 := (radialCoverInv_spec hWc (hA.gen s (c - s))).2.2.2.2.2.1 ((r.W c + r.oneGap c : ℝ) : ℂ) (by simp)
    rw [← N23_1Fin.cis_eq_exp, h2, N23_1Fin.cis_eq_exp] at h3
    exact N23_1.deck_eq_of_cover_exp_eq h3
  let g : ℝ≥0 → ℝ := fun s => ((coverStep r.W s c ((r.W c + r.oneGap c : ℝ) : ℂ)).re - (r.W s + r.oneGap s)) / (2 * π)
  have hgc : ContinuousOn g (Icc u c) := ((Complex.continuous_re.comp_continuousOn ((continuousOn_coverStep hA c (by simp)).mono fun s hs => hs.2)).sub
    (hA.cont.add hF.cont).continuousOn).div_const _
  have hgn : ∀ s ∈ Icc u c, ∃ n : ℤ, g s = n := fun s hs => by
    obtain ⟨n, hn⟩ := hint s hs
    refine ⟨n, ?_⟩
    have hp := Real.pi_pos
    show (_ : ℝ) / _ = _
    rw [hn, show (((r.W s + r.oneGap s : ℝ) : ℂ) + 2 * π * n) = ((r.W s + r.oneGap s + 2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    field_simp; ring
  have hg0 : g c = 0 := by show (_ : ℝ) / _ = _; rw [step_self hA]; simp
  obtain ⟨n, hn⟩ := hint u ⟨le_rfl, huc⟩
  have hgu : g u = n := by
    have hp := Real.pi_pos
    show (_ : ℝ) / _ = _
    rw [hn, show (((r.W u + r.oneGap u : ℝ) : ℂ) + 2 * π * n) = ((r.W u + r.oneGap u + 2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    field_simp; ring
  have half : ∀ m : ℤ, (m : ℝ) ≠ 1 / 2 ∧ (m : ℝ) ≠ -(1 / 2) := fun m => by
    constructor <;> intro e
    · have : (2 * m : ℤ) = 1 := by have : (2 * m : ℝ) = 1 := by rw [e]; norm_num
                                   exact_mod_cast this
      omega
    · have : (2 * m : ℤ) = -1 := by have : (2 * m : ℝ) = -1 := by rw [e]; norm_num
                                    exact_mod_cast this
      omega
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value ⟨le_rfl, huc⟩ ⟨huc, le_rfl⟩ hgc (show -(1 / 2 : ℝ) ∈ Icc _ _ from ⟨by rw [hgu]; linarith, by rw [hg0]; norm_num⟩)
      obtain ⟨m, hm⟩ := hgn s hs
      exact (half m).2 (hm.symm.trans e)
    · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value ⟨huc, le_rfl⟩ ⟨le_rfl, huc⟩ hgc (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by rw [hg0]; norm_num, by rw [hgu]; linarith⟩)
      obtain ⟨m, hm⟩ := hgn s hs
      exact (half m).1 (hm.symm.trans e)
  rw [hn, hn0]; simp

/-- **The value at the mark during an excursion** is the point where it began. -/
theorem mark_val (h : Bas r) (hy : cv r t = y) (hg : r.oneGap t = 0) (htc : t < c) (hin : ∀ s ∈ Ioc t c, r.oneGap s ∈ Ioo 0 (2 * π)) :
    radialCoverInv r.W c ((r.W c + r.oneGap c : ℝ) : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := by
  have hA := h.gen
  have hF := force h
  have h1 : coverStep r.W t c ((r.W c + r.oneGap c : ℝ) : ℂ) = (r.W t : ℂ) := by
    have hne : (𝓝[Ioc t c] t).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT htc]; exact nhdsGT_neBot_of_exists_gt ⟨c, htc⟩
    have h2 := ((continuousOn_coverStep hA c (z := ((r.W c + r.oneGap c : ℝ) : ℂ)) (by simp)) t htc.le).mono_left (nhdsWithin_mono t (show Ioc t c ⊆ Iic c from fun s hs => hs.2))
    have h3 : Tendsto (fun s => ((r.W s + r.oneGap s : ℝ) : ℂ)) (𝓝[Ioc t c] t) (𝓝 ((r.W t + r.oneGap t : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (hA.cont.add hF.cont)).tendsto t).mono_left nhdsWithin_le_nhds
    have h4 := tendsto_nhds_unique h2 (h3.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs using (mark_step h hs.2 fun w hw => hin w ⟨hs.1.trans_le hw.1, hw.2⟩).symm))
    rw [hg, add_zero] at h4; exact h4
  rw [N23_1Fin.coverInv_step hA htc.le (by simp), h1, tip_val hA hy]

/-- **At gap `0` the accesses just to the right of the driver are on the line `(0, 1)`**, if the tip is no copy `+ 1` of a point of the past. -/
theorem lift_real (h : Bas r) (hg : r.oneGap t = 0) (hno : ∀ u ≤ t, cv r u + 1 ≠ cv r t) :
    ∃ θ₀ ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioc 0 θ₀, ∃ v ∈ Ioo (0 : ℝ) 1, radialCoverInv r.W t ((r.W t + 2 * π * θ : ℝ) : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hc : IsClosed ((fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t)) :=
    ((isCompact_Icc.image (continuous_coverTip hA)).image (by fun_prop)).isClosed
  have h0 : N72_3Fin.Lap.em r.W t ((0 : ℝ) : ℂ) ∉ (fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t) := by
    rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    rw [em_zero'] at e
    have e : radialCoverTip r.W u + 2 * π = radialCoverTip r.W t := e
    rw [tip_cv, tip_cv] at e
    exact hno u hu.2 (mul_left_cancel₀ tpi_ne (by linear_combination e))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ((em_real (t := t) hA).continuousAt.eventually (hc.isOpen_compl.mem_nhds h0))
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun θ hθ => ?_⟩
  have hθ1 : θ ≤ 1 / 2 := hθ.2.trans (min_le_right _ _)
  have b1 := hb (y := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]; linarith [hθ.2.trans (min_le_left _ _)])
  rw [em_val] at b1
  rcases label_right hA (force h) (t := t) (y := r.W t + 2 * π * θ) (by rw [hg]; nlinarith [hθ.1]) (by nlinarith) with ⟨u, hu, e⟩ | ⟨x, x1, x2, e⟩
  · exact (b1 ⟨_, ⟨u, ⟨bot_le, hu⟩, rfl⟩, e.symm⟩).elim
  · rw [gap_zero h, add_zero] at x1
    have hx : r.W 0 + 2 * π * ((x - r.W 0) / (2 * π)) = x := by field_simp; ring
    exact ⟨(x - r.W 0) / (2 * π), ⟨div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩, by rw [hx, e]⟩

/-- **An access beyond the mark has no value to the left of a point `y` visited before.** -/
theorem not_left (h : Bas r) {t₁ : ℝ≥0} (ht : t₁ ≤ t) (hy : cv r t₁ = y) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ))
    (h1 : r.W t + r.oneGap t < z) (h2 : z < r.W t + 2 * π) (hno : ∀ u ∈ Icc t₁ t, cv r u ≠ ((v - 1 : ℝ) : ℂ)) : y ≤ v := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := force h
  have hsub : ∀ a ∈ Icc (0 : ℝ) (t - t₁), (t₁ : ℝ) + a ∈ Icc (0 : ℝ) t := fun a ha => ⟨add_nonneg t₁.2 ha.1, by linarith [ha.2]⟩
  have hsc : ContinuousOn (fun a : ℝ => (t₁ : ℝ) + a) (Icc (0 : ℝ) (t - t₁)) := by fun_prop
  have hbc := (bk_cont hA (t := t) (z := z) le_rfl).comp hsc hsub
  have hgc : ContinuousOn (fun a : ℝ => r.oneGap ((t₁ : ℝ) + a).toNNReal) (Icc (0 : ℝ) (t - t₁)) := ((cont_real hF.cont).comp (by fun_prop : Continuous fun a : ℝ => (t₁ : ℝ) + a)).continuousOn
  have e0 : (t₁ : ℝ) + (t - t₁) = t := by ring
  obtain ⟨a, ha, -, a2, a3⟩ := back_track (t := (t : ℝ) - t₁) (by have := NNReal.coe_le_coe.2 ht; linarith) (J := fun _ => 0)
    (D := fun a => bk r t z (t₁ + a) - r.W ((t₁ : ℝ) + a).toNNReal - r.oneGap ((t₁ : ℝ) + a).toNNReal)
    (N := fun a => 2 * π - (bk r t z (t₁ + a) - r.W ((t₁ : ℝ) + a).toNNReal)) continuousOn_const (hbc.sub hgc) (continuousOn_const.sub hbc) rfl
    (by simp only [e0, bk_self hA, Real.toNNReal_coe]; linarith) (by simp only [e0, bk_self hA, Real.toNNReal_coe]; linarith)
    (fun a ha g => by
      simp only [e0]
      refine gap_mono_right hA hF t z (hsub a ha).1 (hsub a ha).2 le_rfl (fun u hu => ?_) fun u hu => ?_
      · rw [(bk_real hA hv (Real.toNNReal_le_iff_le_coe.2 hu.2)).1]; simp
      · have := g (u - t₁) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp only [add_sub_cancel] at this
        exact ⟨by have := this.2.1; unfold bk at this; linarith, by have := this.2.2; unfold bk at this; linarith⟩)
    fun a ha _ _ _ => Eventually.of_forall fun _ => rfl
  have hs := hsub a ha
  have hsc' : (((t₁ : ℝ) + a).toNNReal : ℝ) = t₁ + a := Real.coe_toNNReal _ hs.1
  have hst : ((t₁ : ℝ) + a).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
  rcases a3 with a3 | ⟨rfl, -⟩
  · have h3 := bk_hit hA hv hst (n := 1) (by rw [hsc']; push_cast; linarith)
    exact (hno _ ⟨NNReal.coe_le_coe.1 (by rw [hsc']; linarith [ha.1]), hst⟩ (by rw [h3]; push_cast; ring)).elim
  · rw [add_zero, Real.toNNReal_coe] at a2
    by_contra! hlt
    have h3 := back_order hA (bk_real hA hv ht).2 (tip_val hA hy) (by nlinarith)
    linarith [(h.rng t₁).1]

end IGBlueprint.Lib.N72_7Fin.Kfa
