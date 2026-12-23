import IGBlueprint.Lib.S2_N11_4ProtectedArr
import IGBlueprint.Lib.N13_1FinChr
import IGBlueprint.Lib.N11_4PokSlit

/-!
# Node 11.4: the chart of the rest at the tip and at the base

* `tip_only`: the chart after a simple path in the half plane sends one point only to the tip of the path.
* `beyond_open`: strictly beyond the image of the base the chart is on the open ray.
* `base_cum`: at a point which goes to the base `0` the new word reads nothing, if the old word reads nothing near `0` and the path comes back
  to no point of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin
open InteractingSLE InteractingSLE.MartChar.RealFlow

variable {c : Stage} {t : ℝ≥0}

/-- One point only goes to the tip. -/
theorem tip_only (hc : c ∈ GoodSt) (ht : 0 < t) (hs : Stub (c.segment t)) {p : Sph} (hp : p ∈ closure half)
    (h : segChart (c.segment t) p = (c.segment t).finish) : p = pt 0 := by
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [N11_4Pok.comp_all hs hU] at hch
  obtain ⟨r, hr⟩ := Slit.of_chart hs hch
  exact hr.tip p hp h

/-- Before the image of the base the accumulated weight is `0` (the body of `cum_off_ray`). -/
theorem cum_below {w : Word} (hord : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (s : Side) {u : ℝ} (hu : u ∈ s.ray)
    (hn : ¬ (rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t - s.sign * c.toDrive.realDriver t ≤ s.sign * u)) :
    (c.reword w t).cum s |u| = 0 := by
  refine cum_none fun a ha => ?_
  have hW := realDriver_cont hc.2.2.1.1
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR'⟩ := N11_4GateGeom.force_all hc hm t
  have habs : |u| = s.sign * u := by
    have h9 : 0 < s.sign * u := hu
    cases s
    · have e : Side.left.sign = -1 := rfl
      rw [e, neg_one_mul] at h9 ⊢
      exact abs_of_neg (by linarith)
    · have e : Side.right.sign = 1 := rfl
      rw [e, one_mul] at h9 ⊢
      exact abs_of_pos h9
  rw [habs]
  refine (not_le.1 hn).trans_le ?_
  cases s
  · have e : Side.left.sign = -1 := rfl
    simp only [e, neg_one_mul]
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
    have hai : a.1 = (c.reword w t).xL i := by rw [← hi]; rfl
    have h1' := rightImg_mono_index (w := fun r => -c.toDrive.realDriver r) hW.neg ht0
      (show (0 : ℝ) ≤ -w.xL (Fin.cast N15_1M.length_left_rw i) from neg_nonneg.2 (hord.2.1 _))
    have hle := le_rightImg (w := fun r => -c.toDrive.realDriver r) hW.neg 0 ht0
    have h2 : a.1 = -rightImg (fun r => -c.toDrive.realDriver r)
        (-w.xL (Fin.cast N15_1M.length_left_rw i)) t - c.W t := by
      rw [hai]
      refine (N15_1M.xL_rw i).trans ?_
      rw [hL]
    rw [h2, ← hWt, abs_of_nonpos (by linarith)]
    linarith
  · have e : Side.right.sign = 1 := rfl
    simp only [e, one_mul]
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
    have haj : a.1 = (c.reword w t).xR j := by rw [← hj]; rfl
    have h1' := rightImg_mono_index (w := c.toDrive.realDriver) hW ht0
      (show (0 : ℝ) ≤ w.xR (Fin.cast N15_1M.length_right_rw j) from hord.2.2.2 _)
    have hle := le_rightImg (w := c.toDrive.realDriver) hW 0 ht0
    have h2 : a.1 = rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t - c.W t := by
      rw [haj]
      refine (N15_1M.xR_rw j).trans ?_
      rw [hR']
    rw [h2, ← hWt, abs_of_nonneg (by linarith)]
    linarith

theorem sign_sq' (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- Strictly beyond the image of the base (the step `key` of `bank_beyond`). -/
theorem beyond_open (hc : c ∈ GoodSt) (ht : 0 < t) (s : Side) (v : ℝ)
    (hv : rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t - s.sign * c.toDrive.realDriver t < s.sign * v) :
    ∃ x : ℝ, x ∈ s.ray ∧ segChart (c.segment t) (realPt v) = realPt x := by
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht0 := NNReal.coe_nonneg t
  have hsq := sign_sq' s
  obtain ⟨x, hx, hal, he⟩ := N11_4GateGeom.exists_alive_eq
    (V := fun r => s.sign * c.toDrive.realDriver r) (continuous_const.mul hW)
    (by simp [hW0]) ht0 (g := s.sign * v + s.sign * c.toDrive.realDriver t) (by linarith)
  obtain ⟨u, hu, hut⟩ := InteractingSLE.Restart.FCAux79.exists_isForwardSol_of_alive
    (w := fun r => s.sign * c.toDrive.realDriver r) (continuous_const.mul hW) (by simp [hW0]) ht0 hal
  have hut' : u t = ((s.sign * v : ℝ) : ℂ) := by
    rw [hut, he]
    congr 1
    ring
  refine ⟨s.sign * x, ?_, N11_4GateGeom.chart_of_sol hc ht (y := s.sign * x) (u := fun r => (s.sign : ℂ) * u r) ?_ ?_⟩
  · show 0 < s.sign * (s.sign * x)
    rw [← mul_assoc, hsq, one_mul]
    exact hx
  · cases s
    · have h9 := InteractingSLE.Certify2426.isForwardSol_neg hu
      simpa [Side.sign, Side.select, neg_mul, one_mul] using h9
    · simpa [Side.sign, Side.select] using hu
  · show (s.sign : ℂ) * u t = v
    rw [hut']
    push_cast
    rw [← mul_assoc, ← Complex.ofReal_mul, hsq, Complex.ofReal_one, one_mul]

/-- The accumulated weight is constant to the right of each point for a while. -/
theorem cum_right (w : Word) (s : Side) (r₀ : ℝ) : ∀ᶠ r in 𝓝[>] r₀, w.cum s r = w.cum s r₀ := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝[>] r₀, (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ r₀) := by
    intro i
    rcases le_or_gt |((w.atSide s).get i).1| r₀ with h | h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hr)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with r hr
      exact ⟨fun k => absurd hr (not_lt.2 k), fun k => absurd h (not_lt.2 k)⟩
  filter_upwards [eventually_all.2 h] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl

/-- **At the base the new word reads nothing.** -/
theorem base_cum {w : Word} (hord : w.ordered) (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (ht : 0 < t) (s : Side) {u : ℝ}
    (hu : u ∈ s.ray) (hp : segChart (c.segment t) (realPt u) = pt 0)
    (hno : ∀ x ∈ s.ray, realPt x ∉ (c.segment t).trace)
    (hz : ∃ δ > 0, ∀ x ∈ s.ray, |x| < δ → w.cum s |x| = 0) : (c.reword w t).cum s |u| = 0 := by
  by_cases hn : rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t - s.sign * c.toDrive.realDriver t ≤ s.sign * u
  swap
  · exact cum_below hord hc hm s hu hn
  obtain ⟨δ, hδ, hz⟩ := hz
  have hsq := sign_sq' s
  have hu' : 0 < s.sign * u := hu
  have abs_ray : ∀ v : ℝ, 0 < s.sign * v → |v| = s.sign * v := by
    intro v h9
    cases s
    · have e : Side.left.sign = -1 := rfl
      rw [e, neg_one_mul] at h9 ⊢
      exact abs_of_neg (by linarith)
    · have e : Side.right.sign = 1 := rfl
      rw [e, one_mul] at h9 ⊢
      exact abs_of_pos h9
  -- points a little beyond `u`
  let v : ℝ → ℝ := fun r => s.sign * r
  have hv : ∀ r, s.sign * v r = r := fun r => by
    show s.sign * (s.sign * r) = r
    rw [← mul_assoc, hsq, one_mul]
  have hvu : v |u| = u := by
    show s.sign * |u| = u
    rw [abs_ray u hu', ← mul_assoc, hsq, one_mul]
  have hcont : Continuous fun r : ℝ => ‖bext c t (v r)‖ :=
    ((continuous_bext hc).comp (continuous_const.mul continuous_id)).norm
  have h0 : ‖bext c t (v |u|)‖ < δ := by
    rw [seg_real hc ht u] at hp
    rw [hvu, OnePoint.coe_injective hp, norm_zero]
    exact hδ
  have hev : ∀ᶠ r in 𝓝[>] |u|, ‖bext c t (v r)‖ < δ :=
    nhdsWithin_le_nhds ((hcont.tendsto _).eventually (gt_mem_nhds h0))
  obtain ⟨r, h1, h2, h3⟩ := ((cum_right (c.reword w t) s |u|).and (hev.and self_mem_nhdsWithin)).exists
  have h3' : |u| < r := h3
  have hr0 : 0 < r := (abs_nonneg u).trans_lt h3'
  have hvr : |v r| = r := by rw [abs_ray _ (by rw [hv]; exact hr0), hv]
  obtain ⟨x, hx, ex⟩ := beyond_open hc ht s (v r) (by
    rw [hv]
    rw [abs_ray u hu'] at h3'
    exact hn.trans_lt h3')
  obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hord hc hm ht s (v := v r) (by rw [hv]; exact hr0)
    (by rw [ex]; exact hno x hx)
  rw [hvr, h1] at ec
  rw [ec]
  refine hz x₀ hx₀ ?_
  rw [seg_real hc ht] at e
  have e2 : bext c t (v r) = (x₀ : ℂ) := OnePoint.coe_injective e
  rw [e2, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2

end IGBlueprint.Lib.N11_4Rok

end
