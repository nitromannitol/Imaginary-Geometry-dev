import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N65_1FinArmEvt
import IGBlueprint.Lib.N72_4FinPrbJoi

/-!
# Node 72.4, part 1 of `Merge` (`FlatStep`): the flat word and one line

The word `adjacent h (-2-h)` has the constant height `fh k h` (`cw_eq`). `lw_law`: the line of its field from a real point has the same law. `ae_flatL`: the
path of a sample is simple, goes to infinity, and returns to the real line at once after a landing on the left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg.Fla

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N65_1Fin.ArmS (cw cw_flat cw_legal cw_cum lw Flat)
open IGBlueprint.Lib.N62_6Fin (Rgt Right ae_right ae_clear)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k h : ℝ}

/-- The flat word. -/
abbrev fw (h : ℝ) : Word := .adjacent h (-2-h)

theorem cw_eq (hk : 0 < k) (h : ℝ) : cw k (fh k h) = fw h := by
  have hl := (N4_3.lam_pos hk).ne'
  unfold cw fh fw
  congr 1 <;> field_simp <;> ring

theorem fw_flat (hk : 0 < k) {y : ℝ} (hy : y ≠ 0) : y ∉ (fw h).marks ∧ (fw h).heights k y = fh k h := by
  rw [← cw_eq hk h]; exact cw_flat hk hy

theorem fw_legal (h1 : -2 < h) (h2 : h < 0) : (fw h).legal := N7_1.legal_adj h1 (by linarith)

/-- The flat part around a real point which is not the root. -/
theorem fw_Flat (hk : 0 < k) {y : ℝ} (hy : y ≠ 0) : N65_1Fin.ArmS.Flat k (fw h) y |y| (fh k h) := by
  refine ⟨abs_pos.2 hy, fun x hx => fw_flat hk fun h0 => ?_⟩
  rw [h0, zero_sub, abs_neg] at hx; exact lt_irrefl _ hx

theorem ne_punct (p : ℝ) : ∀ᶠ z in 𝓝[≠] p, z ≠ 0 := by
  by_cases h : p = 0
  · subst h; exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

/-- **The line from a real point has the law of the flat word.** -/
theorem lw_law (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) (y : ℝ) : (lw k (fw h) y).ready ∧ paired k (lw k (fw h) y) = paired k (fw h) := by
  have hl := N4_3.lam_pos hk.1
  have hb := N7_1H.stepsOf_valid k (fw h)
  have hc : ∀ s r, 0 ≤ r → (lw k (fw h) y).cum s r = (fw h).cum s r := fun s r hr => by
    have e1 := N5_2Fin.cum_out hk.1 hb y 0 s hr
    have e2 : ∀ᶠ z in 𝓝[≠] (s.sign * r + y), (N7_1H.stepsOf k (fw h)).value z = fh k h := by
      filter_upwards [ne_punct _] with z hz using (fw_flat hk.1 hz).2
    have e3 : N5_2Fin.outL (N7_1H.stepsOf k (fw h)).value s (s.sign * r + y) = fh k h := by
      cases s
      · exact N5_2Fin.limL_eq (e2.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz))
      · exact N5_2Fin.limR_eq (e2.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz))
    rw [e3, zero_mul, add_zero] at e1
    rw [← cw_eq hk.1 h, cw_cum s hr]
    have e4 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    have e5 : lam k * (1 + (lw k (fw h) y).cum s r) = s.sign * fh k h := by rw [← e1, ← mul_assoc, ← mul_assoc, e4, one_mul]; rfl
    rw [← cw_eq hk.1 h] at e5
    field_simp
    linarith
  have hleg : (lw k (fw h) y).legal := ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by rw [hc s r hr]; exact (fw_legal h1 h2).2 s r hr⟩
  exact ⟨N5_2.ready_of_legal hleg, N27_4Fin.paired_eq_of_cum ⟨hk.1, hk.2.le⟩ hleg (fw_legal h1 h2) hc⟩

/-- A sample path of the flat word ends at infinity. -/
theorem goes_end (hk : 0 < k) {c : Curve} (hc : N62_8Fin.Goes (fw h) c) : c.run 1 = pole := by
  rcases hc.far with h1 | h1
  · exact h1
  · obtain ⟨q, hq⟩ := exists_rat_gt ‖value c.finish‖
    refine absurd (h1 q fun s y hy _ => ?_) (not_le.2 hq)
    by_contra h0
    exact (fw_flat (h := h) hk h0).1 (N6_3Fin.sites_marks hy)

/-- **The path of a sample as a line from each real point.** -/
theorem flatL_of {c : Curve} (hg : Good c) (hr : Rgt c fun y => y ≠ 0) (z : ℝ) : FlatL z (c.map (translate (z : ℂ))) := by
  have hcl : c.trace ⊆ closure half := by
    rintro _ ⟨t, -, rfl⟩; exact N5_3Fin.run_mem_half hg t
  have hFc : Continuous (translate (z : ℂ)) := N5_2.continuous_translate _
  have hFi : Function.Injective (translate (z : ℂ)) := N5_2L.translate_injective _
  obtain ⟨φ, h1, h2, h3, -⟩ := Prb.clk_map hg.1 hFc hFi
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : c.run 0 = pt 0 := hg.2.1
  have e1 : c.run 1 = pole := hg.2.2.1
  refine ⟨Prb.map_simple hg.1 hFc hFi, ?_, ?_, ?_, fun r hr' y hy he hex η hη => ?_⟩
  · rw [N30_2Trace.trace_map _ hFc]
    exact (image_mono hcl).trans (image_subset_iff.2 (N5_2L.translate_closure (Complex.ofReal_im z)))
  · have := h3 0 i0
    rw [h2.zero, e0] at this
    rw [this]; show pt (0 + (z:ℂ)) = _; rw [zero_add]; rfl
  · have := h3 1 i1
    rw [h2.one, e1] at this
    rw [this]; rfl
  · obtain ⟨s, hs, rfl⟩ := h2.surj (Ioo_subset_Icc_self hr')
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by rw [← e, h2.zero] at hr'; exact lt_irrefl _ hr'.1
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => by rw [e, h2.one] at hr'; exact lt_irrefl _ hr'.2
    rw [h3 s hs] at he
    have hcs : c.run s = realPt (y - z) := Prb.tr_real he
    obtain ⟨a, ha, hah⟩ := hex
    obtain ⟨a', ha', rfl⟩ := h2.surj ⟨ha.1, ha.2.le.trans (h2.maps hs).2⟩
    have haa : a' < s := (h1.lt_iff_lt ha' hs).1 ha.2
    -- a time near `s`
    obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ t ∈ Icc (0:ℝ) 1, |t - s| < δ → |φ t - φ s| < η := by
      obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 h2.cont s hs η hη
      exact ⟨δ, hδ, fun t ht h' => h t ht h'⟩
    obtain ⟨t, ht, htc⟩ := hr .left s (y - z) ⟨hs0, hs1⟩ hcs (by show 0 < (-1:ℝ) * (y - z); linarith) (by show y - z ≠ 0; linarith)
      ⟨a', haa, fun q hq w e => N7_3Fin.realPt_not_half w (by
        have hqI : q ∈ Icc (0:ℝ) 1 := ⟨ha'.1.trans hq.1.le, hq.2.le.trans hs.2⟩
        have h4 := hah (φ q) ⟨h1 ha' hqI hq.1, h1 hqI hs hq.2⟩
        rw [h3 q hqI] at h4
        rw [← e]; exact Prb.tr_half h4)⟩ (min δ (1 - s)) (lt_min hδ (by linarith))
    have htI : t ∈ Icc (0:ℝ) 1 := htc.1
    have ht1 : t < 1 := by linarith [ht.2, min_le_right δ (1 - s)]
    have hst := h1 hs htI ht.1
    have hsc : s ∈ N5_3Fin.contacts .left c := ⟨hs, by
      show c.run s ∈ N5_3Fin.shore .left
      rw [hcs]; exact subset_closure ⟨y - z, by show 0 < (-1:ℝ) * (y - z); linarith, rfl⟩⟩
    have hhe := N5_3Fin.contact_order hg hsc htc ht.1
    rcases N5_3Fin.shore_cases htc.2 with e | ⟨x, hx, e⟩
    · exact absurd (hg.1 htI i1 (e.trans e1.symm)) ht1.ne
    have hx' : x ≤ 0 := by have h4 : 0 ≤ (-1:ℝ) * x := hx; linarith
    have hxy : |y - z| < |x| := by
      by_contra hcon
      have h4 : N3_2.heightOf (c.run s) < N3_2.heightOf (c.run t) := hhe
      rw [hcs, e] at h4
      rcases (not_lt.1 hcon).lt_or_eq with h5 | h5
      · exact lt_asymm h4 (N5_3Fin.height_abs h5)
      · rw [N3_2.height_real, N3_2.height_real, ← sq_abs (y - z), ← sq_abs x, h5] at h4; exact lt_irrefl _ h4
    rw [abs_of_neg (by linarith), abs_of_nonpos hx'] at hxy
    refine ⟨φ t, ⟨hst, ?_⟩, x + z, by linarith, ?_⟩
    · have h4 := (abs_lt.1 (hnear t htI (by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2, min_le_left δ (1 - s)]⟩))).2
      linarith
    · rw [h3 t htI, e]; exact N5_2Fin.translate_realPt z x

/-- **Part `line` of `FlatOk`.** -/
theorem ae_flatL (hk : flowing k) (h1 : -2 < h) (h2 : h < 0) :
    ∀ᵐ u ∂paired k (fw h), u.1.run 1 = pole ∧ ∀ z : ℝ, FlatL z (u.1.map (translate (z : ℂ))) := by
  have hw := fw_legal h1 h2
  filter_upwards [ae_right hk hw, ae_clear hk hw] with p a1 a2
  refine ⟨a1.1.2.2.1, flatL_of a1.1 fun τ s y hs hsy hy hm hl => ?_⟩
  have hm' : y ∉ (fw h).marks := (fw_flat hk.1 hm).1
  by_cases hc : (fw h).cum τ |y| < avoid k
  · exact a1.2 τ s y hs hsy hy hm' hc hl
  · exact absurd ⟨s, ⟨hs.1.le, hs.2.le⟩, hsy⟩ (a2 τ y hy hm' (not_lt.1 hc))

end IGBlueprint.Lib.N72_4Fin.Mg.Fla
