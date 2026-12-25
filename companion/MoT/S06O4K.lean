import MoT.S06O4J

/-!
# 6.O4, part K: the covariance with tests of the exterior tends to zero
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd rightStrip mixKer)
open S03F1 (potT Ker pair)
open S06O2 (LogB MeanOK pt2 dep dep_pos)
open Lib.N21_2Fin (IsPush exists_push)

variable {D : Anc6.Frame} {F : ℂ → ℂ} {U V : ℂ}

/-- Sweeping of a function which is even and harmonic up to a function `a`. -/
theorem pot_sweep (φ : Test rightStrip) {u a : ℂ → ℝ} (hr : Reflects fun z => u z + a z) (he : EdgeOK fun z => u z + a z)
    (ha : LogB a) : IntegrableOn (fun y => u (pt2 0 y) * swept φ y) (Ioo 0 π) ∧
      ∫ z, u z * φ z = (∫ y in Ioo 0 π, u (pt2 0 y) * swept φ y) + corA a φ := by
  obtain ⟨Ca, hCa⟩ := ha.meanOK
  have h1 := sweep hr he φ
  have ia := cut_mul φ hCa.edge.int_cut
  have i1 := cut_mul φ he.int_cut
  have iu : IntegrableOn (fun y => u (pt2 0 y) * swept φ y) (Ioo 0 π) :=
    (i1.sub ia).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have j1 : Integrable fun z => (u z + a z) * φ z := by
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
      (((hr.cont.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport.isCompact)
    exact subset_tsupport _ (right_ne_zero_of_mul (a := u z + a z) hz)
  have ja := int_mul_test hCa.cont φ
  have ju : Integrable fun z => u z * φ z :=
    (j1.sub ja).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have e1 : ∫ z, (u z + a z) * φ z = (∫ z, u z * φ z) + ∫ z, a z * φ z := by
    rw [← integral_add ju ja]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have e2 : ∫ y in Ioo 0 π, (u (pt2 0 y) + a (pt2 0 y)) * swept φ y =
      (∫ y in Ioo 0 π, u (pt2 0 y) * swept φ y) + ∫ y in Ioo 0 π, a (pt2 0 y) * swept φ y := by
    rw [← integral_add iu ia]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [e1, e2] at h1
  exact ⟨iu, by unfold corA; linarith⟩

theorem cut_closure (h : Conf F quantumStrip D.win) {z : ℂ} (hz : z ∈ stripArea) (h0 : 0 ≤ z.re) :
    F z ∈ closure (F '' points rightStrip) := by
  have h1 : ContinuousAt F z := (h.diff.differentiableAt (quantumStrip.isOpen.mem_nhds (st.2 hz))).continuousAt
  have h2 : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + (t : ℂ) := by fun_prop
    have := this.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (h1.tendsto.comp h2) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨z + t, right_iff.2 ⟨?_, ?_⟩, rfl⟩
  · have h3 : 0 < z.im ∧ z.im < π := hz
    simpa using h3
  · have : (0 : ℝ) < t := ht
    simp; linarith

/-- **The covariance of the tests `tst φ j` with a test of mass zero in the exterior tends to zero.** -/
theorem cross_lim (h : FreeEnd D F U V) (φ : Test rightStrip) (ρ : Test D.win) (h0 : ∫ w, ρ w = 0)
    (hs : Disjoint (tsupport (ρ : ℂ → ℝ)) (closure (F '' points rightStrip))) :
    Tendsto (fun j => ∫ z, potT D.ker ρ (F z) * tst φ j z) D3 (𝓝 0) := by
  have hF := h.conf
  have hA := adj_ok h
  obtain ⟨Cm, hCm⟩ := (logB_pot hF ρ).meanOK
  have hK := ρ.hasCompactSupport.isCompact
  obtain ⟨r, hr, hd⟩ : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ tsupport (ρ : ℂ → ℝ), ∀ x ∈ closure (F '' points rightStrip), r ≤ ‖x - w‖ := by
    obtain ⟨r, hr, h1⟩ := hs.exists_thickenings hK isClosed_closure
    refine ⟨r, hr, fun w hw x hx => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have h2 : x ∈ Metric.thickening r (tsupport (ρ : ℂ → ℝ)) :=
      Metric.mem_thickening_iff.2 ⟨w, hw, by rwa [dist_eq_norm]⟩
    exact Set.disjoint_left.1 h1 h2 (Metric.self_subset_thickening hr _ hx)
  obtain ⟨C, hC, hb⟩ := ker_bd D hK ρ.tsupport_subset hr
  obtain ⟨k, hk, hg⟩ := grow hF
  obtain ⟨B, hB, hsb, -⟩ := swept_bdd φ
  -- each second point
  have key : ∀ w ∈ tsupport (ρ : ℂ → ℝ), ∫ z, D.ker (F z) w * φ z =
      (∫ y in Ioo 0 π, D.ker (F (pt2 0 y)) w * swept φ y) + corA (fun z => adj D (F z)) φ := fun w hw => by
    have hwD := ρ.tsupport_subset hw
    have hc : ∀ z ∈ stripArea, 0 ≤ z.re → r ≤ ‖F z - w‖ := fun z hz h0 => hd w hw _ (cut_closure hF hz h0)
    have hn : ∀ z ∈ stripArea, 0 ≤ z.re → F z ≠ w := fun z hz h0 e => by
      have := hc z hz h0
      rw [e, sub_self, norm_zero] at this; linarith
    refine (pot_sweep (u := fun z => D.ker (F z) w) φ (frame_ker h hwD ?_) ?_ hA).2
    · rintro ⟨z, hz, e⟩
      exact hn z (right_iff.1 hz).1 (right_iff.1 hz).2.le e
    · refine ((ker_logE hF hwD hr one_pos le_rfl fun z hz h0 _ => hc z hz h0).add (LogB.logE hA)).edge ?_
      exact ContinuousOn.add (fun z hz => (ker_cont hF hwD hz.1 (hn z hz.1 hz.2)).continuousWithinAt)
        (hA.1.mono fun z hz => st.2 hz.1)
  -- the left side
  have e1 : ∫ z, potT D.ker ρ (F z) * φ z = ∫ w, ρ w * ∫ z, D.ker (F z) w * φ z := by
    obtain ⟨T, hT, -⟩ := exists_push hF.diff hF.inj hF.maps (asTest quantumStrip φ)
    have h1 := hT.integral hF.diff hF.inj hF.maps
    simp only [ext_apply] at h1
    rw [← h1, show ∫ y, potT D.ker ρ y * T y = ∫ y, T y * potT D.ker ρ y from
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _), S03F1.integral_potT, S03F1.pair_symm D.model.ker,
      ← S03F1.integral_potT]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [potT]
    rw [h1 fun y => D.ker w y]
    simp only [D.model.ker.symm w]
  -- the right side
  set g : ℝ × ℂ → ℝ := fun q => D.ker (F (pt2 0 q.1)) q.2 * ρ q.2 * swept φ q.1 with hgdef
  have hm : AEStronglyMeasurable g ((volume.restrict (Ioo 0 π)).prod volume) := by
    have m1 : AEMeasurable (fun y => F (pt2 0 y)) (volume.restrict (Ioo 0 π)) :=
      (hF.diff.continuousOn.comp (S06O2.continuous_pt2.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy => S06O2.pt2_mem hy).aemeasurable measurableSet_Ioo
    have m2 : AEMeasurable (fun q : ℝ × ℂ => (F (pt2 0 q.1), q.2)) ((volume.restrict (Ioo 0 π)).prod volume) :=
      m1.comp_fst.prodMk measurable_snd.aemeasurable
    have m3 : Measurable fun q : ℂ × ℂ => D.ker q.1 q.2 := by
      cases D
      · exact S06O2.measurable_kerH
      · exact S06O2.measurable_kerD
    exact ((m3.comp_aemeasurable m2).mul (ρ.contDiff.continuous.measurable.comp measurable_snd).aemeasurable).mul
      ((swept_cont φ).measurable.comp measurable_fst).aemeasurable |>.aestronglyMeasurable
  have hi : Integrable g ((volume.restrict (Ioo 0 π)).prod volume) := by
    have i1 : Integrable (fun q : ℝ × ℂ => C * k * 4 * B * dep q.1 ^ (-(1 / 4) : ℝ) * |ρ q.2|)
        ((volume.restrict (Ioo 0 π)).prod volume) := (S06O2.int_dep.const_mul (C * k * 4 * B)).mul_prod (test_int ρ).abs
    refine i1.mono' hm ?_
    have h2 : ∀ᵐ q ∂((volume.restrict (Ioo 0 π)).prod (volume : Measure ℂ)), q.1 ∈ Ioo 0 π :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h2] with q hq
    have hdq := Real.rpow_pos_of_pos (dep_pos hq) (-(1 / 4))
    simp only [hgdef]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hw : ρ q.2 = 0
    · rw [hw]; simp
    have hw' : q.2 ∈ tsupport (ρ : ℂ → ℝ) := subset_tsupport _ hw
    have h3 := hb _ hw' _ (hF.maps (S06O2.pt2_mem (t := 0) hq))
      (hd _ hw' _ (cut_closure hF (S06O2.pt2_strip hq) le_rfl))
    have h4 := hg 0 q.1 hq
    have h5 : 1 + |(0 : ℝ)| + |Real.log (dep q.1)| ≤ 4 * dep q.1 ^ (-(1 / 4) : ℝ) := by
      have hd' := dep_pos hq
      rw [abs_zero, add_zero, abs_of_nonpos (Real.log_nonpos hd'.le (S06O2.dep_le_one _)), Real.rpow_def_of_pos hd']
      have h6 := Real.add_one_le_exp (Real.log (dep q.1) * -(1 / 4))
      linarith
    calc |D.ker (F (pt2 0 q.1)) q.2| * |ρ q.2| * |swept φ q.1|
        ≤ C * (k * (4 * dep q.1 ^ (-(1 / 4) : ℝ))) * |ρ q.2| * B := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left
            (h4.trans (mul_le_mul_of_nonneg_left h5 hk)) hC)) (abs_nonneg _)) (hsb _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : ∫ y in Ioo 0 π, potT D.ker ρ (F (pt2 0 y)) * swept φ y =
      ∫ w, ρ w * ∫ y in Ioo 0 π, D.ker (F (pt2 0 y)) w * swept φ y := by
    have h1 := integral_integral_swap (f := fun y w => g (y, w)) hi
    refine Eq.trans ?_ (h1.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [potT, hgdef]
      rw [← integral_mul_const]
    · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hgdef]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  have i2 : Integrable fun w => ρ w * ∫ y in Ioo 0 π, D.ker (F (pt2 0 y)) w * swept φ y := by
    refine hi.integral_prod_right.congr (Eventually.of_forall fun w => ?_)
    simp only [hgdef]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  have h9 := one_lim φ hCm
  have e3 : (∫ z, potT D.ker ρ (F z) * φ z) - ∫ y in Ioo 0 π, potT D.ker ρ (F (pt2 0 y)) * swept φ y = 0 := by
    have e4 : ∫ w, ρ w * ∫ z, D.ker (F z) w * φ z = ∫ w, (ρ w * (∫ y in Ioo 0 π, D.ker (F (pt2 0 y)) w * swept φ y) +
        ρ w * corA (fun z => adj D (F z)) φ) := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      by_cases hw : ρ w = 0
      · rw [hw]; ring
      · rw [key w (subset_tsupport _ hw)]; ring
    rw [e1, e2, e4, integral_add i2 ((test_int ρ).mul_const _), integral_mul_const, h0]; ring
  rwa [e3] at h9

end MoT.S06O4
