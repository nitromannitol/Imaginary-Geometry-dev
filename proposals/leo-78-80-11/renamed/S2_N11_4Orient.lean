import IGBlueprint.Lib.S2_N11_4FrameSplit
import IGBlueprint.Lib.N11_4SemiPartition
import IGBlueprint.Lib.N4_2Reflect

/-!
# Node 11.4: a change of charts keeps the two sides of the line

A boundary point on a slit does not tell from which bank it was reached. The side is kept by the
change of charts itself: near `0` it is holomorphic in the upper half plane and real on the line, so
it increases there, and along an interval of the line it stays monotone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-- A map of a half disc which is holomorphic inside, sends it up, is real and injective on the
diameter and fixes `0` increases on the diameter. -/
theorem strictMonoOn_of_upper {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) δ ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (f z).im = 0)
    (hu : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → 0 < (f z).im)
    (hinj : InjOn (fun t : ℝ => (f t).re) (Ioo (-δ) δ)) :
    StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (-δ) δ) := by
  obtain ⟨g, hg, hgf⟩ := N4_2.reflection f 0 δ (by simpa using hc) (by simpa using hd)
    (by simpa using hr)
  rw [ofReal_zero] at hg hgf
  set h : ℝ → ℝ := fun t => (f t).re with hh
  have hmem : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := by
    intro t ht
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hgr : ∀ t ∈ Ioo (-δ) δ, g t = f t := fun t ht => hgf _ (hmem t ht) (by simp)
  have hder : ∀ t ∈ Ioo (-δ) δ, HasDerivAt h (deriv g t).re t := by
    intro t ht
    have h1 : HasDerivAt g (deriv g t) t :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    refine h1.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu'
    rw [hh]
    exact congrArg re (hgr u hu').symm
  have hcont : ContinuousOn h (Ioo (-δ) δ) := fun t ht =>
    (hder t ht).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinj with hm | ha
  · exact hm
  exfalso
  -- a decreasing map would send points above the line below it
  have hne : ∃ t ∈ Ioo (-δ) δ, (deriv g t).re ≠ 0 := by
    by_contra! hcon
    have h2 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) δ).isPreconnected
      (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hder t ht).deriv]; exact hcon t ht) h0 h2
    have := hinj h0 h2 this
    linarith
  obtain ⟨t, ht, hne⟩ := hne
  have hle : (deriv g t).re ≤ 0 := by
    have h1 := (hder t ht).deriv
    rw [← h1, ← derivWithin_of_isOpen isOpen_Ioo ht]
    exact ha.antitoneOn.derivWithin_nonpos
  have hneg : (deriv g t).re < 0 := lt_of_le_of_ne hle hne
  have h1 : HasDerivAt g (deriv g t) t :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
  have h2 : HasDerivAt (fun e : ℝ => (t : ℂ) + e * I) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
    simpa using this
  have h3 : HasDerivAt (fun e : ℝ => (g ((t : ℂ) + e * I)).im) (deriv g t).re 0 := by
    have h1' : HasDerivAt g (deriv g t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by
      simpa using h1
    have h4 := h1'.comp (0 : ℝ) h2
    have h5 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    simpa [Function.comp_def, mul_im] using h5
  have hg0 : (g t).im = 0 := by
    rw [hgr t ht]
    exact hr _ (hmem t ht) (by simp)
  have h6 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (g ((t : ℂ) + e * I)).im < 0 := by
    have := h3.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with e he hpos
    have hpos' : (0 : ℝ) < e := hpos
    simp only [zero_add, ofReal_zero, zero_mul, add_zero, hg0, sub_zero, smul_eq_mul] at he
    by_contra hcon
    exact absurd he (not_lt.2 (mul_nonneg (inv_nonneg.2 hpos'.le) (not_lt.1 hcon)))
  have h7 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + e * I ∈ ball (0 : ℂ) δ := by
    have hct : Continuous fun e : ℝ => (t : ℂ) + e * I := by fun_prop
    refine nhdsWithin_le_nhds (hct.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
    simpa using hmem t ht
  obtain ⟨e, he1, he2, he3⟩ := (h6.and (h7.and self_mem_nhdsWithin)).exists
  have him : ((t : ℂ) + e * I).im = e := by simp
  have hpos : 0 < ((t : ℂ) + e * I).im := by
    rw [him]
    exact he3
  rw [hgf _ he2 hpos.le] at he1
  exact lt_asymm he1 (hu _ he2 hpos)

/-- **A change of charts keeps the side**, along an interval of the line from `0`. -/
theorem change_side {n : ℕ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hc : Changes d Q φ) (hint : MapsTo φ (fitInt Q) half)
    (hdiff : ∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z)
    (h0 : φ (pt 0) = pt 0) (hp : pole ∈ fitDom Q) (hpole : φ pole = pole)
    {ρ : ℝ} (hρ : 0 < ρ) (hnear : ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common)
    {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hI : ∀ t ∈ uIcc 0 y, realPt t ∈ fitDom Q)
    (hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half) :
    ∃ x ∈ s.ray, φ (realPt y) = realPt x := by
  set f : ℂ → ℂ := fun z => value (φ (pt z)) with hf
  have hpt : Continuous pt := OnePoint.continuous_coe
  -- the closed upper half disc lies in the fit domain
  have hcl : ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → pt z ∈ closure Q.common := by
    intro z hz hzim
    have h1 : z ∈ closure (ball (0 : ℂ) ρ ∩ {w | 0 < w.im}) := by
      refine isOpen_ball.inter_closure ⟨hz, ?_⟩
      rw [Complex.closure_setOf_lt_im]
      exact hzim
    refine closure_mono ?_ (image_closure_subset_closure_image hpt (mem_image_of_mem pt h1))
    rintro _ ⟨w, hw, rfl⟩
    exact hnear w hw.1 hw.2
  have h00 : (pt 0) ∈ fitDom Q := Or.inl (hcl 0 (mem_ball_self hρ) (by simp))
  -- and near `0` the change of charts is finite there
  obtain ⟨δ, hδ, hδρ, hfin⟩ : ∃ δ > 0, δ ≤ ρ ∧
      ∀ z ∈ ball (0 : ℂ) δ, pt z ∈ fitDom Q → φ (pt z) ≠ pole := by
    have h1 : ∀ᶠ q in 𝓝[fitDom Q] (pt 0), φ q ≠ pole := by
      have h2 := hc.cont (pt 0) h00
      refine h2 (isOpen_ne.mem_nhds ?_)
      rw [h0]
      exact OnePoint.coe_ne_infty 0
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually h1)
    exact ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _,
      fun z hz hzd => h3 z (ball_subset_ball (min_le_left _ _) hz) hzd⟩
  have hin : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → pt z ∈ fitDom Q := fun z hz h =>
    Or.inl (hcl z (ball_subset_ball hδρ hz) h)
  have hval : ∀ {q : Sph}, q ≠ pole → pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe z => rfl
  have hfc : ContinuousOn f (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => φ (pt w)) (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) z :=
      (hc.cont (pt z) (hin z hz.1 hz.2)).comp hpt.continuousWithinAt fun w hw => hin w hw.1 hw.2
    have h2 : φ (pt z) = pt (f z) := (hval (hfin z hz.1 (hin z hz.1 hz.2))).symm
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 ?_
    refine h1.congr_of_eventuallyEq ?_ h2.symm
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hval (hfin w hw.1 (hin w hw.1 hw.2))
  have hup : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → pt z ∈ fitInt Q := fun z hz h =>
    Or.inl (hnear z (ball_subset_ball hδρ hz) h)
  have hfd : DifferentiableOn ℂ f (ball (0 : ℂ) δ ∩ {z | 0 < z.im}) := fun z hz =>
    (hdiff z (hup z hz.1 hz.2)).differentiableWithinAt
  have hhalf : ∀ {w : ℂ}, pt w ∈ half → 0 < w.im := by
    rintro w ⟨v, hv, e⟩
    exact OnePoint.coe_injective e ▸ hv
  have hreal : ∀ {w : ℂ}, pt w ∈ closure half → pt w ∉ half → w.im = 0 := fun h1 h2 =>
    le_antisymm (not_lt.1 fun h => h2 (mem_image_of_mem pt h)) (im_nonneg_of_mem_closure_half h1)
  have hline : ∀ z : ℂ, z.im = 0 → pt z ∉ half := fun z hz h => (hhalf h).ne' hz
  have hfr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (f z).im = 0 := by
    intro z hz hzim
    have hq := hin z hz hzim.ge
    have e : pt (f z) = φ (pt z) := hval (hfin z hz hq)
    refine hreal (e ▸ hc.maps hq) (e ▸ ?_)
    exact hc.boundary _ (hcl z (ball_subset_ball hδρ hz) hzim.ge) (hline z hzim)
  have hfu : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → 0 < (f z).im := by
    intro z hz hzim
    have hq := hin z hz hzim.le
    have e : pt (f z) = φ (pt z) := hval (hfin z hz hq)
    exact hhalf (e ▸ hint (hup z hz hzim))
  -- the values on an interval of the line
  have hreal_inj : ∀ t u : ℝ, realPt t ∈ fitDom Q → realPt u ∈ fitDom Q →
      φ (realPt t) ≠ pole → φ (realPt u) ≠ pole → φ (realPt t) ∉ half → φ (realPt u) ∉ half →
      (f t).re = (f u).re → t = u := by
    intro t u ht hu' h1 h2 h3 h4 e
    have key : ∀ t : ℝ, realPt t ∈ fitDom Q → φ (realPt t) ≠ pole → φ (realPt t) ∉ half →
        φ (realPt t) = realPt (f t).re := by
      intro t ht h1 h3
      have e1 : pt (f t) = φ (realPt t) := hval h1
      have him : (f t).im = 0 := hreal (e1 ▸ hc.maps ht) (e1 ▸ h3)
      rw [← e1]
      exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, him]))
    have e2 : φ (realPt t) = φ (realPt u) := by rw [key t ht h1 h3, key u hu' h2 h4, e]
    have e3 : realPt t = realPt u := hc.inj ht hu' e2
    exact ofReal_injective (OnePoint.coe_injective e3)
  have hsmall : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := by
    intro t ht
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hsmall' : ∀ t ∈ Ioo (-δ) δ, realPt t ∈ fitDom Q ∧ φ (realPt t) ≠ pole ∧
      φ (realPt t) ∉ half := by
    intro t ht
    have h1 := hin t (hsmall t ht) (by simp)
    exact ⟨h1, hfin t (hsmall t ht) h1,
      hc.boundary _ (hcl t (ball_subset_ball hδρ (hsmall t ht)) (by simp))
        (hline t (ofReal_im t))⟩
  have hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_upper hδ hfc hfd hfr hfu fun t ht u hu' e => ?_
    obtain ⟨a1, a2, a3⟩ := hsmall' t ht
    obtain ⟨b1, b2, b3⟩ := hsmall' u hu'
    exact hreal_inj t u a1 b1 a2 b2 a3 b3 e
  have hy0 : y ≠ 0 := by
    rintro rfl
    change 0 < s.sign * 0 at hy
    rw [mul_zero] at hy
    exact lt_irrefl _ hy
  have hnp : ∀ t ∈ uIcc 0 y, φ (realPt t) ≠ pole := by
    intro t ht e
    have : realPt t = pole := hc.inj (hI t ht) hp (e.trans hpole.symm)
    exact OnePoint.coe_ne_infty _ this
  set g : ℝ → ℝ := fun t => (f t).re with hg
  have hgc : ContinuousOn g (uIcc 0 y) := by
    intro t ht
    have h1 : ContinuousWithinAt (fun u : ℝ => φ (realPt u)) (uIcc 0 y) t :=
      (hc.cont _ (hI t ht)).comp (hpt.comp continuous_ofReal).continuousWithinAt hI
    have h2 : ContinuousWithinAt (fun u : ℝ => f u) (uIcc 0 y) t := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 ?_
      refine h1.congr_of_eventuallyEq ?_ (hval (hnp t ht))
      filter_upwards [self_mem_nhdsWithin] with u hu'
      exact hval (hnp u hu')
    exact continuous_re.continuousAt.comp_continuousWithinAt h2
  have hgi : InjOn g (uIcc 0 y) := fun t ht u hu' e =>
    hreal_inj t u (hI t ht) (hI u hu') (hnp t ht) (hnp u hu') (hout t ht) (hout u hu') e
  have hg0 : g 0 = 0 := by
    show (value (φ (pt ((0 : ℝ) : ℂ)))).re = 0
    rw [ofReal_zero, h0]
    exact zero_re
  have hsign : 0 < s.sign * g y := by
    set t : ℝ := y * (min (δ / (2 * |y|)) 1) with ht
    have hay : 0 < |y| := abs_pos.2 hy0
    set c : ℝ := min (δ / (2 * |y|)) 1 with hcdef
    have hc0 : 0 < c := lt_min (by positivity) one_pos
    have hc1 : c ≤ 1 := min_le_right _ _
    have htabs : |t| < δ := by
      rw [ht, abs_mul, abs_of_pos hc0]
      have h1 : |y| * c ≤ |y| * (δ / (2 * |y|)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hay.le
      have h2 : |y| * (δ / (2 * |y|)) = δ / 2 := by field_simp
      linarith
    have htI : t ∈ Ioo (-δ) δ := abs_lt.1 htabs
    have h0I : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have htu : t ∈ uIcc 0 y := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · rw [uIcc_of_ge h.le]
        exact ⟨by rw [ht]; nlinarith, by rw [ht]; nlinarith⟩
      · rw [uIcc_of_le h.le]
        exact ⟨by rw [ht]; positivity, by rw [ht]; nlinarith⟩
    rcases hgc.strictMonoOn_of_injOn_Icc' inf_le_sup hgi with hm | ha
    · rcases lt_or_gt_of_ne hy0 with h | h
      · have h1 : g y < g 0 := hm (right_mem_uIcc) (left_mem_uIcc) h
        have hs : s = .left := by
          cases s
          · rfl
          · change 0 < Side.right.sign * y at hy
            simp only [Side.sign] at hy
            linarith
        rw [hs]
        simp only [Side.sign]
        linarith
      · have h1 : g 0 < g y := hm (left_mem_uIcc) (right_mem_uIcc) h
        have hs : s = .right := by
          cases s
          · change 0 < Side.left.sign * y at hy
            simp only [Side.sign] at hy
            linarith
          · rfl
        rw [hs]
        simp only [Side.sign]
        linarith
    · exfalso
      rcases lt_or_gt_of_ne hy0 with h | h
      · have htn : t < 0 := by rw [ht]; exact mul_neg_of_neg_of_pos h hc0
        have h1 : g t < g 0 := hmono htI h0I htn
        have h2 : g 0 < g t := ha htu left_mem_uIcc htn
        exact lt_asymm h1 h2
      · have htp : 0 < t := by rw [ht]; exact mul_pos h hc0
        have h1 : g 0 < g t := hmono h0I htI htp
        have h2 : g t < g 0 := ha left_mem_uIcc htu htp
        exact lt_asymm h1 h2
  have hyI : y ∈ uIcc 0 y := right_mem_uIcc
  refine ⟨g y, hsign, ?_⟩
  have e1 : pt (f y) = φ (realPt y) := hval (hnp y hyI)
  have him : (f y).im = 0 := hreal (e1 ▸ hc.maps (hI y hyI)) (e1 ▸ hout y hyI)
  rw [← e1]
  exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, him]))

end Lib.N11_4F
end IGBlueprint
