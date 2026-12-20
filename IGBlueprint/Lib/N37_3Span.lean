import IGBlueprint.Lib.N37_3Select
import InteractingSLE.Spec.Supplement.GW2BmSide
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Spec.RealContact.TermEntryChart
import InteractingSLE.Spec.RealContact.TermBdry
import InteractingSLE.Spec.Sec2.T2426Cert

/-! Points of the closed interval between the two root images have inverse
impressions in the closed inner cap. The argument uses a strictly later time only for
the generation clause. It imposes no terminal regularity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Kl
open InteractingSLE.Supp8.GB6
open QuantumZipper (fwdMap fwdMapInv fwdHull H Hbar)

theorem span_base {b : Stage} {d : RootData} (hb : d.trace b) (hc : Continuous b.W)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.life) :
    span (stopped b s) s =
      Icc (baseL b.toDrive.realDriver s) (baseR b.toDrive.realDriver s) := by
  let W := b.toDrive.realDriver
  let V := fun t : ℝ => b.toDrive.stopW s t.toNNReal
  have hW : Continuous W := hc.comp continuous_real_toNNReal
  have he : ∀ r ∈ Icc (0 : ℝ) s, V r = W r := by
    intro r hr
    exact congrArg b.W (min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2))
  have hev : V s = b.W s := by simp [V, Drive.stopW]
  obtain ⟨hl, hr⟩ := hb.2.2.2.1 s hs
  obtain ⟨l, h1, h2⟩ := hl ⟨0, by simp [RootData.word, Word.adjacent]⟩
  obtain ⟨r, h3, h4⟩ := hr ⟨0, by simp [RootData.word, Word.adjacent]⟩
  have hL : b.V .left 0 s = l s := h2 (right_mem_Icc.mpr bot_le)
  have hR : b.V .right 0 s = r s := h4 (right_mem_Icc.mpr bot_le)
  have el := (InteractingSLE.Certify2426.isLeftForceImage_iff.1 h1).2.2.2 s
  have er := (InteractingSLE.Certify2426.isRightForceImage_iff.1 h3).2.2.2 s
  simp only [RootData.word, Word.adjacent, Word.xL, Word.xR, List.get_eq_getElem,
    List.getElem_cons_zero, neg_zero] at el er
  change span (stopped b s) s = Icc (baseL W s) (baseR W s)
  erw [← baseL_congr hW s.2 he, ← baseR_congr hW s.2 he, baseL, baseR, hev]
  simp only [span, stopped, Drive.stopW, Function.comp_apply, min_self, hL, hR, el, er]
  rfl

theorem inverse_in_closed_cap {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hbd : InteractingSLE.HasBdryLimits (fwdMapInv W t))
    {A : Cap} (hA : A.valid) (hK : ∀ z ∈ fwdHull W t, pt z ∈ closure (onSphere A.inside))
    {x : ℝ} (hx : x ∈ Icc (baseL W t) (baseR W t)) :
    pt (extendFrom H (fwdMapInv W t) (x : ℂ)) ∈ closure (onSphere A.inside) := by
  let y := extendFrom H (fwdMapInv W t) (x : ℂ)
  have hxim : 0 ≤ (x : ℂ).im := by simp
  have : (𝓝[H] (x : ℂ)).NeBot :=
    InteractingSLE.RealContact.Term.neBot_nhdsWithin_H_of_im_nonneg hxim
  have hy : Tendsto (fwdMapInv W t) (𝓝[H] (x : ℂ)) (𝓝 y) := hbd.tendsto hxim
  have him : 0 ≤ y.im := by
    refine ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hy) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact le_of_lt (show 0 < (fwdMapInv W t w).im from QuantumZipper.RS.fwdMapInv_mem_H hW h0 ht hw)
  have he : ContinuousAt (fwdMap W t) y → fwdMap W t y = (x : ℂ) := by
    intro h
    have hid : Tendsto (fun z : ℂ => z) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ)) := nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h.tendsto.comp hy) (hid.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (QuantumZipper.RS.fwdMap_fwdMapInv hW h0 ht hw).symm
  change pt y ∈ _
  by_contra hn
  have hout : y ∉ closure (fwdHull W t) := by
    have hcl : closure (fwdHull W t) ⊆ pt ⁻¹' closure (onSphere A.inside) :=
      closure_minimal (fun z hz => hK z hz) (isClosed_closure.preimage OnePoint.continuous_coe)
    exact fun h => hn (hcl h)
  rcases him.eq_or_lt with him | him
  · let r := y.re
    have hr : (r : ℂ) = y := Complex.ext rfl (by simpa using him)
    have hr0 : r ≠ 0 := by
      intro e
      have hy0 : y = 0 := by rw [← hr, e, Complex.ofReal_zero]
      rw [hy0] at hn
      exact hn (by simpa [realPt] using
        (N37_3.realPt_mem_closure hA (x := 0) ⟨hA.1.le, hA.2.1.le⟩))
    have hrK : (r : ℂ) ∉ closure (fwdHull W t) := by rwa [hr]
    obtain ⟨v, hv⟩ := InteractingSLE.RLC.G8Det.alive_of_notMem_closure hW
      (show r ≠ W 0 by rwa [h0]) ht hrK
    have hcont := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hW ht hv
    rw [hr] at hcont
    have hrx : (fwdMap W t r).re = x := by rw [hr, he hcont, Complex.ofReal_re]
    rcases lt_or_gt_of_ne hr0 with hl | hr'
    · have := InteractingSLE.Theorem14.GW2Bh.re_fwdMap_lt_baseL hW h0 ht hl hrK
      exact (not_lt_of_ge hx.1) (hrx ▸ this)
    · have := InteractingSLE.Theorem14.GW2Bh.baseR_lt_re_fwdMap hW h0 ht hr' hrK
      exact (not_lt_of_ge hx.2) (hrx ▸ this)
  · have hyH : y ∈ H := him
    have hyK : y ∉ fwdHull W t := fun h => hout (subset_closure h)
    have hy' := N37_3Co.mem_dom_of_notMem_hull hW h0 ht hyH hyK
    have hpos : 0 < (fwdMap W t y).im := (N37_3.isConformal_lchart hW h0 ht).fwd_mem hy'
    rw [he (QuantumZipper.RS.continuousAt_fwdMap_of_mem_complHull hW ht ⟨hyH, hyK⟩),
      Complex.ofReal_im] at hpos
    exact (lt_irrefl _ hpos)

end IGBlueprint.Lib.N37_3Cy
