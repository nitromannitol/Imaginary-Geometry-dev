import IGBlueprint.Lib.ExtYuSide
import InteractingSLE.Spec.Restart.FCAux79MeanFlow

/-!
# The two kinds of real points of a chart of a `Scene` (deterministic part)

* `flank`: at a real point between the images of the two sides of `0`, the comparison map lands at a point
  between the corresponding images for the ambient hull, on the same side of the tip, with vanishing
  argument and with a covered half-disc.
* `outer`: at the image of a surviving real point the chart lands away from the ambient hull.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol)
open scoped Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE HalfPlaneSep MartChar.RealFlow

namespace Scene

variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scene W s E V T E' Λ F A)
include S

theorem tendsto_inv_alive {x : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol V (x : ℂ) T v) :
    Tendsto (fwdMapInv V T) (𝓝[H] (v T)) (𝓝[H] (x : ℂ)) :=
  tendsto_fwdMapInv_alive S.hV S.hV0 S.hT hv

/-- The logarithm of the derivative of the comparison map. -/
theorem isDerivLog_cmp : IsDerivLog (cmp W V s T F)
    (fun y => logDerivFwd W s (F (fwdMapInv V T y)) + (A (fwdMapInv V T y) + -logDerivFwd V T (fwdMapInv V T y))) H := by
  have h0 := Aux10.isDerivLog_fwdMapInv S.hV S.hV0 S.hT
  have hinv : DifferentiableOn ℂ (fwdMapInv V T) H := (Chart.isConformal_id.loewner S.hV S.hV0 S.hT).1
  have h1 := IsDerivLog.comp QuantumZipper.isOpen_H QuantumZipper.isOpen_H S.hFd hinv
    (fun y hy => (S.inv_mem hy).1) S.log h0
  exact IsDerivLog.comp QuantumZipper.isOpen_H (QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hW S.hs)
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hW S.hs) (S.hFd.comp hinv fun y hy => (S.inv_mem hy).1)
    (fun y hy => S.F_inv_mem hy) (isDerivLog_fwdMap S.hW S.hs) h1

/-- **The arguments agree** at every real point right of the left image of `0`. -/
theorem tendsto_arg {ξ : ℝ} (hξ : lft V T < ξ) :
    Tendsto (fun y => (logDerivFwd W s (F (fwdMapInv V T y))).im -
      ((logDerivFwd V T (fwdMapInv V T y)).im - (A (fwdMapInv V T y)).im)) (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
  obtain ⟨x, v, v', hx, hv, hv', -, hvl, hvr, -, hFx⟩ := S.exists_base
  refine limit_const (J := Ioi (lft V T)) isPreconnected_Ioi (fun ξ' hξ' => ?_) hvl ?_ hξ
  · obtain ⟨G, hG⟩ := S.exists_reflect hξ'
    obtain ⟨n, hn⟩ := hG.exists_int_tendsto_im (S.isDerivLog_cmp.1.continuousOn.mono inter_subset_left)
      fun z hz => S.isDerivLog_cmp.2 z hz.1
    refine ⟨n, hn.congr fun y => ?_⟩
    simp only [Complex.add_im, Complex.neg_im]; ring
  · rw [← hvr]
    have h1 := S.tendsto_inv_alive hv
    have h2 : Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T)) (𝓝[H] (F x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(S.tendsto_F_nhds (by simp [Hbar])).comp h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using (S.F_inv_mem hy).1
    rw [hFx] at h2 hv'
    have h3 := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real S.hW S.hs hv').comp h2
    have h4 := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real S.hV S.hT hv).comp h1
    have h5 := (S.arg x hx).comp h1
    simpa using h3.sub (h4.sub h5)

theorem bmap_pos (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hpos : 0 < ξ) : 0 < bmap W V s T F ξ := by
  obtain ⟨x, v, v', hx, hv, hv', hpos', hvl, hvr, hvr', hFx⟩ := S.exists_base
  have h0 : bmap W V s T F (v T).re = (v' s).re := by
    have h1 := S.tendsto_inv_alive hv
    have h2 : Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T)) (𝓝[H] (F x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(S.tendsto_F_nhds (by simp [Hbar])).comp h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using (S.F_inv_mem hy).1
    have h3 := (tendsto_fwdMap_of_isForwardSol S.hW S.hs hv').comp h2
    have h4 := (S.tendsto_cmp hvl).mono_right nhdsWithin_le_nhds
    rw [← hvr] at h4
    have := FiniteEndpoint.neBot_nhdsWithin_H (z := v T) (by rw [hvr]; simp)
    have h5 := tendsto_nhds_unique h4 h3
    rw [hvr'] at h5
    exact_mod_cast h5
  by_contra hn
  rcases le_total (v T).re ξ with hle | hle
  · have := S.strictMonoOn_bmap.monotoneOn hvl hξ hle
    linarith
  · have hc : ContinuousOn (bmap W V s T F) (Icc ξ (v T).re) :=
      S.continuousOn_bmap.mono fun y hy => lt_of_lt_of_le hξ hy.1
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hle hc (show (0 : ℝ) ∈ Icc _ _ from
      ⟨not_lt.1 hn, by rw [h0]; exact hpos'.le⟩)
    have := S.eq_zero_of_bmap hT0 (lt_of_lt_of_le hξ hy.1) hy0
    linarith [hy.1]

theorem bmap_neg (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hneg : ξ < 0) : bmap W V s T F ξ < 0 := by
  have h0 : lft V T < 0 := hξ.trans hneg
  rw [← S.bmap_zero hT0 h0]
  exact S.strictMonoOn_bmap hξ h0 hneg

/-- Between the images of the two sides of `0` the boundary value is not the image of a surviving point. -/
theorem not_alive_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) {x : ℝ} {v : ℝ → ℂ}
    (hv : IsForwardSol W (x : ℂ) s v) : v s ≠ (bmap W V s T F ξ : ℂ) := by
  intro he
  have := FiniteEndpoint.neBot_nhdsWithin_H (z := (ξ : ℂ)) (by simp)
  set 𝒰 := Ultrafilter.of (𝓝[H] (ξ : ℂ))
  have h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[H] (ξ : ℂ) := Ultrafilter.of_le _
  have hH : ∀ᶠ y in (𝒰 : Filter ℂ), y ∈ H := h𝒰 self_mem_nhdsWithin
  obtain ⟨q, hq, hlim, hcase⟩ := S.cluster h𝒰
  have h1 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝 (F q)) :=
    (S.tendsto_F_nhds hq).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hH.mono fun y hy => (S.inv_mem hy).1⟩)
  have h2 := (tendsto_fwdMapInv_alive S.hW S.hW0 S.hs hv).comp ((he ▸ S.tendsto_cmp hξ).mono_left h𝒰)
  have h3 : Tendsto (fun y => F (fwdMapInv V T y)) 𝒰 (𝓝 (x : ℂ)) :=
    (h2.mono_right nhdsWithin_le_nhds).congr' (hH.mono fun y hy => S.inv_cmp hy)
  have hFq : F q = x := tendsto_nhds_unique h1 h3
  rcases hcase with hE | ⟨y, rfl, hy0, w, hw, hwT⟩
  · exact S.alive x v hv (by rw [← hFq]; exact (S.tip hT0).1 (mem_image_of_mem F hE))
  · rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have h1 := WangWu.re_fwdMap_le_neg_rightImg S.hV S.hV0 S.hT hneg hw
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hw ⟨S.hT, le_rfl⟩, hwT, Complex.ofReal_re] at h1
      exact absurd h1 (not_le.2 hξ)
    · have h1 := WangWu.rightImg_sub_le_re_fwdMap S.hV S.hV0 S.hT hpos hw
      rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hw ⟨S.hT, le_rfl⟩, hwT, Complex.ofReal_re] at h1
      exact absurd h1 (not_le.2 hr)

theorem bmap_le (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) : bmap W V s T F ξ ≤ rgt W s := by
  by_contra hn
  obtain ⟨x, -, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hW S.hs
    (show rightImg W 0 s < bmap W V s T F ξ + W s by unfold rgt at hn; linarith)
  obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hW S.hW0 S.hs hx
  exact S.not_alive_bmap hT0 hξ hr hu (by rw [hus, hg]; push_cast; ring)

theorem le_bmap (hT0 : 0 < T) {ξ : ℝ} (hξ : lft V T < ξ) (hr : ξ < rgt V T) : lft W s ≤ bmap W V s T F ξ := by
  by_contra hn
  obtain ⟨x, -, hx, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq S.hW.neg S.hs
    (show rightImg (fun r => -W r) 0 s < -bmap W V s T F ξ - W s by unfold lft at hn; linarith)
  obtain ⟨u, hu, hus⟩ := Restart.FCAux79.exists_isForwardSol_of_alive S.hW.neg (by simp [S.hW0]) S.hs hx
  have h1 := QuantumZipper.RS.isForwardSol_neg hu
  have e : (fun t => -(-W) t) = W := funext fun t => neg_neg _
  have h2 : IsForwardSol W ((-x : ℝ) : ℂ) s (fun t => -u t) := by
    rw [e] at h1; rwa [Complex.ofReal_neg]
  exact S.not_alive_bmap hT0 hξ hr h2 (by simp only [hus, hg, Pi.neg_apply]; push_cast; ring)

/-- **Outer points**: the chart lands away from the ambient hull at the image of a surviving point. -/
theorem outer {x : ℝ} (hx : x ≠ 0) {v : ℝ → ℂ} (hv : IsForwardSol V (x : ℂ) T v) :
    F x ∈ Λ ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T))
      (𝓝[Theorem14.SB.FinRel.freeNear (fwdHull W s) Λ (F x) r] (F x)) := by
  refine ⟨S.bdry x hx, ?_⟩
  have hK'b := isHPHull_fwdHull S.hV S.hT
  have hcl : closure (fwdHull V T) ⊆ Hbar :=
    closure_minimal (hK'b.1.trans fun z (hz : 0 < z.im) => (le_of_lt hz : (0 : ℝ) ≤ z.im))
      (isClosed_le continuous_const Complex.continuous_im)
  have hcpt : IsCompact (F '' closure (fwdHull V T)) :=
    (hK'b.2.1.isCompact_closure).image_of_continuousOn (S.hFc.mono hcl)
  have hxK := RealContact.Term.notMem_closure_fwdHull_of_alive S.hV S.hT ⟨v, hv⟩
  have hFx : F x ∉ F '' closure (fwdHull V T) := by
    rintro ⟨q, hq, he⟩
    exact hxK (S.hFi (hcl hq) (by simp [Hbar]) he ▸ hq)
  obtain ⟨r, hr, hrd⟩ := Metric.isOpen_iff.1 hcpt.isClosed.isOpen_compl _ hFx
  have h1 : Tendsto (fun y => F (fwdMapInv V T y)) (𝓝[H] (v T)) (𝓝 (F x)) :=
    (S.tendsto_F_nhds (by simp [Hbar])).comp (S.tendsto_inv_alive hv)
  refine ⟨r, hr, tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, h1 (ball_mem_nhds _ hr)] with y hy hyb
  have hzH := (S.inv_mem hy).1
  have hmem : F (fwdMapInv V T y) ∈ (H \ Λ) ∩ ball (F x) r := ⟨S.mapsTo hzH, hyb⟩
  refine ⟨hmem, Set.disjoint_left.2 fun k hk hkK => ?_⟩
  have hkD : k ∈ F '' H := by
    obtain ⟨z₀, hz₀, he⟩ := S.comp
    have hyD : F (fwdMapInv V T y) ∈ connectedComponentIn (H \ Λ) z₀ := by rw [← he]; exact mem_image_of_mem F hzH
    rw [he, connectedComponentIn_eq hyD]
    exact connectedComponentIn_mono _ inter_subset_left hk
  obtain ⟨q, hq, rfl⟩ := hkD
  have hkb := (connectedComponentIn_subset _ _ hk).2
  by_cases hqK : q ∈ fwdHull V T
  · exact hrd hkb (mem_image_of_mem F (subset_closure hqK))
  · exact (S.image_subset (mem_image_of_mem F ⟨hq, hqK⟩)).2 (Or.inl hkK)

end Scene

end IGBlueprint.Lib.ExtYu
