import IGBlueprint.Lib.N79_1RulPstPorFlw
import IGBlueprint.Lib.N79_1RulPstValPts
import IGBlueprint.Lib.N29_8FinTip
import IGBlueprint.Lib.N29_4FinMeasB

/-!
# `PathOrder` (part of `ValueStep`, node 79.1)

Let `x = y - d t` be a real point in the chart at the time `t`, and let the flow run back from the time `t`. If the point is hit after the capacity `θ`, then
`Fi X t y` is the tip at the time with the capacity `cap t - θ` (`at_hit`). If it is not hit before time 0, then it comes from a free real point
(`at_free`), which is impossible between the edges. The farther points are hit later, so they are on the path at earlier times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulPstVal.Por

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open QuantumZipper QuantumZipper.RealLine InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {X : HalfPath} {d : ℝ≥0 → ℝ} {t r : ℝ≥0} {y y' : ℝ}

/-- The driver, read back from the time `t`. -/
def bdr (X : HalfPath) (d : ℝ≥0 → ℝ) (t : ℝ≥0) (q : ℝ) : ℝ := Wc X d (t + 1) (X.cap t - q) - Wc X d (t + 1) (X.cap t)

section
variable (ha : X.valid) (hi : Function.Injective X.η) (hd : X.driven d)
include ha hi hd

theorem bdr_cont (t : ℝ≥0) : Continuous (bdr X d t) :=
  ((driven_drv ha hi hd t).c.comp (continuous_const.sub continuous_id)).sub continuous_const

omit ha hi hd in
theorem bdr_zero (t : ℝ≥0) : bdr X d t 0 = 0 := by unfold bdr; rw [sub_zero, sub_self]

/-- **The inverse map through an earlier time.** -/
theorem Fi_back (hr : r ≤ t) {z : ℂ} (hz : z ∈ QH) :
    Fi X t z = Fi X r (revMap (bdr X d t) (X.cap t - X.cap r) (z - d t) + d r) := by
  have h := driven_drv ha hi hd t
  set u := Wc X d (t + 1) with hu
  set w := Fi X t z with hw
  have hwt : w ∈ QH \ Kf X t := (Fi_conf ha t).2.mapsTo hz
  have hwt' : w ∈ QH \ fwdHull u (X.cap t) := by rw [← h.hullE t le_rfl]; exact hwt
  have hcr : (X.cap r : ℝ) ≤ X.cap t := by exact_mod_cast cap_mono ha hr
  have hsol := isForwardSol_fwdMap_of_mem h.c (X.cap t).coe_nonneg hwt'
  have e1 : (fun s => bdr X d t ((X.cap t : ℝ) - s) - bdr X d t (X.cap t)) = u := by
    funext s
    show u (X.cap t - (X.cap t - s)) - u (X.cap t) - (u (X.cap t - X.cap t) - u (X.cap t)) = u s
    rw [sub_sub_cancel, sub_self, h.z]; ring
  have hrev := (LoewnerAlgebra.isReverseSol_of_isForwardSol (bdr_zero t) (bdr_cont ha hi hd t) (z := w) (T := X.cap t)
    (v := fun s => fwdMap u s w) (by rw [e1]; exact hsol) hwt.1 (X.cap t).coe_nonneg).1
  have e2 : fwdMap u (X.cap t) w = z - d t := by
    have h1 := h.mapE t le_rfl hwt
    rw [Gf_Fi ha hz, h.eq t le_rfl] at h1
    rw [h1]; ring
  have e3 := revMap_eq (bdr X d t) (bdr_cont ha hi hd t) _ (sub_nonneg.2 hcr) (by linarith [(X.cap r).coe_nonneg]) hrev
  simp only [sub_sub_cancel] at e3
  rw [e2] at e3
  have h2 := h.mapE r hr (ext_anti hr hwt)
  simp only [h.eq r hr] at h2
  rw [e3, ← h2, Fi_Gf ha (ext_anti hr hwt)]

omit hi hd in
/-- The vertical line above a real point. -/
theorem up_lim (t : ℝ≥0) (y : ℝ) : Tendsto (fun s : ℝ => Fi X t (y + s * I)) (𝓝[>] 0) (𝓝 (Fi X t y)) := by
  refine (Fi_lim ha t y).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun s : ℝ => (y : ℂ) + s * I := by fun_prop
    have := h.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    show 0 < ((y : ℂ) + s * I).im
    simpa using hs

/-- The value of the inverse map from the limit of the reverse flow. -/
theorem Fi_of_lim (hr : r ≤ t) {v : ℝ} (hv : Tendsto (fun s : ℝ => revMap (bdr X d t) (X.cap t - X.cap r) ((y - d t : ℝ) + s * I)) (𝓝[>] 0) (𝓝 (v : ℂ))) :
    Fi X t y = Fi X r ((v + d r : ℝ) : ℂ) := by
  have hcr : (X.cap r : ℝ) ≤ X.cap t := by exact_mod_cast cap_mono ha hr
  refine tendsto_nhds_unique (up_lim ha t y) ?_
  have h1 : Tendsto (fun s : ℝ => revMap (bdr X d t) (X.cap t - X.cap r) ((y - d t : ℝ) + s * I) + d r) (𝓝[>] 0) (𝓝[QH] ((v + d r : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by push_cast at hv ⊢; exact hv.add_const _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hz : 0 < (((y - d t : ℝ) : ℂ) + s * I).im := by simpa using hs
    have := im_le_im_revMap (bdr X d t) (bdr_cont ha hi hd t) _ hz (sub_nonneg.2 hcr)
    show 0 < (_ + (d r : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz.trans_le this
  refine ((Fi_lim ha r (v + d r)).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hz : (y : ℂ) + s * I ∈ QH := by show 0 < ((y : ℂ) + s * I).im; simpa using hs
  show Fi X r (revMap (bdr X d t) (X.cap t - X.cap r) (((y - d t : ℝ) : ℂ) + s * I) + d r) = _
  rw [Fi_back ha hi hd hr hz, show ((y - d t : ℝ) : ℂ) + s * I = (y : ℂ) + s * I - d t by push_cast; ring]

/-- **A point which is hit** comes from the tip at this time. -/
theorem at_hit (hr : r ≤ t) (hy : y ≠ d t) (hh : realHitTime (bdr X d t) (y - d t) = ENNReal.ofReal (X.cap t - X.cap r)) : Fi X t y = X.η r := by
  have h1 := hit_revMap (bdr_cont ha hi hd t) (by rw [bdr_zero]; exact sub_ne_zero.2 hy) hh
  have h2 := Fi_of_lim ha hi hd hr (y := y) (v := 0) (by simpa using h1)
  rw [h2, zero_add, tip_eq ha hi hd r]

/-- **A point which is not hit** is outside the edges. -/
theorem at_free (hy : y ∈ Ioo (X.edge .left t) (X.edge .right t)) (hyd : y ≠ d t) : realHitTime (bdr X d t) (y - d t) ≤ ENNReal.ofReal (X.cap t) := by
  by_contra hcon
  obtain ⟨u, hu⟩ := exists_isRealRevSol_of_lt_realHitTime (not_le.1 hcon)
  have h := driven_drv ha hi hd t
  set w := Wc X d (t + 1) with hw
  have hκ : (0:ℝ) ≤ X.cap t := (X.cap t).coe_nonneg
  have hV := bdr_cont ha hi hd t
  have hx : y - d t ≠ bdr X d t 0 := by rw [bdr_zero]; exact sub_ne_zero.2 hyd
  set v := u (X.cap t) with hv
  have hne : v ≠ 0 := (hu.2 _ ⟨hκ, le_rfl⟩).1
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  -- the free point
  have e1 : Fi X t y = (v : ℂ) := by
    have h1 := Fi_of_lim ha hi hd (r := 0) (t := t) zero_le (y := y) (v := v) (by
      rw [cap_zero ha, NNReal.coe_zero, sub_zero]
      exact tendsto_revMap_of_isRealRevSol hV hu ⟨hκ, le_rfl⟩)
    rw [h1, hd.1, add_zero]
    have hx0 : X.extent s 0 = 0 := by
      refine le_antisymm (not_lt.1 fun hp => ?_) (extent_nonneg ha s 0)
      obtain ⟨q, hq, h5⟩ := (le_extent_iff ha s 0 hp).1 le_rfl
      rw [le_antisymm hq.2 hq.1, ha.2.1] at h5
      have h6 : X.extent s 0 ≤ s.sign * (0:ℂ).re := h5.2
      rw [Complex.zero_re, mul_zero] at h6
      linarith
    have hf : X.extent s 0 < s.sign * v := by rw [hx0]; exact hs
    have hm : X.mark s v 0 = v := (((n29_3 X ha).2.2.2.2.2.1 s).2.2.2 v hs.le).1
    have h6 := Fi_Bv ha hf
    rwa [← mark_of_free ha hf, hm] at h6
  -- it is on the path, so it does not live
  obtain ⟨q, hq, hqe⟩ := Fi_mid ha hi hd hy
  have hex : s.sign * v ≤ X.extent s t := (le_extent_iff ha s t hs).2 ⟨q, hq, by
    rw [hqe, e1]; exact ⟨by simp, by simp⟩⟩
  refine h.not_alive le_rfl hex ⟨fun q => s.sign * u (X.cap t - q), ?_, fun q hq => ?_⟩
  · exact continuousOn_const.mul (hu.1.comp (continuousOn_const.sub continuousOn_id) fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hq' : (X.cap t : ℝ) - q ∈ Icc (0:ℝ) (X.cap t) := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hx with h1 | h1
    · have h2 := CaraR.neg_of_isRealRevSol hu hκ h1
      have h3 := h2 _ ⟨hκ, le_rfl⟩
      have h4 := h2 _ hq'
      rw [← hv] at h3
      exact mul_pos_of_neg_of_neg (by by_contra h5; exact absurd hs (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h5) h3.le))) h4
    · have h2 := CaraR.pos_of_isRealRevSol hu hκ h1
      have h3 := h2 _ ⟨hκ, le_rfl⟩
      have h4 := h2 _ hq'
      rw [← hv] at h3
      exact mul_pos (pos_of_mul_pos_left hs h3.le) h4
  · have h1 := LoewnerAlgebra.timeRev_eq (u := fun r => (u r : ℂ)) (A := bdr X d t) (a := ((y - d t : ℝ) : ℂ)) (c := -1) (T := X.cap t)
      (Complex.continuous_ofReal.comp_continuousOn hu.1) (fun r hr => Complex.ofReal_ne_zero.2 (hu.2 r hr).1) (fun r hr => by
        have h2 := congrArg (fun z : ℝ => (z : ℂ)) (hu.2 r hr).2
        refine h2.trans ?_
        have h3 : ((∫ s in (0:ℝ)..r, 2 / u s : ℝ) : ℂ) = ∫ s in (0:ℝ)..r, (2:ℂ) / (u s : ℂ) := by
          rw [← intervalIntegral.integral_ofReal]; congr 1; funext s; push_cast; rfl
        rw [Complex.ofReal_sub, Complex.ofReal_sub, h3]; ring) hq
    have h3 : ((∫ s in (0:ℝ)..q, 2 / u (X.cap t - s) : ℝ) : ℂ) = ∫ s in (0:ℝ)..q, (2:ℂ) / (u (X.cap t - s) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; congr 1; funext s; push_cast; rfl
    have h4 : bdr X d t (X.cap t - q) - bdr X d t (X.cap t) = w q := by
      show w (X.cap t - (X.cap t - q)) - w (X.cap t) - (w (X.cap t - X.cap t) - w (X.cap t)) = w q
      rw [sub_sub_cancel, sub_self, h.z]; ring
    rw [← h3, h4] at h1
    have h5 : u (X.cap t - q) = v - w q + ∫ s in (0:ℝ)..q, 2 / u (X.cap t - s) := by
      have h6 : ((u (X.cap t - q) : ℝ) : ℂ) = ((v - w q + ∫ s in (0:ℝ)..q, 2 / u (X.cap t - s) : ℝ) : ℂ) := by
        rw [h1]; push_cast; ring
      exact_mod_cast h6
    have h7 : (∫ r in (0:ℝ)..q, 2 / (s.sign * u (X.cap t - r))) = s.sign * ∫ r in (0:ℝ)..q, 2 / u (X.cap t - r) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext r
      rcases sign_or s with h8 | h8 <;> rw [h8]
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, div_neg, neg_one_mul]
    show s.sign * u (X.cap t - q) = s.sign * v - s.sign * w q + ∫ r in (0:ℝ)..q, 2 / (s.sign * u (X.cap t - r))
    rw [h7, h5]; ring

/-- **The time of a point between the edges.** -/
theorem exists_hit (hy : y ∈ Ioo (X.edge .left t) (X.edge .right t)) (hyd : y ≠ d t) :
    ∃ r ∈ Ioo 0 t, Fi X t y = X.η r ∧ realHitTime (bdr X d t) (y - d t) = ENNReal.ofReal (X.cap t - X.cap r) := by
  have hV := bdr_cont ha hi hd t
  have h1 := at_free ha hi hd hy hyd
  have hf : realHitTime (bdr X d t) (y - d t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hlt : realHitTime (bdr X d t) (y - d t) < ENNReal.ofReal (X.cap t) := by
    rcases lt_or_gt_of_ne hyd with h | h
    · obtain ⟨y', h2, h3⟩ := exists_between hy.1
      exact (hit_lt_left hV (x' := y' - d t) (by linarith) (by rw [bdr_zero]; linarith) hf).trans_le
        (at_free ha hi hd ⟨h2, h3.trans hy.2⟩ (h3.trans h).ne)
    · obtain ⟨y', h2, h3⟩ := exists_between hy.2
      exact (hit_lt_right hV (x' := y' - d t) (by linarith) (by rw [bdr_zero]; linarith) hf).trans_le
        (at_free ha hi hd ⟨hy.1.trans h2, h3⟩ (h.trans h2).ne')
  have hθ := (ENNReal.ofReal_toReal hf).symm
  set θ := (realHitTime (bdr X d t) (y - d t)).toReal with hθd
  have h0 : 0 < θ := hit_pos hV (by rw [bdr_zero]; exact sub_ne_zero.2 hyd) hθ
  have h2 : θ < X.cap t := by rw [hθ] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 hlt
  obtain ⟨r, hr, he⟩ := exists_time ha (T := t) (u := X.cap t - θ) ⟨by linarith, by linarith⟩
  have hh : realHitTime (bdr X d t) (y - d t) = ENNReal.ofReal (X.cap t - X.cap r) := by rw [hθ, ← he, sub_sub_cancel]
  refine ⟨r, ⟨pos_iff_ne_zero.2 fun e => ?_, lt_of_le_of_ne hr fun e => ?_⟩, at_hit ha hi hd hr hyd hh, hh⟩
  · rw [e, cap_zero ha, NNReal.coe_zero] at he; linarith
  · rw [e] at he; linarith

omit hd in
theorem lt_of_hit {r r' : ℝ≥0} (hr' : r' < t) (h : ENNReal.ofReal (X.cap t - X.cap r) < ENNReal.ofReal (X.cap t - X.cap r')) : r' < r := by
  have hm := cap_strict ha hi
  have h1 : (X.cap r' : ℝ) < X.cap t := by exact_mod_cast hm hr'
  have h2 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h
  exact hm.lt_iff_lt.1 (by exact_mod_cast (show (X.cap r' : ℝ) < X.cap r by linarith))

end

end IGBlueprint.Lib.N79_1RulPstVal.Por

namespace IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N29_8Fin (Fi)

/-- **`PathOrder`.** -/
theorem pathOrder : PathOrder := by
  intro X d t ha hi hd _
  refine ⟨fun y hy hyd => ?_, fun y y' h1 h2 h3 s hs u hu es eu => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · obtain ⟨r, hr, e, -⟩ := Por.exists_hit ha hi hd hy hyd
    exact ⟨r, hr, e⟩
  · obtain ⟨r, hr, e, k⟩ := Por.exists_hit ha hi hd ⟨h1, h2.trans h3⟩ (h2.trans h4).ne
    obtain ⟨r', hr', e', k'⟩ := Por.exists_hit ha hi hd ⟨h1.trans h2, h3⟩ h4.ne
    rw [hi (es.symm.trans e), hi (eu.symm.trans e')]
    refine Por.lt_of_hit ha hi hr.2 ?_
    rw [← k, ← k']
    exact Por.hit_lt_left (Por.bdr_cont ha hi hd t) (by linarith) (by rw [Por.bdr_zero]; linarith) (by rw [k']; exact ENNReal.ofReal_ne_top)
  · obtain ⟨r, hr, e, k⟩ := Por.exists_hit ha hi hd ⟨h1, h2.trans h3⟩ h4.ne'
    obtain ⟨r', hr', e', k'⟩ := Por.exists_hit ha hi hd ⟨h1.trans h2, h3⟩ (h4.trans h2).ne'
    rw [hi (es.symm.trans e), hi (eu.symm.trans e')]
    refine Por.lt_of_hit ha hi hr'.2 ?_
    rw [← k, ← k']
    exact Por.hit_lt_right (Por.bdr_cont ha hi hd t) (by linarith) (by rw [Por.bdr_zero]; linarith) (by rw [k]; exact ENNReal.ofReal_ne_top)

end IGBlueprint.Lib.N79_1RulPstVal
