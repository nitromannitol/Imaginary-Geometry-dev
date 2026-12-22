import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N24_5H

/-!
# Node 34.5, step `TipStep`: the tip of the ray is the contour at each time of increase

At a time `t` after which the level increases, the contour enters the domain of the level at `t` at times close to `t`
(`enters`), and there it is in a small neighbourhood of the tip, since the removed part of the disk is small (`near_tip`).
A time before which the level increases is a limit of such times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N21_3

/-- A point which is not close to the circle point `a` is joined to the origin by a segment not close to `a`. -/
theorem far_mem {K : Set ℂ} {a w : ℂ} {ε : ℝ} (ha : ‖a‖ = 1) (hK : K ⊆ ball a ε) (hw : w ∈ D) (hwa : w ∉ ball a (2 * ε)) :
    w ∈ connectedComponentIn (D \ K) 0 := by
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hs : segment ℝ 0 w ⊆ D \ K := fun p hp => by
    refine ⟨(convex_ball (0 : ℂ) 1).segment_subset h0 hw hp, fun hpK => ?_⟩
    rw [segment_eq_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have h1 := hK hpK
    simp only [smul_zero, zero_add] at h1
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm, not_lt] at hwa
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have h2 : ‖w - r • w‖ = (1 - r) * ‖w‖ := by
      rw [show w - r • w = (1 - r) • w by rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (by linarith [hr.2])]
    have h3 : ‖r • w‖ = r * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
    have h4 : ‖a‖ - ‖r • w‖ ≤ ‖r • w - a‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h5 : ‖w - a‖ ≤ ‖w - r • w‖ + ‖r • w - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [hr.1, hr.2, norm_nonneg w]
  exact (convex_segment (0 : ℂ) w).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ 0 w) hs
    (right_mem_segment ℝ 0 w)

variable {e : Inward} {X : PlaneRay}

theorem eta_cont (hX : X.generated) : Continuous X.η := N24_5.continuous_η_of_generated hX

/-- **The removed part is close to the tip.** -/
theorem near_tip (hX : X.generated) (s : ℝ) {N : Set Sph} (hN : N ∈ 𝓝 (pt (X.η s))) :
    ∃ δ > 0, ∀ s' ∈ Ioc s (s + δ), ∀ w ∈ D, X.inv s (pt w) ∉ N →
      ∃ z ∈ D, X.inv s (pt w) = X.inv s' (pt z) := by
  obtain ⟨-, -, -, hg⟩ := hX (s + 1)
  obtain ⟨-, ⟨⟨h1, -⟩, -⟩, h3, h4⟩ := hg s (by linarith)
  have st0 := h4 0 (by simp)
  have ha : (X.inward s).tip 0 = cis ((X.inward s).W 0) := N23_1.radialTip_at_zero st0.1
  set a := (X.inward s).tip 0 with hadef
  have ha1 : ‖a‖ = 1 := by rw [ha]; unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have haD : a ∈ closure D := by
    show a ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, ha1]
  have hv : X.inv s (pt a) = pt (X.η s) := by
    have := st0.2.1
    simpa using this
  have hc : ContinuousOn (fun z : ℂ => X.inv s (pt z)) (closure D) :=
    h1.2.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      map_mem_closure OnePoint.continuous_coe hz fun z hz => mem_image_of_mem pt hz
  have h5 := hc a haD
  rw [ContinuousWithinAt, hv] at h5
  obtain ⟨ε, hε, h6⟩ := Metric.mem_nhdsWithin_iff.1 (h5 hN)
  have hT : (0 : ℝ≥0) ∈ {t : ℝ≥0 | s + t ≤ s + 1} := by simp
  obtain ⟨ρ, hρ, h7⟩ := Metric.mem_nhdsWithin_iff.1 (h3 0 hT (ball_mem_nhds _ (half_pos hε)))
  refine ⟨min (ρ / 2) 1, by positivity, fun s' hs' w hw hwN => ?_⟩
  have hs1 : s' - s ≤ ρ / 2 := by linarith [hs'.2, min_le_left (ρ / 2) 1]
  have hs2 : s' - s ≤ 1 := by linarith [hs'.2, min_le_right (ρ / 2) 1]
  set t : ℝ≥0 := ⟨s' - s, by linarith [hs'.1]⟩ with ht
  have htv : (t : ℝ) = s' - s := rfl
  have hst : s + t = s' := by rw [htv]; ring
  have st := h4 t (by rw [hst]; linarith)
  have hK : (X.inward s).tip '' Icc 0 t ⊆ ball a (ε / 2) := by
    rintro _ ⟨r, hr, rfl⟩
    have hr' : (r : ℝ) ≤ t := hr.2
    refine h7 ⟨?_, ?_⟩
    · rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg r.coe_nonneg]
      linarith
    · show s + r ≤ s + 1
      linarith
  have hw' : w ∈ (X.inward s).dom t := by
    have h8 : (X.inward s).dom t = connectedComponentIn (D \ (X.inward s).tip '' Icc 0 t) 0 := st.1.2.2.2.2.2
    rw [h8]
    refine far_mem ha1 hK hw fun h9 => hwN (h6 ⟨?_, subset_closure hw⟩)
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h9
  obtain ⟨z, hz, h9⟩ := st.1.2.2.1.surjOn hw'
  refine ⟨z, hz, ?_⟩
  rw [← hst, st.2.2 z (subset_closure hz)]
  exact congrArg (fun q => X.inv s (pt q)) h9.symm

/-- After an increase of the level the contour has been in the earlier domain. -/
theorem enters (he : e.chain) {t t' : ℝ} (ht' : t' ∈ e.I) (h : t < t') (hA : e.A t < e.A t') :
    ∃ r ∈ Ioc t t', e.η r ∈ points (e.U (e.A t)) ∧ e.η r ∉ points (e.U (e.A t')) := by
  obtain ⟨⟨-, hI, -, -, -, -, -, hU⟩, -, -, hF, -⟩ := he
  have ht : t ∈ e.I := hI t' ht' h.le
  have e1 := (hU t ht).2
  have e2 := (hU t' ht').2
  unfold Inward.survivor at e1 e2
  by_contra hc
  push Not at hc
  have h3 : ∀ r ∈ Iic t', e.η r ∉ points (e.U (e.A t)) := fun r hr h1 => by
    rcases le_or_gt r t with h2 | h2
    · rw [e1] at h1
      exact connectedComponentIn_subset _ _ h1 ⟨r, h2, rfl⟩
    · have h4 := hc r ⟨h2, hr⟩ h1
      rw [e2] at h4
      exact connectedComponentIn_subset _ _ h4 ⟨r, hr, rfl⟩
  have h0 : (0 : ℂ) ∈ points (e.U (e.A t)) := by
    rw [e1]
    refine mem_connectedComponentIn ?_
    rintro ⟨r, hr, h1⟩
    exact (hU r (hI t ht hr)).1 h1
  have h4 : points (e.U (e.A t)) = points (e.U (e.A t')) := by
    refine Subset.antisymm ?_ ?_
    · have hp : IsPreconnected (points (e.U (e.A t))) := by rw [e1]; exact isPreconnected_connectedComponentIn
      rw [e2]
      refine hp.subset_connectedComponentIn h0 ?_
      rintro z hz ⟨r, hr, rfl⟩
      exact h3 r hr hz
    · rw [e1, e2]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h.le)))
  have h5 : e.U (e.A t) = e.U (e.A t') := TopologicalSpace.Opens.ext h4
  have h6 := hF (e.A t)
  rw [h5] at h6
  exact hA.ne (lvl_eq h6 (hF (e.A t')))

theorem invert_invol {z : ℂ} (hz : z ≠ 0) : invert (invert (pt z)) = pt z := by
  rw [invert_pt, ite_eq_right hz, invert_pt, ite_eq_right (inv_ne_zero hz), inv_inv]

theorem invert_z : invert (pt 0) = pole := by rw [invert_pt, ite_eq_left rfl]

/-- The two sides are continuous. -/
theorem sides_cont (he : e.chain) (hX : X.generated) {t : ℝ} (ht : t ∈ e.I) :
    ContinuousAt (fun r => invert (pt (e.η r))) t ∧ ContinuousAt (fun r => pt (X.η (e.A r))) t := by
  have hn := he.1.1.mem_nhds ht
  exact ⟨continuous_invPt.continuousAt.comp (he.1.2.2.1.continuousAt hn),
    (OnePoint.continuous_coe.comp (eta_cont hX)).continuousAt.comp (he.1.2.2.2.2.1.continuousAt hn)⟩

/-- **The tip at a time after which the level increases.** -/
theorem tip_right (he : e.chain) (hX : X.generated) (hi : e.inverts X) {t : ℝ} (ht : t ∈ e.I)
    (h : ∀ r ∈ e.I, t < r → e.A t < e.A r) : invert (pt (e.η t)) = pt (X.η (e.A t)) := by
  by_contra hne
  obtain ⟨N₁, N₂, o1, o2, m1, m2, hd⟩ := t2_separation hne
  obtain ⟨δ, hδ, h1⟩ := near_tip hX (e.A t) (o2.mem_nhds m2)
  have hn := he.1.1.mem_nhds ht
  have h2 : ∀ᶠ r in 𝓝 t, e.A r < e.A t + δ := (he.1.2.2.2.2.1.continuousAt hn).eventually_lt_const (by linarith)
  obtain ⟨b, hb, h3⟩ := Metric.eventually_nhds_iff_ball.1 ((h2.and hn).and ((sides_cont he hX ht).1.eventually (o1.mem_nhds m1)))
  have hin : ∀ r ∈ Icc t (t + b / 2), r ∈ ball t b := fun r hr => by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
  have htt : t < t + b / 2 := by linarith
  obtain ⟨⟨a1, a2⟩, -⟩ := h3 _ (hin (t + b / 2) ⟨htt.le, le_rfl⟩)
  have hA := h _ a2 htt
  obtain ⟨r, hr, b1, b2⟩ := enters he a2 htt hA
  have b3 := (h3 r (hin r ⟨hr.1.le, hr.2⟩)).2
  have hr0 : e.η r ≠ 0 := (he.1.2.2.2.2.2.2.2 r (he.1.2.1 _ a2 hr.2)).1
  obtain ⟨_, ⟨w, hw, rfl⟩, h4⟩ := (he.2.2.2.1 (e.A t)).1.2.2.1.surjOn (mem_image_of_mem pt b1)
  have key : ∀ s, ∀ z ∈ D, invert (X.inv s (pt z)) = e.f s (pt z) := hi.2.2
  have hback : ∀ s, ∀ z ∈ D, invert (e.f s (pt z)) = X.inv s (pt z) := fun s z hz => by
    rw [← key s z hz]
    generalize X.inv s (pt z) = y
    induction y using OnePoint.rec with
    | infty => show invert (pt 0) = _; exact invert_z
    | coe y =>
      by_cases hy : y = 0
      · subst hy
        show invert (invert (pt 0)) = pt 0
        rw [invert_z]; rfl
      · exact invert_invol hy
  have h5 : X.inv (e.A t) (pt w) = invert (pt (e.η r)) := by rw [← hback _ w hw, h4]
  obtain ⟨z, hz, h6⟩ := h1 _ ⟨hA, a1.le⟩ w hw (by rw [h5]; exact fun h7 => disjoint_left.1 hd b3 h7)
  have h7 : e.f (e.A (t + b / 2)) (pt z) = pt (e.η r) := by
    rw [← key _ z hz, ← h6, h5, invert_invol hr0]
  obtain ⟨y, hy, h8⟩ := (he.2.2.2.1 (e.A (t + b / 2))).1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  rw [h7] at h8
  exact b2 (OnePoint.coe_injective h8 ▸ hy)

/-- **Step 4: the tips.** -/
theorem tipStep : TipStep := by
  intro e X he hX _ hi
  refine ⟨hi, fun t ⟨ht, hinc⟩ => ?_⟩
  obtain ⟨-, hI, -, -, hAc, hAm, -, -⟩ := he.1
  by_cases hr : ∀ r ∈ e.I, t < r → e.A t < e.A r
  · exact tip_right he hX hi ht hr
  push Not at hr
  obtain ⟨v, hv, htv, hv'⟩ := hr
  have hl : ∀ u < t, e.A u < e.A t := fun u hu => by
    refine lt_of_le_of_ne (hAm (hI t ht hu.le) ht hu.le) fun h => hinc ⟨u, hI t ht hu.le, v, hv, hu, htv, ?_⟩
    exact h.trans (le_antisymm (hAm ht hv htv.le) hv')
  have key : ∀ b < t, ∃ r ∈ Ico b t, invert (pt (e.η r)) = pt (X.η (e.A r)) := fun b hb => by
    obtain ⟨s, h1, h2⟩ := exists_between (hl b hb)
    have hsub : Icc b t ⊆ e.I := fun r hr => hI t ht hr.2
    have hc : IsCompact (Icc b t ∩ e.A ⁻¹' Iic s) :=
      isCompact_Icc.of_isClosed_subset ((hAc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨r, ⟨hr, hrs⟩, hmax⟩ := hc.exists_isGreatest ⟨b, ⟨le_rfl, hb.le⟩, h1.le⟩
    have hrs : e.A r ≤ s := hrs
    have hrt : r < t := lt_of_le_of_ne hr.2 fun h => by rw [h] at hrs; linarith
    refine ⟨r, ⟨hr.1, hrt⟩, tip_right he hX hi (hsub hr) fun q hq hrq => ?_⟩
    rcases le_or_gt q t with h3 | h3
    · by_contra h4
      exact absurd (hmax ⟨⟨hr.1.trans hrq.le, h3⟩, (not_lt.1 h4).trans hrs⟩) (not_le.2 hrq)
    · exact lt_of_le_of_lt hrs (h2.trans_le (hAm ht hq h3.le))
  obtain ⟨c1, c2⟩ := sides_cont he hX ht
  refine tendsto_nhds_unique_of_frequently_eq c1 c2 (Filter.frequently_iff.2 fun {V} hV => ?_)
  obtain ⟨b, hb, h1⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r, hr, h2⟩ := key (t - b / 2) (by linarith)
  refine ⟨r, h1 ?_, h2⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2]

end IGBlueprint.Lib.N34_5Fin
