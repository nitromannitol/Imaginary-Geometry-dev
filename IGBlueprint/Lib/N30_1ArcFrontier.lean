import IGBlueprint.Lib.N30_1InteriorSlit

/-! A simple arc has empty planar interior. Removing it from an open set preserves the
closure and adds its trace to the frontier when the arc lies in that closure. -/

set_option autoImplicit false

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc arcInt)

namespace IGBlueprint.Lib.N30_1ArcFrontier

private theorem isPreconnected_punctured_ball (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball p r \ {p}) := by
  let e : ℂ → ℂ := fun z => p + (r : ℂ) * z
  have hEq : e '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} = ball p r \ {p} := by
    ext x
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ≠ 0 := norm_pos_iff.mp hz.1
      refine ⟨?_, fun h => mul_ne_zero hr' hz' (by simpa [e] using mem_singleton_iff.mp h)⟩
      change dist (p + (r : ℂ) * z) p < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left hz.2 hr
    · rintro ⟨hx, hn⟩
      refine ⟨(x - p) / (r : ℂ), ⟨?_, ?_⟩, ?_⟩
      · exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hn) hr')
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
        simpa only [← dist_eq_norm] using mem_ball.mp hx
      · dsimp [e]
        field_simp [hr']
        ring
  rw [← hEq]
  exact (N30_1InteriorSlit.isConnected_round_collar le_rfl zero_lt_one).isPreconnected.image e
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

/-- A punctured disk cannot lie around an interior point of a simple arc, since the arc on
either side of that point would separate it. -/
theorem interior_arc_eq_empty {w : ℝ → ℂ} (hc : ContinuousOn w (Icc 0 1))
    (hi : InjOn w (Icc 0 1)) : interior (arc w) = ∅ := by
  have hcl : arc w ⊆ closure (arcInt w) := by
    rintro p ⟨t, ht, rfl⟩
    have ht' : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    exact ((hc t ht).mono Ioo_subset_Icc_self).mem_closure_image ht'
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨_, hwi, ⟨t, ht, rfl⟩⟩ := mem_closure_iff.mp (hcl (interior_subset hp)) _ isOpen_interior hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hwi)
  let L := w '' Icc 0 t
  let R := w '' Icc t 1
  let U := ball (w t) r ∩ Lᶜ
  let V := ball (w t) r ∩ Rᶜ
  let B := ball (w t) r \ {w t}
  have hL := (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl ht.2.le))).isClosed
  have hR := (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc ht.1.le le_rfl))).isClosed
  have hcov : ball (w t) r ⊆ L ∪ R := by
    rw [show L ∪ R = arc w by rw [← image_union, Icc_union_Icc_eq_Icc ht.1.le ht.2.le]]
    exact hball
  have hdis : Disjoint U V := by
    exact disjoint_left.mpr (fun x hx hy => (hcov hx.1).elim hx.2 hy.2)
  have hsub : B ⊆ U ∪ V := by
    intro x hx
    by_cases hxL : x ∈ L
    · refine Or.inr ⟨hx.1, ?_⟩
      rintro ⟨b, hb, he⟩
      obtain ⟨a, ha, ha'⟩ := hxL
      have hab := hi ⟨ha.1, ha.2.trans ht.2.le⟩ ⟨ht.1.le.trans hb.1, hb.2⟩ (ha'.trans he.symm)
      have hbt : b = t := hb.1.antisymm' (hab ▸ ha.2)
      exact hx.2 (mem_singleton_iff.mpr (he.symm.trans (congrArg w hbt)))
    · exact Or.inl ⟨hx.1, hxL⟩
  have hpiece : ∀ s ∈ Ioo 0 1, w s ∈ ball (w t) r → s ≠ t → w s ∈ B :=
    fun s hs hb hn => ⟨hb, fun he => hn (hi (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      (mem_singleton_iff.mp he))⟩
  have htL : t ∈ closure (Ioo (0 : ℝ) t) := by
    rw [closure_Ioo ht.1.ne]
    exact right_mem_Icc.mpr ht.1.le
  have htR : t ∈ closure (Ioo t (1 : ℝ)) := by
    rw [closure_Ioo ht.2.ne]
    exact left_mem_Icc.mpr ht.2.le
  have hLeft : w t ∈ closure (w '' Ioo 0 t) :=
    ((hc t (Ioo_subset_Icc_self ht)).mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl ht.2.le))).mem_closure_image htL
  have hRight : w t ∈ closure (w '' Ioo t 1) :=
    ((hc t (Ioo_subset_Icc_self ht)).mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc ht.1.le le_rfl))).mem_closure_image htR
  obtain ⟨_, haB, ⟨a, ha, rfl⟩⟩ := mem_closure_iff.mp hLeft _ isOpen_ball (mem_ball_self hr)
  obtain ⟨_, hbB, ⟨b, hb, rfl⟩⟩ := mem_closure_iff.mp hRight _ isOpen_ball (mem_ball_self hr)
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans ht.2⟩
  have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hb.1, hb.2⟩
  have hab : w a ∈ B := hpiece a ha' haB ha.2.ne
  have hbb : w b ∈ B := hpiece b hb' hbB hb.1.ne'
  have haV : w a ∈ V := by
    refine ⟨haB, ?_⟩
    rintro ⟨y, hy, he⟩
    exact ha.2.not_ge ((hi ⟨ht.1.le.trans hy.1, hy.2⟩ (Ioo_subset_Icc_self ha') he) ▸ hy.1)
  have hbU : w b ∈ U := by
    refine ⟨hbB, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hb.1.not_ge ((hi ⟨hy.1, hy.2.trans ht.2.le⟩ (Ioo_subset_Icc_self hb') he) ▸ hy.2)
  have hBU := (isPreconnected_punctured_ball (w t) hr).subset_left_of_subset_union
    (isOpen_ball.inter hL.isOpen_compl) (isOpen_ball.inter hR.isOpen_compl) hdis hsub
    ⟨w b, hbb, hbU⟩
  exact disjoint_left.mp hdis (hBU hab) haV

/-- An open set minus a simple arc is dense in the original open set. -/
theorem closure_diff_arc {w : ℝ → ℂ} {U : Set ℂ} (hc : ContinuousOn w (Icc 0 1))
    (hi : InjOn w (Icc 0 1)) (hU : IsOpen U) : closure (U \ arc w) = closure U := by
  refine (closure_mono sdiff_subset).antisymm (closure_minimal ?_ isClosed_closure)
  intro x hx
  refine mem_closure_iff.mpr fun V hV hxV => ?_
  by_contra h
  have hVA : V ∩ U ⊆ arc w := fun z hz => by
    by_contra hzA
    exact h ⟨z, hz.1, hz.2, hzA⟩
  have hxA : x ∈ interior (arc w) := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset ((hV.inter hU).mem_nhds ⟨hxV, hx⟩) hVA)
  rw [interior_arc_eq_empty hc hi] at hxA
  exact hxA

/-- When the arc lies in the closure of the original region, the new frontier is the old
frontier together with the full arc. -/
theorem frontier_diff_arc {w : ℝ → ℂ} {U : Set ℂ} (hc : ContinuousOn w (Icc 0 1))
    (hi : InjOn w (Icc 0 1)) (hU : IsOpen U) (hw : arc w ⊆ closure U) :
    frontier (U \ arc w) = frontier U ∪ arc w := by
  rw [(hU.sdiff (isCompact_Icc.image_of_continuousOn hc).isClosed).frontier_eq,
    closure_diff_arc hc hi hU, hU.frontier_eq]
  ext x
  by_cases h : x ∈ arc w
  · simp [h, hw h]
  · simp [h]

end IGBlueprint.Lib.N30_1ArcFrontier
