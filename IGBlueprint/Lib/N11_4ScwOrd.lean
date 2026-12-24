import IGBlueprint.Lib.N11_4TfrSid

/-! # Node 11.4, the middle of a walk: a gate which does not separate the launch point from the goal has both rails on one side

`same_side`: Jordan curve of the middle arc of the gate and the segment of the line between its ends. If `0` lies inside this segment, the points of the half plane near
`0` are inside the curve, and those near the pole outside. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

/-- Points of a set near the pole are not bounded. -/
theorem not_bdd {S : Set Sph} (hs : S ⊆ half) (h : pole ∈ closure S) : ¬ Bornology.IsBounded (value '' S) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h1 : S ⊆ pt '' Metric.closedBall (0 : ℂ) R := fun p hp => ⟨value p, hR ⟨p, hp, rfl⟩, N17_2Chart.pt_value (half_fin (hs hp))⟩
  obtain ⟨z, -, e⟩ := closure_minimal h1 hK h
  exact OnePoint.coe_ne_infty _ e

/-- **Both ends of a crosscut which does not separate `0` from the pole lie on one side of `0`.** -/
theorem same_side {g : Gate} (gc : ContinuousOn g withRails) (gi : InjOn g withRails) (gm : MapsTo g rect half) {S : Set Sph} (hS : IsPreconnected S)
    (hs : S ⊆ half \ g '' transverse) (h0 : pt 0 ∈ closure S) (h1 : pole ∈ closure S) {y₀ y₁ : ℝ} (e₀ : g 0 = realPt y₀) (e₁ : g Complex.I = realPt y₁)
    (n₀ : y₀ ≠ 0) (n₁ : y₁ ≠ 0) : 0 < y₀ * y₁ := by
  by_contra hneg
  have hneg : y₀ * y₁ < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero n₀ n₁)
  have tm : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * Complex.I ∈ transverse := fun s hs => ⟨⟨by simp, by simpa using hs⟩, by simp⟩
  have fin : ∀ s ∈ Icc (0 : ℝ) 1, g ((s : ℂ) * Complex.I) ≠ pole := fun s hs => by
    rcases eq_or_ne s 0 with rfl | k
    · simp only [Complex.ofReal_zero, zero_mul, e₀]; exact OnePoint.coe_ne_infty _
    rcases eq_or_ne s 1 with rfl | k'
    · simp only [Complex.ofReal_one, one_mul, e₁]; exact OnePoint.coe_ne_infty _
    exact half_fin (gm ⟨by simp, by simpa using ⟨lt_of_le_of_ne hs.1 k.symm, lt_of_le_of_ne hs.2 k'⟩⟩)
  set u : ℝ → ℂ := fun s => value (g ((s : ℂ) * Complex.I)) with hu
  have ue : ∀ s ∈ Icc (0 : ℝ) 1, g ((s : ℂ) * Complex.I) = pt (u s) := fun s hs => (N17_2Chart.pt_value (fin s hs)).symm
  have ty : ∀ s t : ℝ, (s : ℂ) * Complex.I = (t : ℂ) * Complex.I → s = t := fun s t h =>
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  have hu' : IsArcFrom u y₀ y₁ := by
    refine ⟨?_, fun s hs t ht e => ty s t (gi (trans_sub (tm s hs)) (trans_sub (tm t ht)) (by rw [ue s hs, ue t ht]; exact congrArg pt e)), ?_, ?_⟩
    · exact (N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp
        (gc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun s hs => trans_sub (tm s hs)) fin
    · show value (g _) = _
      rw [Complex.ofReal_zero, zero_mul, e₀]; rfl
    · show value (g _) = _
      rw [Complex.ofReal_one, one_mul, e₁]; rfl
  have hy : y₀ ≠ y₁ := fun e => by rw [e] at hneg; exact absurd hneg (not_lt.2 (mul_self_nonneg _))
  set v : ℝ → ℂ := fun s => ((y₀ + s * (y₁ - y₀) : ℝ) : ℂ) with hv
  have hv' : IsArcFrom v y₀ y₁ := by
    refine ⟨(Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn, fun s _ t _ e => ?_, by simp [hv], by simp [hv]⟩
    have := Complex.ofReal_injective e
    exact mul_right_cancel₀ (sub_ne_zero.2 hy.symm) (add_left_cancel this)
  have ui : ∀ s ∈ Icc (0 : ℝ) 1, (u s).im = 0 → s = 0 ∨ s = 1 := by
    intro s hs h
    by_contra k
    push Not at k
    exact (half_im (gm (x := (s : ℂ) * Complex.I) ⟨by simp, by simpa using ⟨lt_of_le_of_ne hs.1 k.1.symm, lt_of_le_of_ne hs.2 k.2⟩⟩)).ne' h
  have huv : arc u ∩ arc v ⊆ {(y₀ : ℂ), (y₁ : ℂ)} := by
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
    rcases ui s hs (by rw [← e]; exact Complex.ofReal_im _) with rfl | rfl
    · exact Or.inl hu'.2.2.1
    · exact Or.inr hu'.2.2.2
  have hJ := isJordanCurve_arc_union hu' hv' huv
  set J := arc u ∪ arc v with hJdef
  have va : ∀ z ∈ arc v, z.im = 0 := by rintro _ ⟨s, _, rfl⟩; exact Complex.ofReal_im _
  have zJ : (0 : ℂ) ∈ J := by
    refine Or.inr ⟨y₀ / (y₀ - y₁), ?_, ?_⟩
    · rcases lt_or_gt_of_ne n₀ with k | k
      · have k' : 0 < y₁ := by by_contra h; exact absurd hneg (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos k.le (not_lt.1 h)))
        exact ⟨div_nonneg_of_nonpos k.le (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      · have k' : y₁ < 0 := by by_contra h; exact absurd hneg (not_lt.2 (mul_nonneg k.le (not_lt.1 h)))
        exact ⟨div_nonneg k.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · have h := sub_ne_zero.2 hy
      show ((y₀ + y₀ / (y₀ - y₁) * (y₁ - y₀) : ℝ) : ℂ) = 0
      rw [show y₀ + y₀ / (y₀ - y₁) * (y₁ - y₀) = 0 by field_simp; ring, Complex.ofReal_zero]
  have zu : (0 : ℂ) ∉ arc u := by
    rintro ⟨s, hs, e⟩
    rcases ui s hs (by rw [e]; rfl) with rfl | rfl
    · rw [hu'.2.2.1] at e; exact n₀ (by exact_mod_cast e)
    · rw [hu'.2.2.2] at e; exact n₁ (by exact_mod_cast e)
  have uc : IsClosed (arc u) := (isCompact_Icc.image_of_continuousOn hu'.1).isClosed
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 uc.isOpen_compl 0 zu
  have dis := disjoint_left.1 (disjoint_jordanIn_jordanOut J)
  -- the lower half plane is outside
  have low : {z : ℂ | z.im < 0} ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (convex_halfSpace_im_lt 0).isPreconnected ?_ ?_
    · rintro z hz (h | h)
      · obtain ⟨s, hs, rfl⟩ := h
        by_cases k : s = 0 ∨ s = 1
        · rcases k with rfl | rfl
          · rw [mem_ofPred_eq, hu'.2.2.1, Complex.ofReal_im] at hz; exact lt_irrefl _ hz
          · rw [mem_ofPred_eq, hu'.2.2.2, Complex.ofReal_im] at hz; exact lt_irrefl _ hz
        · push Not at k
          exact lt_asymm hz (half_im (gm (x := (s : ℂ) * Complex.I) ⟨by simp, by simpa using ⟨lt_of_le_of_ne hs.1 k.1.symm, lt_of_le_of_ne hs.2 k.2⟩⟩))
      · exact absurd (va z h) (ne_of_lt hz)
    · intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have := hR (show (⟨0, -(|R| + 1)⟩ : ℂ) ∈ {z : ℂ | z.im < 0} by show -(|R| + 1) < 0; linarith [abs_nonneg R])
      rw [mem_closedBall_zero_iff] at this
      have h2 := (Complex.abs_im_le_norm _).trans this
      simp only [abs_neg] at h2
      rw [abs_of_pos (by linarith [abs_nonneg R] : (0 : ℝ) < |R| + 1)] at h2
      linarith [le_abs_self R]
  -- near `0` the upper half plane is inside
  have hub : IsPreconnected ({z : ℂ | 0 < z.im} ∩ Metric.ball 0 ε) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have up : {z : ℂ | 0 < z.im} ∩ Metric.ball 0 ε ⊆ jordanIn J := by
    have hsub : {z : ℂ | 0 < z.im} ∩ Metric.ball 0 ε ⊆ Jᶜ := by
      rintro z ⟨h1, h2⟩ (h | h)
      · exact hεu h2 h
      · exact absurd (va z h) (ne_of_gt h1)
    refine (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hub (disjoint_left.2 hsub)).resolve_right fun hO => ?_
    obtain ⟨z, hz, zi⟩ := mem_closure_iff.1 (mem_closure_jordanIn hJ zJ) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    rcases lt_trichotomy z.im 0 with k | k | k
    · exact dis zi (low k)
    · have hc : z ∈ closure {z : ℂ | z.im < 0} := by rw [Complex.closure_setOfPred_im_lt]; exact k.le
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hc _ (isOpen_jordanIn hJ) zi
      exact dis hw (low hw')
    · exact dis zi (hO ⟨k, hz⟩)
  -- the connected set
  have hp : pole ∉ half := N17_2Comp.pole_not_mem_half
  have oS : value '' S ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (hS.image _ ((N10_8Fin.Wc.value_cont hp).mono (hs.trans sdiff_subset))) ?_
      (not_bdd (hs.trans sdiff_subset) h1)
    rintro _ ⟨p, hp, rfl⟩ (h | h)
    · obtain ⟨s, h, e⟩ := h
      exact (hs hp).2 ⟨_, tm s h, by rw [ue s h, e, N17_2Chart.pt_value (half_fin (hs hp).1)]⟩
    · exact (half_im (hs hp).1).ne' (va _ h)
  obtain ⟨p, ⟨z, hz, rfl⟩, hpS⟩ := mem_closure_iff.1 h0 _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ε)))
    ⟨0, Metric.mem_ball_self hε, rfl⟩
  exact dis (up ⟨half_im (hs hpS).1, hz⟩) (oS ⟨_, hpS, rfl⟩)

end IGBlueprint.Lib.N11_4Scw
