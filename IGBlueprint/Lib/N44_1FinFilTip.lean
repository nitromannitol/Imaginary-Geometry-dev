import IGBlueprint.Lib.N44_1FinFilNet
import IGBlueprint.Lib.N29_5FinCell
import InteractingSLE.Spec.Sec7.Lemma77Lens

/-!
# Node 44.1, FillStep: a crosscut from the tips of two arms

For two arms with different feet `e`, `e'` there is an arc across the disc of radius two which consists of the last pieces of the two
prolonged arms and of a chord in a disc of radius `r < 1` (`tips`). There are feet on both sides of each chord of the circle
(`exists_foot`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc arcInt)
open InteractingSLE.Sec7 (isArcFrom_arcRev arc_arcRev isArcFrom_arcJoin arc_arcJoin)

theorem ell_swap (p q z : ℂ) : ell q p z = -ell p q z := by unfold ell; ring

theorem ell_two (p q z : ℂ) : ell (2 * p) (2 * q) (2 * z) = 4 * ell p q z := by
  unfold ell; simp; ring

/-- There are points of the circle on the positive side. -/
theorem exists_ell {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) : ∃ e : ℂ, ‖e‖ = 1 ∧ 0 < ell p q e := by
  have a := norm_sq p
  have b := norm_sq q
  rw [hp] at a; rw [hq] at b
  set x := q.re - p.re with hx
  set y := q.im - p.im with hy
  have hd : 0 < x ^ 2 + y ^ 2 := by
    by_contra hn
    have h1 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have h2 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hpq (Complex.ext (by linarith) (by linarith))
  set D := √(x ^ 2 + y ^ 2) with hD
  have hD0 : 0 < D := Real.sqrt_pos.2 hd
  have hDs : D ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hd.le
  refine ⟨⟨-y / D, x / D⟩, ?_, ?_⟩
  · have h1 := norm_sq ⟨-y / D, x / D⟩
    have h2 : (-y / D) ^ 2 + (x / D) ^ 2 = 1 := by field_simp; linarith
    simp only [h2] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1.symm
  · have h1 : ell p q ⟨-y / D, x / D⟩ = D - (p.im * x - p.re * y) := by
      unfold ell
      rw [← hx, ← hy]
      show (x / D - p.im) * x - (-y / D - p.re) * y = _
      field_simp
      linarith
    rw [h1]
    have h2 : (p.im * x - p.re * y) ^ 2 < D ^ 2 := by
      have h3 : p.re * x + p.im * y = -(x ^ 2 + y ^ 2) / 2 := by rw [hx, hy]; linear_combination (b - a) / 2
      have h4 : (p.im * x - p.re * y) ^ 2 + (p.re * x + p.im * y) ^ 2 = x ^ 2 + y ^ 2 := by linear_combination (x ^ 2 + y ^ 2) * a
      rw [h3] at h4
      rw [hDs]
      nlinarith [sq_pos_of_pos hd]
    linarith [lt_of_pow_lt_pow_left₀ 2 hD0.le h2]

variable {z : SeedList} {a : Side → ℕ → Curve}

theorem Split.radial {X B C : Set ℂ} {p q : ℂ} (h : Split 2 X B C (2 * p) (2 * q)) (hp : ‖p‖ = 1)
    (hX : ∀ t ∈ Ico (1 : ℝ) 2, t * p ∉ X) : p ∈ B := by
  have hc : Continuous fun t : ℝ => (t : ℂ) * p := Complex.continuous_ofReal.mul continuous_const
  have h1 : IsPreconnected ((fun t : ℝ => (t : ℂ) * p) '' Ico 1 2) := isPreconnected_Ico.image _ hc.continuousOn
  have h2 : (fun t : ℝ => (t : ℂ) * p) '' Ico 1 2 ⊆ ball 0 2 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, hp, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), mul_one]
    exact ht.2
  have h3 : 2 * p ∈ closure ((fun t : ℝ => (t : ℂ) * p) '' Ico 1 2) := by
    refine image_closure_subset_closure_image hc ⟨2, ?_, by push_cast; rfl⟩
    rw [closure_Ico (by norm_num)]; exact ⟨one_le_two, le_rfl⟩
  have h4 := (h.side h1 h2 (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hX t ht))).resolve_right fun h5 =>
    h.pC (closure_mono h5 h3)
  exact h4 ⟨1, ⟨le_rfl, one_lt_two⟩, by push_cast; exact one_mul p⟩

namespace Legs

variable (L : Legs z a)
include L

/-- **The feet are dense in the circle.** -/
theorem exists_foot {O : Set ℂ} (hO : IsOpen O) {e : ℂ} (he : ‖e‖ = 1) (heO : e ∈ O) : ∃ s i, cayley (a s i).finish ∈ O := by
  -- a point off the real line
  obtain ⟨f, hf, hfO, hfi⟩ : ∃ f : ℂ, ‖f‖ = 1 ∧ f ∈ O ∧ f.im ≠ 0 := by
    by_cases h : e.im = 0
    · have hc : Continuous fun θ : ℝ => e * Complex.exp (θ * Complex.I) := by fun_prop
      have h0 : (fun θ : ℝ => e * Complex.exp (θ * Complex.I)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
        hc.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds heO)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 h0
      set θ := min (δ / 2) 1
      have h1 : 0 < θ := lt_min (by linarith) one_pos
      have h2 : θ ≤ δ / 2 := min_le_left _ _
      have h3 : θ ≤ 1 := min_le_right _ _
      refine ⟨e * Complex.exp (θ * Complex.I), by rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul],
        hδ' (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h1]; linarith), ?_⟩
      rw [Complex.mul_im, h, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      have h4 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_gt_three])
      have h5 : e.re ≠ 0 := fun h6 => by
        have := norm_sq e
        rw [he, h, h6] at this; norm_num at this
      exact mul_ne_zero h5 h4.ne'
    · exact ⟨e, he, heO, h⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, cayley (realPt x) = f := by
    have h1 := N5_3Fin.ofRound_mem hf.le
    have h2 : cayley (N5_3Fin.ofRound f) = f := N5_3Fin.toRound_ofRound f
    rcases N5_3Fin.closed_half_cases h1 with h3 | ⟨v, hv, h3⟩
    · rw [h3] at h2
      have h4 : cayley pole = 1 := N5_3Fin.toRound_pole
      rw [h4] at h2
      rw [← h2] at hfi; exact (hfi Complex.one_im).elim
    · rcases hv.eq_or_lt with h4 | h4
      · refine ⟨v.re, ?_⟩
        have h5 : realPt v.re = N5_3Fin.ofRound f := by
          rw [h3]; exact congrArg pt (Complex.ext rfl (by simpa using h4))
        rw [h5, h2]
      · have h5 := norm_half (p := N5_3Fin.ofRound f) (h3 ▸ ⟨v, h4, rfl⟩)
        rw [h2, hf] at h5; exact (lt_irrefl _ h5).elim
  obtain ⟨s, hs⟩ : ∃ s : Side, realPt x ∈ s.physicalRay := by
    have hx0 : x ≠ 0 := fun h => by
      rw [← hx, N18_1Fin.im_real, h] at hfi; norm_num at hfi
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, x, (by show 0 < Side.left.sign * x; simpa [Side.sign] using h), rfl⟩
    · exact ⟨.right, x, (by show 0 < Side.right.sign * x; simpa [Side.sign] using h), rfl⟩
  have h1 : ContinuousWithinAt cayley (closure half) (realPt x) := N5_3Fin.continuousOn_toRound _ (physical_sub s hs)
  have h2 : cayley ⁻¹' O ∈ 𝓝[closure half] realPt x := h1 (by rw [hx]; exact hO.mem_nhds hfO)
  obtain ⟨N, hN, hN'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
  obtain ⟨_, h3, i, rfl⟩ := mem_closure_iff_nhds.1 (L.feet s hs) N hN
  exact ⟨s, i, hN' ⟨h3, physical_sub s (L.finish s i)⟩⟩

/-- Near its foot an arm is inside the disc. -/
theorem tail (s : Side) (i : ℕ) : ∃ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ico t 1, ‖pro (a s i) u‖ < 1 := by
  have h1 := L.im_high s i le_rfl
  have hc : Continuous fun t => -s.sign * (pro (a s i) t).im :=
    continuous_const.mul (Complex.continuous_im.comp (L.continuous_pro s i))
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds h1) : _ ∈ 𝓝 (1 : ℝ))
  refine ⟨max (1 - δ / 2) (1 / 2), ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩, fun u hu => ?_⟩
  have h2 := le_max_left (1 - δ / 2) (1 / 2 : ℝ)
  have h3 := le_max_right (1 - δ / 2) (1 / 2 : ℝ)
  have h4 : 0 < -s.sign * (pro (a s i) u).im := h (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  exact (L.norm_lt s i (by linarith [hu.1]) hu.2).resolve_right fun h5 => by linarith

/-- The last time at radius `r`. -/
theorem last (s : Side) (i : ℕ) {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hr : ‖pro (a s i) t‖ ≤ r) (hr1 : r < 1) :
    ∃ t' ∈ Ico t 1, ‖pro (a s i) t'‖ = r ∧ ∀ u ∈ Ioc t' 2, r < ‖pro (a s i) u‖ := by
  have hc : Continuous fun t => ‖pro (a s i) t‖ := (L.continuous_pro s i).norm
  set K : Set ℝ := Icc t 1 ∩ (fun t => ‖pro (a s i) t‖) ⁻¹' Iic r
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  obtain ⟨t', ht', hm⟩ := hK.exists_isGreatest ⟨t, ⟨le_rfl, ht.2.le⟩, hr⟩
  have h1 : ‖pro (a s i) 1‖ = 1 := L.norm_high s i le_rfl
  have hlt : t' < 1 := ht'.1.2.lt_of_ne fun h => by
    have : ‖pro (a s i) t'‖ ≤ r := ht'.2
    rw [h, h1] at this; linarith
  have after : ∀ u ∈ Ioc t' 2, r < ‖pro (a s i) u‖ := fun u hu => by
    rcases le_total u 1 with h | h
    · by_contra h2
      exact absurd (hm ⟨⟨ht'.1.1.trans hu.1.le, h⟩, not_lt.1 h2⟩) (not_le.2 hu.1)
    · rw [L.norm_high s i h]; linarith
  refine ⟨t', ⟨ht'.1.1, hlt⟩, le_antisymm ht'.2 ?_, after⟩
  have h2 : t' ∈ closure (Ioc t' 2) := by rw [closure_Ioc (by linarith)]; exact ⟨le_rfl, by linarith⟩
  exact closure_minimal (fun u hu => (after u hu).le) (isClosed_Ici.preimage hc) h2

/-- **The crosscut.** -/
theorem tips (s s' : Side) (i j : ℕ) (hne : cayley (a s i).finish ≠ cayley (a s' j).finish) :
    ∃ r : ℝ, r < 1 ∧ ∃ w, IsArcFrom w (2 * cayley (a s i).finish) (2 * cayley (a s' j).finish) ∧
      ∀ x ∈ arc w, (‖x‖ ≤ r ∨ x ∈ cutX a i ∪ cutX a j) ∧
        (1 ≤ ‖x‖ → ∃ t ∈ Icc (1 : ℝ) 2, x = t * cayley (a s i).finish ∨ x = t * cayley (a s' j).finish) := by
  obtain ⟨t₁, h1, h1'⟩ := L.tail s i
  obtain ⟨t₂, h2, h2'⟩ := L.tail s' j
  obtain ⟨r, hra, hrb, hr1⟩ : ∃ r : ℝ, ‖pro (a s i) t₁‖ ≤ r ∧ ‖pro (a s' j) t₂‖ ≤ r ∧ r < 1 :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_lt (h1' _ ⟨le_rfl, h1.2⟩) (h2' _ ⟨le_rfl, h2.2⟩)⟩
  obtain ⟨u₁, h3, n1, m1⟩ := L.last s i h1 hra hr1
  obtain ⟨u₂, h4, n2, m2⟩ := L.last s' j h2 hrb hr1
  have p1 : 0 < u₁ := h1.1.trans_le h3.1
  have p2 : 0 < u₂ := h2.1.trans_le h4.1
  have q1 : u₁ < 2 := by linarith [h3.2]
  have q2 : u₂ < 2 := by linarith [h4.2]
  have e1 : pro (a s i) 2 = 2 * cayley (a s i).finish := by rw [pro_high _ one_le_two]; push_cast; rfl
  have e2 : pro (a s' j) 2 = 2 * cayley (a s' j).finish := by rw [pro_high _ one_le_two]; push_cast; rfl
  -- the two pieces are disjoint
  have dis : ∀ t ∈ Icc u₁ 2, ∀ u ∈ Icc u₂ 2, pro (a s i) t ≠ pro (a s' j) u := by
    intro t ht u hu h
    by_cases hs : s' = s
    · subst hs
      have h5 := L.tree' s' i j ⟨p1.le.trans ht.1, ht.2⟩ ⟨p2.le.trans hu.1, hu.2⟩ h
      have h6 : pro (a s' i) 2 ∈ pro (a s' j) '' Icc u 2 := h5 ▸ ⟨2, ⟨ht.2, le_rfl⟩, rfl⟩
      obtain ⟨v, hv, e⟩ := h6
      have h7 := congrArg norm e
      rw [L.norm_high s' i one_le_two] at h7
      have h8 : v = 2 := by
        rcases le_total v 1 with h9 | h9
        · linarith [L.norm_low s' j h9]
        · rwa [L.norm_high s' j h9] at h7
      rw [h8, e1, e2] at e
      exact hne (mul_left_cancel₀ two_ne_zero e).symm
    · have hs' : s' = s.opp := by cases s <;> cases s' <;> first | rfl | exact (hs rfl).elim
      subst hs'
      have := (L.cross' s i j ⟨p1.le.trans ht.1, ht.2⟩ ⟨p2.le.trans hu.1, hu.2⟩ h).2.1
      linarith [ht.1]
  -- the three arcs
  have A1 := N29_5Fin.isArcFrom_sub q1 (L.continuous_pro s i).continuousOn ((L.inj_pro s i).mono (Icc_subset_Icc_left p1.le))
  have A2 := N29_5Fin.isArcFrom_sub q2 (L.continuous_pro s' j).continuousOn ((L.inj_pro s' j).mono (Icc_subset_Icc_left p2.le))
  have I1 : arc (N29_5Fin.sub (pro (a s i)) u₁ 2) = pro (a s i) '' Icc u₁ 2 := N29_5Fin.sub_image q1.le
  have I2 : arc (N29_5Fin.sub (pro (a s' j)) u₂ 2) = pro (a s' j) '' Icc u₂ 2 := N29_5Fin.sub_image q2.le
  set x := pro (a s i) u₁
  set y := pro (a s' j) u₂
  have hxy : x ≠ y := dis _ ⟨le_rfl, q1.le⟩ _ ⟨le_rfl, q2.le⟩
  let c : ℝ → ℂ := AffineMap.lineMap x y
  have hcI : arc c = segment ℝ x y := (segment_eq_image_lineMap ℝ x y).symm
  have A3 : IsArcFrom c x y := ⟨AffineMap.lineMap_continuous.continuousOn, (AffineMap.lineMap_injective ℝ hxy).injOn,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
  have chord : ∀ v ∈ arc c, ‖v‖ ≤ r ∧ (‖v‖ = r → v = x ∨ v = y) := by
    intro v hv
    rcases A3.mem_arc hv with h | h | h
    · have h5 : v ∈ openSegment ℝ x y := by rw [openSegment_eq_image_lineMap]; exact h
      have h6 := (strictConvex_closedBall ℝ (0 : ℂ) r).openSegment_subset (mem_closedBall_zero_iff.2 n1.le)
        (mem_closedBall_zero_iff.2 n2.le) hxy h5
      have hr0 : r ≠ 0 := fun h0 => hxy (by
        rw [h0] at n1 n2; rw [norm_eq_zero.1 n1, norm_eq_zero.1 n2])
      rw [interior_closedBall _ hr0, mem_ball_zero_iff] at h6
      exact ⟨h6.le, fun h7 => (h6.ne h7).elim⟩
    · rw [h]; exact ⟨n1.le, fun _ => Or.inl rfl⟩
    · rw [h]; exact ⟨n2.le, fun _ => Or.inr rfl⟩
  have big1 : ∀ t ∈ Icc u₁ 2, r ≤ ‖pro (a s i) t‖ := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact n1.ge
    · exact (m1 t ⟨h, ht.2⟩).le
  have big2 : ∀ t ∈ Icc u₂ 2, r ≤ ‖pro (a s' j) t‖ := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact n2.ge
    · exact (m2 t ⟨h, ht.2⟩).le
  have J1 := isArcFrom_arcJoin (isArcFrom_arcRev A1) A3 (by
    rw [arc_arcRev, I1]
    rintro v ⟨⟨t, ht, rfl⟩, hv⟩
    rcases (chord _ hv).2 (le_antisymm (chord _ hv).1 (big1 t ht)) with h | h
    · exact h
    · exact (dis t ht u₂ ⟨le_rfl, q2.le⟩ h).elim)
  have E1 := arc_arcJoin (isArcFrom_arcRev A1) A3
  rw [arc_arcRev, I1] at E1
  have J2 := isArcFrom_arcJoin J1 A2 (by
    rw [E1, I2]
    rintro v ⟨h | h, ⟨t, ht, rfl⟩⟩
    · obtain ⟨u, hu, e⟩ := h
      exact (dis u hu t ht e).elim
    · rcases (chord _ h).2 (le_antisymm (chord _ h).1 (big2 t ht)) with h | h
      · exact (dis u₁ ⟨le_rfl, q1.le⟩ t ht h.symm).elim
      · exact h)
  have E2 := arc_arcJoin J1 A2
  rw [E1, I2] at E2
  rw [e1, e2] at J2
  have incl : ∀ (s : Side) (i : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → pro (a s i) t ∈ cutX a i := fun s i t ht => by
    have : pro (a s i) t ∈ ext (a s i) := by rw [ext_eq]; exact ⟨t, ht, rfl⟩
    cases s
    · exact Or.inl this
    · exact Or.inr this
  refine ⟨r, hr1, _, J2, fun v hv => ?_⟩
  rw [E2] at hv
  rcases hv with (⟨t, ht, rfl⟩ | hv) | ⟨t, ht, rfl⟩
  · refine ⟨Or.inr (Or.inl (incl s i ⟨p1.le.trans ht.1, ht.2⟩)), fun h => ⟨t, ⟨?_, ht.2⟩, ?_⟩⟩
    · by_contra h5
      exact absurd (h1' t ⟨h3.1.trans ht.1, not_le.1 h5⟩) (not_lt.2 h)
    · left; refine pro_high _ ?_
      by_contra h5
      exact absurd (h1' t ⟨h3.1.trans ht.1, not_le.1 h5⟩) (not_lt.2 h)
  · exact ⟨Or.inl (chord v hv).1, fun h => absurd (h.trans (chord v hv).1) (not_le.2 hr1)⟩
  · refine ⟨Or.inr (Or.inr (incl s' j ⟨p2.le.trans ht.1, ht.2⟩)), fun h => ⟨t, ⟨?_, ht.2⟩, ?_⟩⟩
    · by_contra h5
      exact absurd (h2' t ⟨h4.1.trans ht.1, not_le.1 h5⟩) (not_lt.2 h)
    · right; refine pro_high _ ?_
      by_contra h5
      exact absurd (h2' t ⟨h4.1.trans ht.1, not_le.1 h5⟩) (not_lt.2 h)

end Legs

end IGBlueprint.Lib.N44_1Fin
