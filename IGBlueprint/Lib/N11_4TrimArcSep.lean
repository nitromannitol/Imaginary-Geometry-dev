import IGBlueprint.Lib.N11_4Access

/-!
# Node 11.4: two arcs off the region with interlaced ends meet

`SectorSeparation.not_mem_of_separated` separates by a boundary value taken twice. Here the two boundary points are joined instead by an arc off
the region: the two radii and the arc are a Jordan curve. So the line shows no interlaced ends of two disjoint sets off the region, one of them
an arc and the other connected.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4ArcSep

open Set Filter Topology Metric Complex IGBlueprint.Lib.SectorSeparation IGBlueprint.Lib.N11_4 IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.ArcNonconstancy SupercriticalConformalCovariance
open scoped Real

/-! ## The loop through two radii and an arc -/

/-- The upper half runs out on the radius `a` and then along the first half of `β`, the lower half on the radius `c` and then along the second
half of `β` backwards. -/
def arcLoop (f : SphereMap) (β : ℝ → Sph) (a c : ℝ) (w : ℂ) : Sph :=
  if 0 ≤ w.im then (if 1 - w.re ≤ 1 then f (pt (polar (1 - w.re) a)) else β ((1 - w.re - 1) / 2))
  else (if 1 - w.re ≤ 1 then f (pt (polar (1 - w.re) c)) else β (1 - (1 - w.re - 1) / 2))

section
variable {f : SphereMap} {U : Region} {β : ℝ → Sph} {a c : ℝ}

theorem radius_two {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : 0 ≤ 1 - w.re ∧ 1 - w.re ≤ 2 := by
  have h := radius_mem hw
  constructor <;> linarith [h.1, h.2]

theorem continuousOn_side (hf : Extended f disc U) (θ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (hgm : MapsTo g (Icc 1 2) (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1)) (hjoin : β (g 1) = f (cpt θ)) :
    ContinuousOn (fun r : ℝ => if r ≤ 1 then f (pt (polar r θ)) else β (g r)) (Icc 0 2) := by
  have e : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := (Icc_union_Icc_eq_Icc zero_le_one one_le_two).symm
  rw [e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have h1 : ContinuousOn (fun r : ℝ => f (pt (polar r θ))) (Icc 0 1) := by
      refine hf.2.comp (OnePoint.continuous_coe.comp (continuous_polar_left θ)).continuousOn ?_
      intro r hr
      exact image_closedBall_subset (mem_image_of_mem pt (polar_mem_closedBall hr.1 hr.2 θ))
    exact h1.congr fun r hr => by simp only [if_pos hr.2]
  · have h1 : ContinuousOn (fun r : ℝ => β (g r)) (Icc 1 2) := hβ.comp hg.continuousOn hgm
    refine h1.congr fun r hr => ?_
    by_cases h : r ≤ 1
    · have : r = 1 := le_antisymm h hr.1
      subst this
      show (if (1 : ℝ) ≤ 1 then f (pt (polar 1 θ)) else β (g 1)) = β (g 1)
      rw [if_pos le_rfl, pt_polar_one]
      exact hjoin.symm
    · exact if_neg h

theorem continuousOn_arcLoop (hf : Extended f disc U) (hβ : ContinuousOn β (Icc 0 1)) (h0 : β 0 = f (cpt a))
    (h1 : β 1 = f (cpt c)) : ContinuousOn (arcLoop f β a c) (sphere 0 1) := by
  have hr : MapsTo (fun w : ℂ => 1 - w.re) (sphere (0 : ℂ) 1) (Icc 0 2) := fun w hw => radius_two hw
  have rc : Continuous fun w : ℂ => 1 - w.re := continuous_const.sub Complex.continuous_re
  have hu : ContinuousOn (fun r : ℝ => if r ≤ 1 then f (pt (polar r a)) else β ((r - 1) / 2)) (Icc 0 2) := by
    refine continuousOn_side hf a (g := fun r => (r - 1) / 2) ((continuous_id.sub continuous_const).div_const 2) ?_ hβ ?_
    · intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num]
      exact h0
  have hl : ContinuousOn (fun r : ℝ => if r ≤ 1 then f (pt (polar r c)) else β (1 - (r - 1) / 2)) (Icc 0 2) := by
    refine continuousOn_side hf c (g := fun r => 1 - (r - 1) / 2)
      (continuous_const.sub ((continuous_id.sub continuous_const).div_const 2)) ?_ hβ ?_
    · intro r hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · rw [show (1 : ℝ) - (1 - 1) / 2 = 1 by norm_num]
      exact h1
  have hcl1 : IsClosed (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
    isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_im)
  have hcl2 : IsClosed (sphere (0 : ℂ) 1 ∩ {w | w.im ≤ 0}) :=
    isClosed_sphere.inter (isClosed_le Complex.continuous_im continuous_const)
  have hsph : sphere (0 : ℂ) 1 = (sphere 0 1 ∩ {w | 0 ≤ w.im}) ∪ (sphere 0 1 ∩ {w | w.im ≤ 0}) := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hw
      rcases le_total 0 w.im with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, -⟩ | ⟨hw, -⟩) <;> exact hw
  rw [hsph]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · refine (hu.comp rc.continuousOn (hr.mono_left inter_subset_left)).congr fun w hw => ?_
    simp only [arcLoop, if_pos (show 0 ≤ w.im from hw.2), Function.comp_apply]
  · refine (hl.comp rc.continuousOn (hr.mono_left inter_subset_left)).congr fun w hw => ?_
    simp only [Function.comp_apply]
    unfold arcLoop
    split_ifs with h h' h'
    all_goals try rfl
    all_goals
      have him : w.im = 0 := le_antisymm hw.2 h
      rcases re_eq_of_im_eq_zero hw.1 him with e | e
    all_goals try (exfalso; rw [e] at h'; norm_num at h'; done)
    · rw [e, sub_self, polar_zero, polar_zero]
    · rw [e]
      norm_num

theorem arcLoop_cases {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (∃ r, 0 ≤ r ∧ r < 1 ∧ (arcLoop f β a c w = f (pt (polar r a)) ∨ arcLoop f β a c w = f (pt (polar r c)))) ∨
      arcLoop f β a c w = f (cpt a) ∨ arcLoop f β a c w = f (cpt c) ∨ ∃ s ∈ Icc (0 : ℝ) 1, arcLoop f β a c w = β s := by
  have h2 := radius_two hw
  unfold arcLoop
  split_ifs with h h' h'
  · rcases eq_or_lt_of_le h' with e | e
    · exact Or.inr (Or.inl (by rw [e, pt_polar_one]))
    · exact Or.inl ⟨_, h2.1, e, Or.inl rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨by linarith, by linarith [h2.2]⟩, rfl⟩))
  · rcases eq_or_lt_of_le h' with e | e
    · exact Or.inr (Or.inr (Or.inl (by rw [e, pt_polar_one])))
    · exact Or.inl ⟨_, h2.1, e, Or.inr rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨by linarith [h2.2], by linarith⟩, rfl⟩))

/-- The value of the loop inside the disc and on the arc. -/
theorem arcLoop_form (hac : β 0 = f (cpt a)) (hcc : β 1 = f (cpt c)) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (1 - w.re < 1 ∧ arcLoop f β a c w = f (pt (polar (1 - w.re) (if 0 ≤ w.im then a else c)))) ∨
      (1 ≤ 1 - w.re ∧ ∃ s ∈ Icc (0 : ℝ) 1, arcLoop f β a c w = β s ∧
        s = if 0 ≤ w.im then (1 - w.re - 1) / 2 else 1 - (1 - w.re - 1) / 2) := by
  have h2 := radius_two hw
  rcases lt_or_ge (1 - w.re) 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    unfold arcLoop
    split_ifs with h0 h1 h1
    · rfl
    · exact absurd h.le h1
    · rfl
    · exact absurd h.le h1
  refine Or.inr ⟨h, _, ?_, ?_, rfl⟩
  · split_ifs with h0
    · exact ⟨by linarith, by linarith [h2.2]⟩
    · exact ⟨by linarith [h2.2], by linarith⟩
  unfold arcLoop
  split_ifs with h0 h1 h1
  · have e : 1 - w.re = 1 := le_antisymm h1 h
    rw [e, pt_polar_one, ← hac]
    norm_num
  · rfl
  · have e : 1 - w.re = 1 := le_antisymm h1 h
    rw [e, pt_polar_one, ← hcc]
    norm_num
  · rfl

theorem injOn_arcLoop (hf : Extended f disc U) (hβi : InjOn β (Icc 0 1)) (hβU : ∀ s ∈ Icc (0 : ℝ) 1, β s ∉ U)
    (h0 : β 0 = f (cpt a)) (h1 : β 1 = f (cpt c)) (hac' : a < c) (hca : c < a + 2 * π) :
    InjOn (arcLoop f β a c) (sphere 0 1) := by
  intro w1 hw1 w2 hw2 he
  have inU : ∀ (w : ℂ), w ∈ sphere (0 : ℂ) 1 → 1 - w.re < 1 → ∀ θ, f (pt (polar (1 - w.re) θ)) ∈ U := fun w hw h θ =>
    mem_U hf (polar_mem_ball (radius_two hw).1 h θ)
  have hsq1 := re_sq_add_im_sq hw1
  have hsq2 := re_sq_add_im_sq hw2
  have fin : w1.re = w2.re → (0 ≤ w1.im ↔ 0 ≤ w2.im) → w1 = w2 := by
    intro hre hsgn
    have hsq : w1.im ^ 2 = w2.im ^ 2 := by rw [hre] at hsq1; linarith
    have him : w1.im = w2.im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact h
      rcases le_total 0 w1.im with g | g
      · have := hsgn.1 g
        linarith
      · rcases le_or_gt 0 w2.im with k | k
        · have := hsgn.2 k
          linarith
        · linarith
    exact Complex.ext hre him
  rcases arcLoop_form h0 h1 hw1 with ⟨r1, e1⟩ | ⟨r1, s1, hs1, e1, d1⟩ <;>
    rcases arcLoop_form h0 h1 hw2 with ⟨r2, e2⟩ | ⟨r2, s2, hs2, e2, d2⟩
  · rw [e1, e2] at he
    have hp := pt_injective (hf.1.2.2.1.injOn
      (pt_mem_disc (polar_mem_ball (radius_two hw1).1 r1 _))
      (pt_mem_disc (polar_mem_ball (radius_two hw2).1 r2 _)) he)
    rcases eq_or_lt_of_le (radius_two hw1).1 with g | g
    · have hn := congrArg norm hp
      rw [norm_polar (radius_two hw1).1, norm_polar (radius_two hw2).1, ← g] at hn
      have re1 : w1.re = 1 := by linarith
      have re2 : w2.re = 1 := by linarith
      have him1 : w1.im = 0 := by rw [re1] at hsq1; nlinarith [sq_nonneg w1.im]
      have him2 : w2.im = 0 := by rw [re2] at hsq2; nlinarith [sq_nonneg w2.im]
      exact Complex.ext (by rw [re1, re2]) (by rw [him1, him2])
    have hbd : ∀ x y : ℝ, (x = a ∨ x = c) → (y = a ∨ y = c) → x - y < 2 * π := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> linarith [Real.pi_pos]
    have hθ := fun x : ℝ => (show (if 0 ≤ x then a else c) = a ∨ (if 0 ≤ x then a else c) = c by
      split_ifs <;> simp)
    obtain ⟨hr, ht⟩ := polar_inj g (radius_two hw2).1 hp (hbd _ _ (hθ _) (hθ _)) (hbd _ _ (hθ _) (hθ _))
    refine fin (by linarith) ⟨fun g => ?_, fun g => ?_⟩
    · by_contra g'
      simp only [g, g', ↓reduceIte] at ht
      linarith
    · by_contra g'
      simp only [g, g', ↓reduceIte] at ht
      linarith
  · rw [e1, e2] at he
    exact absurd (he ▸ inU w1 hw1 r1 _) (hβU _ hs2)
  · rw [e1, e2] at he
    exact absurd (he.symm ▸ inU w2 hw2 r2 _) (hβU _ hs1)
  · rw [e1, e2] at he
    have hs := hβi hs1 hs2 he
    have end1 : w1.re = -1 → w1 = -1 := fun g => by
      have : w1.im = 0 := by rw [g] at hsq1; nlinarith [sq_nonneg w1.im]
      exact Complex.ext (by simp [g]) (by simp [this])
    have end2 : w2.re = -1 → w2 = -1 := fun g => by
      have : w2.im = 0 := by rw [g] at hsq2; nlinarith [sq_nonneg w2.im]
      exact Complex.ext (by simp [g]) (by simp [this])
    have b1 := (radius_two hw1).2
    have b2 := (radius_two hw2).2
    rw [d1, d2] at hs
    split_ifs at hs with g1 g2 g2
    · exact fin (by linarith) ⟨fun _ => g2, fun _ => g1⟩
    · rw [end1 (by linarith), end2 (by linarith)]
    · rw [end1 (by linarith), end2 (by linarith)]
    · exact fin (by linarith) ⟨fun g => absurd g g1, fun g => absurd g g2⟩

/-- **Interlaced ends on the circle.** If an arc off the region joins the boundary values at the angles `a` and `c`, then a connected set off
the region and the arc does not hold both the values at an angle between them and at an angle outside them. -/
theorem arc_separated_disc (hf : Extended f disc U) {b d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (hβ : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1)) (hβU : ∀ s ∈ Icc (0 : ℝ) 1, β s ∉ U)
    (h0 : β 0 = f (cpt a)) (h1 : β 1 = f (cpt c)) {C : Set Sph} (hC : IsPreconnected C) (hCU : Disjoint C U)
    (hCβ : Disjoint C (β '' Icc 0 1)) (hbC : f (cpt b) ∈ C) : f (cpt d) ∉ C := by
  intro hdC
  have hac' : a < c := by linarith
  have hca : c < a + 2 * π := by linarith
  set J := arcLoop f β a c '' sphere (0 : ℂ) 1 with hJdef
  have hJ : ∀ y ∈ J, (∃ r, 0 ≤ r ∧ r < 1 ∧ (y = f (pt (polar r a)) ∨ y = f (pt (polar r c)))) ∨ y ∈ β '' Icc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rcases arcLoop_cases (f := f) (β := β) (a := a) (c := c) hv with h | h | h | ⟨s, hs, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, left_mem_Icc.2 zero_le_one, h0.trans h.symm⟩
    · exact Or.inr ⟨1, right_mem_Icc.2 zero_le_one, h1.trans h.symm⟩
    · exact Or.inr ⟨s, hs, h.symm⟩
  have hCJ : ∀ y ∈ C, y ∉ J := by
    intro y hy hyJ
    rcases hJ y hyJ with ⟨r, r0, r1, h | h⟩ | h
    · exact disjoint_left.1 hCU hy (h ▸ mem_U hf (polar_mem_ball r0 r1 a))
    · exact disjoint_left.1 hCU hy (h ▸ mem_U hf (polar_mem_ball r0 r1 c))
    · exact disjoint_left.1 hCβ hy h
  set V1 := f '' (pt '' sector a c) with hV1def
  set V2 := f '' (pt '' sector c (a + 2 * π)) with hV2def
  have off : ∀ w ∈ sector a c ∪ sector c (a + 2 * π), f (pt w) ∉ J := by
    intro w hw hwJ
    have hwb : w ∈ ball (0 : ℂ) 1 := by
      rcases hw with h | h <;> exact sector_subset_ball _ _ h
    have hfw := mem_U hf hwb
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ : ∃ x ∈ Ioo (0 : ℝ) 1 ×ˢ (Ioo a c ∪ Ioo c (a + 2 * π)), polar x.1 x.2 = w := by
      rcases hw with ⟨x, ⟨g1, g2⟩, g⟩ | ⟨x, ⟨g1, g2⟩, g⟩
      · exact ⟨x, ⟨g1, Or.inl g2⟩, g⟩
      · exact ⟨x, ⟨g1, Or.inr g2⟩, g⟩
    have hta : a < t ∧ t < a + 2 * π ∧ t ≠ c := by
      rcases ht with ht | ht
      · exact ⟨ht.1, by linarith [ht.2], ht.2.ne⟩
      · exact ⟨by linarith [ht.1], ht.2, ht.1.ne'⟩
    rcases hJ _ hwJ with ⟨r, r0, r1, h | h⟩ | ⟨u, hu, h⟩
    · have hp := pt_injective (hf.1.2.2.1.injOn (pt_mem_disc hwb) (pt_mem_disc (polar_mem_ball r0 r1 a)) h)
      have := (polar_inj hs.1 r0 hp (by linarith) (by linarith)).2
      linarith [hta.1]
    · have hp := pt_injective (hf.1.2.2.1.injOn (pt_mem_disc hwb) (pt_mem_disc (polar_mem_ball r0 r1 c)) h)
      exact hta.2.2 (polar_inj hs.1 r0 hp (by linarith) (by linarith)).2
    · exact hβU u hu (h.symm ▸ hfw)
  have hV1J : ∀ y ∈ V1, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact off w (Or.inl hw)
  have hV2J : ∀ y ∈ V2, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact off w (Or.inr hw)
  have hpre : ∀ α γ : ℝ, IsPreconnected (f '' (pt '' sector α γ)) := fun α γ =>
    ((isPreconnected_sector α γ).image pt OnePoint.continuous_coe.continuousOn).image f
      (hf.1.2.2.2.1.mono (by
        rintro _ ⟨w, hw, rfl⟩
        exact pt_mem_disc (sector_subset_ball _ _ hw)))
  have hz : f (pt (polar (1 / 2) b)) ∉ J :=
    hV1J _ ⟨_, ⟨_, polar_mem_sector ⟨by norm_num, by norm_num⟩ ⟨hab, hbc⟩, rfl⟩, rfl⟩
  obtain ⟨A, B, hA, hB, hAB, hcov, hclA, hclB⟩ :=
    sph_jordan (continuousOn_arcLoop hf hβ h0 h1) (injOn_arcLoop hf hβi hβU h0 h1 hac' hca) hz
  have hsplit : ∀ V : Set Sph, IsPreconnected V → (∀ y ∈ V, y ∉ J) → V ⊆ A ∨ V ⊆ B :=
    fun V hV hVJ => hV.subset_or_subset hA hB hAB (fun y hy => by
      have : y ∈ Jᶜ := hVJ y hy
      rwa [hcov] at this)
  have hdecomp : ∀ y ∈ U, y ∈ V1 ∨ y ∈ V2 ∨ y ∈ J := by
    intro y hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.2.2.1.surjOn hy
    have radA : ∀ r, 0 ≤ r → r < 1 → f (pt (polar r a)) ∈ J ∧ f (pt (polar r c)) ∈ J := by
      intro r r0 r1
      set x := 1 - r with hx
      have hx1 : -1 ≤ x := by rw [hx]; linarith
      have hx2 : x ≤ 1 := by rw [hx]; linarith
      set s := Real.arccos x with hs
      have hr : 1 - x = r := by rw [hx]; ring
      have re1 : (cis s).re = x := by rw [cis, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx1 hx2]
      have im1 : (cis s).im = √(1 - x ^ 2) := by rw [cis, Complex.exp_ofReal_mul_I_im, Real.sin_arccos]
      have re2 : (cis (-s)).re = x := by rw [cis, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hx1 hx2]
      have im2 : (cis (-s)).im = -√(1 - x ^ 2) := by rw [cis, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos]
      have l1 : arcLoop f β a c (cis s) = f (pt (polar r a)) := by
        simp only [arcLoop, re1, im1, Real.sqrt_nonneg, ↓reduceIte, hr, if_pos r1.le]
      refine ⟨⟨cis s, cis_mem_circle s, l1⟩, ?_⟩
      by_cases hq : 0 < √(1 - x ^ 2)
      · refine ⟨cis (-s), cis_mem_circle (-s), ?_⟩
        have : ¬ (0 ≤ -√(1 - x ^ 2)) := by linarith
        simp only [arcLoop, re2, im2, this, ↓reduceIte, hr, if_pos r1.le]
      · refine ⟨cis s, cis_mem_circle s, ?_⟩
        rw [l1]
        have q0 : √(1 - x ^ 2) = 0 := le_antisymm (not_lt.mp hq) (Real.sqrt_nonneg _)
        have h2 : 1 - x ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp q0
        have h3 : (1 - x) * (1 + x) = 0 := by
          have : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        rcases mul_eq_zero.mp h3 with h | h
        · have : r = 0 := by linarith
          rw [this, polar_zero, polar_zero]
        · exfalso
          linarith
    by_cases hw0 : w = 0
    · right; right
      rw [hw0, ← polar_zero a]
      exact (radA 0 le_rfl one_pos).1
    obtain ⟨r, hr, t, ht, rfl⟩ := exists_polar hw hw0 a
    rcases lt_trichotomy t c with htc | rfl | htc
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · right; right; exact (radA r hr.1.le hr.2).1
      · left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨hat, htc⟩, rfl⟩, rfl⟩
    · right; right; exact (radA r hr.1.le hr.2).2
    · right; left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨htc, ht.2⟩, rfl⟩, rfl⟩
  have hf0J : f (pt 0) ∈ J := by
    refine ⟨1, by simp, ?_⟩
    simp only [arcLoop, Complex.one_im, Complex.one_re, le_refl, ↓reduceIte, sub_self, zero_le_one, polar_zero]
  have hf0U : f (pt 0) ∈ U := mem_U hf (mem_ball_self one_pos)
  have hnot : ∀ A' B' : Set Sph, Disjoint A' B' → V1 ⊆ A' → V2 ⊆ A' → J ⊆ closure B' → (∀ y ∈ B', y ∉ J) → False := by
    intro A' B' hd g1 g2 hcl hBJ
    obtain ⟨y, hyU, hyB⟩ := mem_closure_iff_nhds.mp (hcl hf0J) U (hf.1.2.1.1.mem_nhds hf0U)
    rcases hdecomp y hyU with h | h | h
    · exact disjoint_left.mp hd (g1 h) hyB
    · exact disjoint_left.mp hd (g2 h) hyB
    · exact hBJ y hyB h
  have hAJ : ∀ y ∈ A, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inl hy
    rw [← hcov] at this; exact this hyJ
  have hBJ : ∀ y ∈ B, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inr hy
    rw [← hcov] at this; exact this hyJ
  have hqb : f (cpt b) ∈ closure V1 := mem_closure_sector hf ⟨hab, hbc⟩
  have hqd : f (cpt d) ∈ closure V2 := mem_closure_sector hf ⟨hcd, hda⟩
  have diff : ∀ A' B' : Set Sph, IsOpen A' → IsOpen B' → Disjoint A' B' → V1 ⊆ A' → V2 ⊆ B' → C ⊆ A' ∨ C ⊆ B' → False := by
    intro A' B' oa ob hd g1 g2 hCs
    rcases hCs with g | g
    · obtain ⟨y, ya, yv⟩ := mem_closure_iff.1 hqd A' oa (g hdC)
      exact disjoint_left.1 hd ya (g2 yv)
    · obtain ⟨y, yb, yv⟩ := mem_closure_iff.1 hqb B' ob (g hbC)
      exact disjoint_left.1 hd (g1 yv) yb
  have hCs := hsplit C hC hCJ
  rcases hsplit V1 (hpre _ _) hV1J with g1 | g1 <;> rcases hsplit V2 (hpre _ _) hV2J with g2 | g2
  · exact hnot A B hAB g1 g2 hclB hBJ
  · exact diff A B hA hB hAB g1 g2 hCs
  · exact diff B A hB hA hAB.symm g1 g2 hCs.symm
  · exact hnot B A hAB.symm g1 g2 hclA hAJ

end

/-! ## The half plane -/

/-- A half-plane chart, read on the disc. -/
theorem disc_chart {f : SphereMap} {U : Region} (hf : Extended f half U) : Extended (f ∘ diskToHalf I) disc U := by
  have hI : (I : ℂ) ∈ QuantumZipper.H := by
    show (0 : ℝ) < I.im
    simp
  set K : SphereMap := diskToHalf I with hK
  have hKc : Continuous K := N59_2.diskToHalf_continuous hI
  have hKi : Function.Injective K := N59_2.diskToHalf_injective hI
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → K (pt z) ∈ half := fun z hz =>
    cayleyI_mem_half (mem_ball_zero_iff.1 hz)
  have hmaps : MapsTo K disc half := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz
  have hcl : MapsTo K (closure disc) (closure half) := hmaps.closure hKc
  have hbij : BijOn K disc half := by
    refine ⟨hmaps, hKi.injOn, fun w hw => ?_⟩
    obtain ⟨z, hz, e⟩ := cayleyI_surj (subset_closure hw)
    refine ⟨pt z, mem_image_of_mem pt (mem_ball_zero_iff.2 (lt_of_le_of_ne hz fun h => ?_)), e⟩
    obtain ⟨w', hw', rfl⟩ := hw
    by_cases hz1 : z = 1
    · have e1 : K (pt z) = pole := by
        rw [hz1]
        exact if_pos rfl
      exact OnePoint.coe_ne_infty w' (e.symm.trans e1)
    · rw [cayleyI_coe hz1] at e
      have e' := congrArg Complex.im (OnePoint.coe_injective e)
      rw [cayleyI_im hz1, normSq_eq_norm_sq z, h, one_pow, sub_self, zero_div] at e'
      exact (ne_of_gt (show 0 < w'.im from hw')) e'.symm
  have hdisc : IsRegion disc :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ hpt.continuousOn⟩
  have hG : Extended (f ∘ K) disc U := by
    refine ⟨⟨hdisc, hf.1.2.1, hf.1.2.2.1.comp hbij, hf.1.2.2.2.1.comp hKc.continuousOn hmaps, ?_⟩,
      hf.2.comp hKc.continuousOn hcl⟩
    rintro z ⟨z', hz', e⟩ hnp
    obtain rfl := OnePoint.coe_injective e
    have hz1 : ∀ y ∈ ball (0 : ℂ) 1, y ≠ 1 := fun y hy h => by
      rw [h, mem_ball_zero_iff, norm_one] at hy
      exact lt_irrefl _ hy
    set m : ℂ → ℂ := fun y => I * (1 + y) / (1 - y) with hm
    have hev : localCoord (f ∘ K) =ᶠ[𝓝 z'] (localCoord f ∘ m) := by
      filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
      show value (f (K (pt y))) = value (f (pt (m y)))
      rw [hK, cayleyI_coe (hz1 y hy)]
    have hmd : DifferentiableAt ℂ m z' :=
      ((differentiableAt_id.const_add 1).const_mul I).div (differentiableAt_id.const_sub 1)
        (sub_ne_zero.2 (hz1 z' hz').symm)
    have he : K (pt z') = pt (m z') := by rw [hK, cayleyI_coe (hz1 z' hz')]
    have hin : pt (m z') ∈ half := he ▸ hmem z' hz'
    have hnp' : f (pt (m z')) ≠ pole := he ▸ hnp
    exact ((hf.1.2.2.2.2 (m z') hin hnp').comp z' hmd).congr_of_eventuallyEq hev
  exact hG

/-- The angle of the point of the circle that the disc chart sends to `x` on the line. -/
def ang (x : ℝ) : ℝ := π + 2 * Real.arctan x

theorem ang_pos (x : ℝ) : 0 < ang x := by
  have := Real.neg_pi_div_two_lt_arctan x
  unfold ang
  linarith

theorem ang_lt (x : ℝ) : ang x < 2 * π := by
  have := Real.arctan_lt_pi_div_two x
  unfold ang
  linarith

theorem ang_mono {x y : ℝ} (h : x < y) : ang x < ang y := by
  have := Real.arctan_strictMono h
  unfold ang
  linarith

theorem cis_ang (x : ℝ) : cis (ang x) * (x + I) = x - I := by
  have s0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have r0 : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 s0).ne'
  have rr : ((√(1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt s0.le]
    push_cast
    ring
  have e : cis (Real.arctan x) = (1 + x * I) / (√(1 + x ^ 2) : ℝ) := by
    rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast
    field_simp
  have e2 : cis (ang x) = -(cis (Real.arctan x)) ^ 2 := by
    unfold ang cis
    rw [← Complex.exp_nat_mul]
    have : ((π + 2 * Real.arctan x : ℝ) : ℂ) * I = π * I + (2 : ℕ) * ((Real.arctan x : ℂ) * I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have rc : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0
  rw [e2, e, div_pow, neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff (pow_ne_zero 2 rc), rr]
  linear_combination (-((x : ℂ) ^ 3) - (x : ℂ) ^ 2 * I - 2 * (x : ℂ)) * I_sq

theorem chart_ang (x : ℝ) : diskToHalf I (cpt (ang x)) = realPt x := by
  have h := cis_ang x
  have hne : cis (ang x) ≠ 1 := by
    intro e
    rw [e, one_mul] at h
    have := congrArg Complex.im h
    simp at this
    linarith
  show diskToHalf I (pt (cis (ang x))) = pt x
  rw [cayleyI_coe hne]
  congr 1
  have d : 1 - cis (ang x) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [div_eq_iff d]
  linear_combination h

theorem chart_pole {t : ℝ} (ht : t = 0 ∨ t = 2 * π) : diskToHalf I (cpt t) = pole := by
  have e : cis t = 1 := by
    rcases ht with rfl | rfl
    · simp [cis]
    · unfold cis
      push_cast
      exact Complex.exp_two_pi_mul_I
  show diskToHalf I (pt (cis t)) = pole
  rw [e]
  exact if_pos rfl

/-- **Interlaced ends on the line.** An arc off the region joins the boundary values at `s·e` and at the far end of the line; then no connected
set off the region and the arc holds both the values at `0` and at `s·r` beyond `s·e`. -/
theorem arc_separated {f : SphereMap} {U : Region} (hf : Extended f half U) (s : Side) {e r : ℝ} (he : 0 < e) (hr : e < r)
    {β : ℝ → Sph} (hβ : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1)) (hβU : ∀ t ∈ Icc (0 : ℝ) 1, β t ∉ U)
    (h0 : β 0 = f (realPt (s.sign * e))) (h1 : β 1 = f pole) {C : Set Sph} (hC : IsPreconnected C) (hCU : Disjoint C U)
    (hCβ : Disjoint C (β '' Icc 0 1)) (hrC : f (realPt (s.sign * r)) ∈ C) : f (realPt 0) ∉ C := by
  have hG : Extended (f ∘ diskToHalf I) disc U := disc_chart hf
  have Gang : ∀ x, (f ∘ diskToHalf I) (cpt (ang x)) = f (realPt x) := fun x => congrArg f (chart_ang x)
  have Gpole : ∀ t, t = 0 ∨ t = 2 * π → (f ∘ diskToHalf I) (cpt t) = f pole := fun t ht => congrArg f (chart_pole ht)
  cases s
  · have ex : ∀ x : ℝ, Side.left.sign * x = -x := fun x => by simp [Side.sign]
    rw [ex] at h0 hrC
    have rev : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have img : (fun t => β (1 - t)) '' Icc 0 1 ⊆ β '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_image_of_mem β (rev ht)
    have h := arc_separated_disc (f := f ∘ diskToHalf I) (U := U) (β := fun t => β (1 - t)) (a := 0) (c := ang (-e)) hG
      (b := ang (-r)) (d := ang 0) (ang_pos _) (ang_mono (by linarith)) (ang_mono (by linarith))
      (by rw [zero_add]; exact ang_lt _)
      (hβ.comp (continuous_const.sub continuous_id).continuousOn rev)
      (fun t ht t' ht' g => by
        have := hβi (rev ht) (rev ht') g
        linarith)
      (fun t ht => hβU _ (rev ht))
      (by rw [Gpole 0 (Or.inl rfl)]; simpa using h1) (by rw [Gang]; simpa using h0) hC hCU
      (hCβ.mono_right img) (by rwa [Gang])
    rwa [Gang] at h
  · have ex : ∀ x : ℝ, Side.right.sign * x = x := fun x => by simp [Side.sign]
    rw [ex] at h0 hrC
    have h := arc_separated_disc (f := f ∘ diskToHalf I) (U := U) (β := β) (a := ang e) (c := 2 * π) hG
      (b := ang r) (d := ang 0 + 2 * π) (ang_mono hr) (ang_lt _) (by linarith [ang_pos 0])
      (by linarith [ang_mono he]) hβ hβi hβU
      (by rw [Gang]; exact h0) (by rw [Gpole _ (Or.inr rfl)]; exact h1) hC hCU hCβ (by rwa [Gang])
    have per : cpt (ang 0 + 2 * π) = cpt (ang 0) := by
      unfold cpt cis
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rwa [per, Gang] at h

end IGBlueprint.Lib.N11_4ArcSep
