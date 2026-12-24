import IGBlueprint.Lib.N11_4Access

/-!
# Two interlaced boundary values separated by an arc

A boundary arc of a disc chart joined to the two radii is a Jordan curve. A preconnected set which misses the
curve does not hold boundary values on both sides of the two radii.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedLoop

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
    (h0 : β 0 = f (cpt a)) (h1 : β 1 = f (cpt c)) {C : Set Sph} (hC : IsPreconnected C)
    (hCa : ∀ r, 0 ≤ r → r < 1 → f (pt (polar r a)) ∉ C) (hCc : ∀ r, 0 ≤ r → r < 1 → f (pt (polar r c)) ∉ C)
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
    · exact hCa r r0 r1 (h ▸ hy)
    · exact hCc r r0 r1 (h ▸ hy)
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

/-- Separation by two radii, for a set which misses the radii and may meet the region. -/
theorem loop_separated {f : SphereMap} {U : Region} (hf : Extended f disc U) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (hac : f (cpt a) = f (cpt c)) (hb : f (cpt b) ≠ f (cpt a)) (hd : f (cpt d) ≠ f (cpt a))
    {C : Set Sph} (hC : IsPreconnected C) (hCr : ∀ r, 0 ≤ r → r ≤ 1 → f (pt (polar r a)) ∉ C ∧ f (pt (polar r c)) ∉ C)
    (hbC : f (cpt b) ∈ C) (hdC : f (cpt d) ∈ C) : False := by
  have hac' : a < c := by linarith
  have hca : c < a + 2 * π := by linarith
  set J := loop f a c '' sphere (0 : ℂ) 1 with hJdef
  have hJ : ∀ y ∈ J, y = f (cpt a) ∨ y ∈ U := by
    rintro _ ⟨v, hv, rfl⟩
    rcases loop_cases (f := f) (a := a) (c := c) hv with h | ⟨r, hr0, hr1, h | h⟩
    · exact Or.inl h
    · exact Or.inr (h ▸ mem_U hf (polar_mem_ball hr0 hr1 a))
    · exact Or.inr (h ▸ mem_U hf (polar_mem_ball hr0 hr1 c))
  set V1 := f '' (pt '' sector a c) with hV1def
  set V2 := f '' (pt '' sector c (a + 2 * π)) with hV2def
  have hV1J : ∀ y ∈ V1, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact not_mem_loop hf hac' hca (Or.inl hw)
  have hV2J : ∀ y ∈ V2, y ∉ J := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact not_mem_loop hf hac' hca (Or.inr hw)
  have hpre : ∀ α β : ℝ, IsPreconnected (f '' (pt '' sector α β)) := fun α β =>
    ((isPreconnected_sector α β).image pt OnePoint.continuous_coe.continuousOn).image f
      (hf.1.2.2.2.1.mono (by
        rintro _ ⟨w, hw, rfl⟩
        exact pt_mem_disc (sector_subset_ball _ _ hw)))
  have hz : f (pt (polar (1 / 2) b)) ∉ J :=
    hV1J _ ⟨_, ⟨_, polar_mem_sector ⟨by norm_num, by norm_num⟩ ⟨hab, hbc⟩, rfl⟩, rfl⟩
  obtain ⟨A, B, hA, hB, hAB, hcov, hclA, hclB⟩ :=
    sph_jordan (continuousOn_loop hf hac) (injOn_loop hf hac' hca) hz
  have hsplit : ∀ V : Set Sph, IsPreconnected V → (∀ y ∈ V, y ∉ J) → V ⊆ A ∨ V ⊆ B :=
    fun V hV hVJ => hV.subset_or_subset hA hB hAB (fun y hy => by
      have : y ∈ Jᶜ := hVJ y hy
      rwa [hcov] at this)
  have hdecomp : ∀ y ∈ U, y ∈ V1 ∨ y ∈ V2 ∨ y ∈ J := by
    intro y hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.2.2.1.surjOn hy
    by_cases hw0 : w = 0
    · right; right
      rw [hw0, ← loop_one f a c]
      exact mem_image_of_mem _ (by simp)
    obtain ⟨r, hr, t, ht, rfl⟩ := exists_polar hw hw0 a
    rcases lt_trichotomy t c with htc | rfl | htc
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · right; right; exact (mem_loop hac hr.1.le hr.2.le).1
      · left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨hat, htc⟩, rfl⟩, rfl⟩
    · right; right; exact (mem_loop hac hr.1.le hr.2.le).2
    · right; left; exact ⟨_, ⟨_, polar_mem_sector hr ⟨htc, ht.2⟩, rfl⟩, rfl⟩
  have hf0J : f (pt 0) ∈ J := by
    rw [← loop_one f a c]; exact mem_image_of_mem _ (by simp)
  have hf0U : f (pt 0) ∈ U := mem_U hf (mem_ball_self one_pos)
  have hnot : ∀ A' B' : Set Sph, Disjoint A' B' → V1 ⊆ A' → V2 ⊆ A' → J ⊆ closure B' →
      (∀ y ∈ B', y ∉ J) → f (cpt d) ∉ C := by
    intro A' B' hd h1 h2 hcl hBJ _
    obtain ⟨y, hyU, hyB⟩ := mem_closure_iff_nhds.mp (hcl hf0J) U (hf.1.2.1.1.mem_nhds hf0U)
    rcases hdecomp y hyU with h | h | h
    · exact disjoint_left.mp hd (h1 h) hyB
    · exact disjoint_left.mp hd (h2 h) hyB
    · exact hBJ y hyB h
  have hAJ : ∀ y ∈ A, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inl hy
    rw [← hcov] at this; exact this hyJ
  have hBJ : ∀ y ∈ B, y ∉ J := fun y hy hyJ => by
    have : y ∈ A ∪ B := Or.inr hy
    rw [← hcov] at this; exact this hyJ
  have hqb : f (cpt b) ∈ closure V1 := mem_closure_sector hf ⟨hab, hbc⟩
  have hqd : f (cpt d) ∈ closure V2 := mem_closure_sector hf ⟨hcd, hda⟩
  have hqJ : ∀ t, f (cpt t) ≠ f (cpt a) → f (cpt t) ∉ J := fun t ht hJ' =>
    (hJ _ hJ').elim ht (bdry_notMem hf t)
  have hCJ : ∀ y ∈ C, y ∉ J := by
    rintro y hy ⟨v, hv, rfl⟩
    rcases loop_cases (f := f) (a := a) (c := c) hv with h | ⟨r, hr0, hr1, h | h⟩
    · refine (hCr 1 zero_le_one le_rfl).1 ?_
      rw [pt_polar_one]
      exact h ▸ hy
    · exact (hCr r hr0 hr1.le).1 (h ▸ hy)
    · exact (hCr r hr0 hr1.le).2 (h ▸ hy)
  have final : ∀ A' B' : Set Sph, IsOpen A' → IsOpen B' → Disjoint A' B' →
      (∀ y, y ∉ J → y ∈ A' ∪ B') → V1 ⊆ A' → V2 ⊆ B' → f (cpt d) ∉ C := by
    intro A' B' hA' hB' hdj hcov' h1 h2 _
    have hb' : f (cpt b) ∈ A' := by
      rcases hcov' _ (hqJ b hb) with h | h
      · exact h
      · exact absurd (closure_mono h1 hqb) (disjoint_left.mp (hdj.symm.closure_right hB') h)
    have hd' : f (cpt d) ∈ B' := by
      rcases hcov' _ (hqJ d hd) with h | h
      · exact absurd (closure_mono h2 hqd) (disjoint_left.mp (hdj.closure_right hA') h)
      · exact h
    rcases hC.subset_or_subset hA' hB' hdj (fun y hy => hcov' y (hCJ y hy)) with h | h
    · exact disjoint_left.mp hdj (h hdC) hd'
    · exact disjoint_left.mp hdj hb' (h hbC)
  have hcovAB : ∀ y, y ∉ J → y ∈ A ∪ B := fun y hy => by
    have : y ∈ Jᶜ := hy
    rwa [hcov] at this
  have hcovBA : ∀ y, y ∉ J → y ∈ B ∪ A := fun y hy => by
    rw [union_comm]; exact hcovAB y hy
  rcases hsplit V1 (hpre a c) hV1J with h1 | h1 <;>
    rcases hsplit V2 (hpre c (a + 2 * π)) hV2J with h2 | h2
  · exact hnot A B hAB h1 h2 hclB hBJ hdC
  · exact final A B hA hB hAB hcovAB h1 h2 hdC
  · exact final B A hB hA hAB.symm hcovBA h1 h2 hdC
  · exact hnot B A hAB.symm h1 h2 hclA hAJ hdC

end IGBlueprint.PrintedIV.OneSidedLoop
