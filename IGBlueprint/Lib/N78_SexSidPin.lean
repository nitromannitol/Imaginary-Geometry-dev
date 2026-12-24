import IGBlueprint.Lib.N78_OlfFinPin
import IGBlueprint.Lib.N29_5Orient

/-!
# 78.1, `SideStep`: the first line before a contact

`f t₁ = deck 1 (f t₂)`, both times at most `T`. `early_closed`: a point of `f` before both times, off the other translates, is not in the closure of the
exterior of the past up to `T`. The proof is that of `N78_OlfFin.no_escape`, with a neighbourhood of the point and the earlier part of the line in place
of the second line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_SexSid

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_OlfFin

variable {f g : ℝ → ℂ}

/-- A point between the lines which is joined to the far left off the later parts is not joined to the far right off the earlier parts. -/
theorem no_escape_set (hf : ProperLine f) (hg : ProperLine g) (hb : Below f g) {t₁ t₂ : ℝ} (e : f t₁ = g t₂) {z : ℂ}
    (h1 : z ∈ upSet f) (h2 : z ∈ downSet g) {C : Set ℂ} (hC : IsPreconnected C) (hzC : z ∈ C) {R : ℝ}
    (hR : ∀ w ∈ C, w ∉ f '' Iic t₁ ∧ w ∉ g '' Iic t₂) (hfar : {w : ℂ | R < w.re} ⊆ C)
    {J : Set ℂ} (hJ : IsPreconnected J) (hzJ : z ∈ J) {Q : ℝ} (hJT : ∀ w ∈ J, w ∉ f '' Ici t₁ ∧ w ∉ g '' Ici t₂) (hQ : {w : ℂ | w.re ≤ Q} ⊆ J) : False := by
  have hd : ∀ t > t₁, ∀ s ≤ t₂, f t ≠ g s := fun t ht s hs h => absurd (contact_order hf hg hb e h ht) (not_lt.2 hs)
  set L := splice g f t₂ t₁ with hL
  have pL : ProperLine L := splice_line hf hg e hd
  have rL : ∀ w ∈ range L, w ∈ g '' Iic t₂ ∨ w ∈ f '' Ici t₁ := by
    rintro _ ⟨t, rfl⟩
    by_cases h : t ≤ t₁
    · exact Or.inl ⟨t - t₁ + t₂, by simp only [mem_Iic]; linarith, by simp only [hL, splice, ite_eq_left h]⟩
    · exact Or.inr ⟨t, (not_le.1 h).le, by simp only [hL, splice, ite_eq_right h]⟩
  have a1 : z ∈ upSet L := by
    set T : Set ℂ := (f '' Iic t₁)ᶜ ∩ (g '' Iic t₂)ᶜ with hT
    have oT : IsOpen T := (tails_closed hf t₁).1.isOpen_compl.inter (tails_closed hg t₂).1.isOpen_compl
    obtain ⟨v, hv1, hv2⟩ := exists_high hf pL (R + 1)
    have hv : ((R + 1 : ℝ) : ℂ) + v * Complex.I ∈ C := hfar (by simp)
    refine (compare_id hf pL oT hC (fun w hw => hR w hw) (fun w hw hwf hc => ?_) (fun t ht => ⟨OrderIso.refl ℝ, ?_⟩) hv (not_range_up hf hv1)
      (iff_of_true hv1 hv2) hzC (not_range_up hf h1)).1 h1
    · rcases rL w hc with h | ⟨s, -, h⟩
      · exact hw.2 h
      · exact hwf ⟨s, h⟩
    · have ht1 : t₁ < t := by
        by_contra hn; exact ht.1 ⟨t, not_lt.1 hn, rfl⟩
      filter_upwards [lt_mem_nhds ht1] with s hs
      show L s = f s
      simp only [hL, splice, ite_eq_right (not_le.2 hs)]
  have a2 : z ∉ upSet L := by
    set T : Set ℂ := (f '' Ici t₁)ᶜ ∩ (g '' Ici t₂)ᶜ with hT
    have oT : IsOpen T := (tails_closed hf t₁).2.isOpen_compl.inter (tails_closed hg t₂).2.isOpen_compl
    obtain ⟨v, hv1, hv2⟩ := exists_high hg pL Q
    refine fun hc => disjoint_left.1 hg.sides.2.2.1 ((compare_id hg pL oT hJ (fun w hw => hJT w hw) (fun w hw hwg hc => ?_) (fun t ht => ?_)
      (hQ (by simp)) (not_range_up hg hv1) (iff_of_true hv1 hv2) hzJ (not_range_down hg h2)).2 hc) h2
    · rcases rL w hc with ⟨s, -, h⟩ | h
      · exact hwg ⟨s, h⟩
      · exact hw.1 h
    · have ht1 : t < t₂ := by
        by_contra hn; exact ht.2 ⟨t, not_lt.1 hn, rfl⟩
      refine ⟨OrderIso.addRight (t₁ - t₂), ?_⟩
      filter_upwards [gt_mem_nhds ht1] with s hs
      show L (s + (t₁ - t₂)) = g s
      simp only [hL, splice]
      rw [ite_eq_left (by linarith)]
      congr 1; ring
  exact a2 a1

/-- The later part of a line is not far to the left. -/
theorem later_right (hf : ProperLine f) (t : ℝ) : ∃ Q : ℝ, ∀ s ≥ t, Q < (f s).re := by
  obtain ⟨M, hM⟩ := (hf.hi.eventually_gt_atTop 0).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t) (b := max t M)).exists_bound_of_continuousOn (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min (-B - 1) 0 - 1, fun s hs => ?_⟩
  rcases le_total s (max t M) with h | h
  · have := (abs_le.1 (hB s ⟨hs, h⟩)).1
    simp only [Function.comp] at this
    linarith [min_le_left (-B - 1) 0]
  · have := hM s ((le_max_right _ _).trans h)
    simp only [Function.comp] at this
    linarith [min_le_right (-B - 1) 0]

/-- The set which joins a point near `l w` to the far left: `B`, the earlier part of `l`, a half plane. -/
theorem joined_left {l : ℝ → ℂ} (hl : ProperLine l) {B : Set ℂ} (hB : IsPreconnected B) {w t : ℝ} (hwt : w < t) (hwB : l w ∈ B) (Q : ℝ) :
    IsPreconnected (B ∪ l '' Iio t ∪ {w : ℂ | w.re ≤ Q}) := by
  obtain ⟨M, hM⟩ := (hl.lo.eventually_le_atBot Q).exists_forall_of_atBot
  have h1 : IsPreconnected (B ∪ l '' Iio t) := IsPreconnected.union (l w) hwB ⟨w, hwt, rfl⟩ hB (isPreconnected_Iio.image _ hl.cont.continuousOn)
  exact IsPreconnected.union (l (min M w)) (Or.inr ⟨_, (min_le_right _ _).trans_lt hwt, rfl⟩) (hM _ (min_le_left _ _)) h1
    (convex_halfSpace_re_le Q).isPreconnected

/-- **Before a contact** the first line is not in the closed exterior. -/
theorem early_closed (h : Cuts f) {t₁ t₂ T w : ℝ} (e : f t₁ = deck 1 (f t₂)) (h1 : t₁ ≤ T) (h2 : t₂ ≤ T) (hw1 : w < t₁) (hw2 : w < t₂)
    (hs : ∀ n : ℤ, n ≠ 0 → f w ∉ range (deck n ∘ f)) : pt (Complex.exp (f w)) ∉ closure (Ex (Complex.exp ∘ f) T) := by
  intro hcl
  have hf := h.line
  set g := deck 1 ∘ f with hg'
  have hg : ProperLine g := proper_deck hf 1
  have hb : Below f g := h.below
  have cd : Continuous (deck 1) := by unfold deck; fun_prop
  -- the point is below the next translate, its translate is above the line
  have p1 : f w ∈ downSet g := by
    have h3 : f w ∈ upSet g ∪ downSet g := by rw [hg.sides.2.2.2.1]; exact hs 1 one_ne_zero
    exact h3.resolve_left (hb.down hf w)
  have p2 : deck 1 (f w) ∈ upSet f := by
    refine mem_up_of hf ?_ (hb.up hg w)
    rintro ⟨u, hu⟩
    refine hs (-1) (by norm_num) ⟨u, ?_⟩
    show deck (-1) (f u) = f w
    rw [hu, deck_cancel]
  have oU : IsOpen (upSet f) := hf.sides.1
  have oD : IsOpen (downSet g) := hg.sides.2.1
  have nin : ∀ {l : ℝ → ℂ} {u t : ℝ}, ProperLine l → u < t → l u ∉ l '' Ici t := by
    rintro l u t hl hut ⟨v, hv, e⟩
    exact absurd (hl.inj e) (hut.trans_le hv).ne'
  set O : Set ℂ := (f '' Ici t₁)ᶜ ∩ (g '' Ici t₂)ᶜ ∩ downSet g ∩ (deck 1 ⁻¹' ((f '' Ici t₁)ᶜ ∩ (g '' Ici t₂)ᶜ ∩ upSet f)) with hO
  have cf1 := (tails_closed hf t₁).2.isOpen_compl
  have cg2 := (tails_closed hg t₂).2.isOpen_compl
  have oO : IsOpen O := ((cf1.inter cg2).inter oD).inter (((cf1.inter cg2).inter oU).preimage cd)
  have hwO : f w ∈ O := by
    refine ⟨⟨⟨nin hf hw1, ?_⟩, p1⟩, ⟨?_, nin hg hw2⟩, p2⟩
    · rintro ⟨v, -, hv⟩; exact hs 1 one_ne_zero ⟨v, hv⟩
    · rintro ⟨v, -, hv⟩; exact not_range_up hf p2 ⟨v, hv⟩
  obtain ⟨ε, hε, hbO⟩ := Metric.isOpen_iff.1 oO _ hwO
  set B := ball (f w) ε with hB
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hwB : f w ∈ B := mem_ball_self hε
  have oN : IsOpen (pt '' (Complex.exp '' B)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ isOpen_ball)
  obtain ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hzE⟩ := mem_closure_iff.1 hcl _ oN ⟨_, ⟨_, hwB, rfl⟩, rfl⟩
  have hzseg := not_mem_of_ex hzE
  have hzf : z ∉ range f := by
    rintro ⟨u, rfl⟩
    by_cases hu : t₁ ≤ u
    · exact (hbO hzB).1.1.1 ⟨u, hu, rfl⟩
    · exact hzseg (exp_mem_seg.2 ⟨0, u, (not_le.1 hu).le.trans h1, by simp [deck]⟩)
  obtain ⟨Q1, hQ1⟩ := later_right hf t₁
  obtain ⟨Q2, hQ2⟩ := later_right hg t₂
  have hQ : ∀ v : ℂ, v.re ≤ min Q1 Q2 → v ∉ f '' Ici t₁ ∧ v ∉ g '' Ici t₂ := fun v hv => by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩; exact absurd (hQ1 s hs) (not_lt.2 (hv.trans (min_le_left _ _)))
    · rintro ⟨s, hs, rfl⟩; exact absurd (hQ2 s hs) (not_lt.2 (hv.trans (min_le_right _ _)))
  have past : ∀ {C : Set ℂ}, (∀ v ∈ C, Complex.exp v ∉ seg (Complex.exp ∘ f) T) → ∀ v ∈ C, v ∉ f '' Iic t₁ ∧ v ∉ g '' Iic t₂ := fun hC v hv => by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩; exact hC _ hv (exp_mem_seg.2 ⟨0, s, le_trans hs h1, by simp [deck]⟩)
    · rintro ⟨s, hs, rfl⟩; exact hC _ hv (exp_mem_seg.2 ⟨1, s, le_trans hs h2, rfl⟩)
  by_cases hzu : z ∈ upSet f
  · obtain ⟨C, R, c1, c2, c3, c4⟩ := exterior_lift h hzE
    refine no_escape_set hf hg hb e hzu (hbO hzB).1.2 c1 c2 (past c4) c3 (joined_left hf hBc hw1 hwB (min Q1 Q2)) (Or.inl (Or.inl hzB)) ?_
      (fun v hv => Or.inr hv)
    rintro v ((hv | ⟨s, hs, rfl⟩) | hv)
    · exact (hbO hv).1.1
    · refine ⟨nin hf hs, ?_⟩
      rintro ⟨s', hs', e'⟩
      exact absurd (contact_order hf hg hb e'.symm e hs) (not_lt.2 hs')
    · exact hQ v hv
  · have hzd : deck 1 z ∈ downSet g := by
      have h3 : z ∈ downSet f := by
        have h4 : z ∈ upSet f ∪ downSet f := by rw [hf.sides.2.2.2.1]; exact hzf
        exact h4.resolve_left hzu
      have h5 := (side_deck hf 0 1 z).2
      rw [zero_add, deck_zero_comp] at h5
      exact h5.2 h3
    have hzE' : pt (Complex.exp (deck 1 z)) ∈ Ex (Complex.exp ∘ f) T := by rw [N29_5Fin.exp_deck]; exact hzE
    obtain ⟨C, R, c1, c2, c3, c4⟩ := exterior_lift h hzE'
    refine no_escape_set hf hg hb e (hbO hzB).2.2 hzd c1 c2 (past c4) c3
      (joined_left hg (hBc.image (deck 1) cd.continuousOn) hw2 ⟨_, hwB, rfl⟩ (min Q1 Q2)) (Or.inl (Or.inl ⟨z, hzB, rfl⟩)) ?_ (fun v hv => Or.inr hv)
    rintro v ((⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩) | hv)
    · exact (hbO hy).2.1
    · refine ⟨?_, nin hg hs⟩
      rintro ⟨s', hs', e'⟩
      rcases (show t₁ ≤ s' from hs').eq_or_lt with h3 | h3
      · subst h3
        exact absurd (hg.inj (e.symm.trans e')) (show s < t₂ from hs).ne'
      · exact absurd (contact_order hf hg hb e e' h3) (not_lt.2 (le_of_lt hs))
    · exact hQ v hv

end IGBlueprint.Lib.N78_SexSid
