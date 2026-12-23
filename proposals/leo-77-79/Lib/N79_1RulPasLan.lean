import IGBlueprint.Lib.N79_1RulPasCel
import IGBlueprint.Lib.N79_1RulHldLst

/-!
# Step 1b of 79.1, `PassStep`: a walk between the old lines stays between the new ones

`two_of_duo`: the two new lines of a `Duo` are a `Two`. The region between `f` and its new beginning hangs, in the right half-plane, at the single
point `f s₀` (`pinch`). So a simple path which begins at the common beginning and goes far to the right does not enter it (`mid_low`, `mid_of_lane`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin N79_1RulHld

variable {f g : ℝ → ℂ} {e e' s₀ s₀' H M Y Y' : ℝ}

theorem sup_re {k : ℝ → ℂ} (hk : Continuous k) {a : ℝ} (ha : 0 ≤ a) (h : ∀ t ∈ Icc 0 a, (k t).re < M) : ∃ r < M, ∀ t ∈ Icc 0 a, (k t).re ≤ r := by
  obtain ⟨m, hm, hm'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).exists_isMaxOn ⟨0, le_rfl, ha⟩ (Complex.continuous_re.comp hk).continuousOn
  exact ⟨_, h m hm, fun t ht => hm' ht⟩

theorem ray_down (D : Dev f e s₀ H) {z : ℂ} (h1 : z.re < 0) (h2 : z.im < H) : z ∈ downSet (dev f s₀ H) := by
  refine D.dev_proper.mem_downSet_of_ray fun t ht h => ?_
  rcases D.range_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨u, hu, h⟩
  · simp at h; linarith
  · simp at h; linarith
  · have a := congrArg Complex.re h
    simp at a
    have := D.pos u (D.s0.trans hu); linarith

theorem ray_up (D : Dev f e s₀ H) {z : ℂ} (h1 : z.re < 0) (h2 : H < z.im) : z ∈ upSet (dev f s₀ H) := by
  refine D.dev_proper.mem_upSet_of_ray fun t ht h => ?_
  rcases D.range_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨u, hu, h⟩
  · simp at h; linarith
  · simp at h; linarith
  · have a := congrArg Complex.re h
    simp at a
    have := D.pos u (D.s0.trans hu); linarith

/-- A little to the left or right in an open set. -/
theorem shift_open {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ∃ δ > 0, z + ((δ : ℝ) : ℂ) ∈ O ∧ z - ((δ : ℝ) : ℂ) ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hz
  have h : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  exact ⟨ε / 2, by linarith, hb (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact h),
    hb (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact h)⟩

theorem two_of_duo (X : Duo f g e e' s₀ s₀' H M Y Y') : ∃ ρ σ, Two (dev f s₀ H) (dev g s₀' H) M ρ σ ∧
    (∀ t ∈ Icc 0 s₀, (f t).re ≤ ρ) ∧ ∀ t ∈ Icc 0 s₀', (g t).re ≤ ρ := by
  have hF := side_dev X.D X.wide X.s1 X.re X.right
  have hK := side_dev X.D' X.wide X.s1' X.re' X.right'
  set F := dev f s₀ H with hFd
  set K := dev g s₀' H with hKd
  have pF := hF.proper
  have pK := hK.proper
  have same : ∀ t ≤ 0, F t = K t := fun t ht => by rw [hFd, hKd, dev_left ht, dev_left ht]
  have before : ∀ s u, F s = K u → s < 2 - s₀ ∧ u < 2 - s₀' := by
    intro s u h
    rcases lt_or_ge s (2 - s₀) with h1 | h1 <;> rcases lt_or_ge u (2 - s₀') with h2 | h2
    · exact ⟨h1, h2⟩
    · have a := hF.re s h1; have b := hK.re_right h2; rw [h] at a; linarith
    · have a := hK.re u h2; have b := hF.re_right h1; rw [h] at b; linarith
    · have a := hF.im_right h1; have b := hK.im_right h2; rw [h] at a; have := X.ends; linarith
  set S : Set ℝ := {t | F t ∈ range K} with hS
  have hSc : IsClosed S := (closed_line pK).preimage pF.cont
  have hSb : BddAbove S := ⟨2 - s₀, fun t ⟨u, hu⟩ => (before t u hu.symm).1.le⟩
  have h0S : (0 : ℝ) ∈ S := ⟨0, (same 0 le_rfl).symm⟩
  obtain ⟨τ, hτ⟩ : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  set σ := sSup S
  have hσ0 : 0 ≤ σ := le_csSup hSb h0S
  have hτ0 : 0 ≤ τ := by
    by_contra h
    rw [← same _ (not_le.1 h).le] at hτ
    have := pF.inj hτ; linarith [not_le.1 h]
  obtain ⟨r1, hr1, hr1'⟩ := sup_re pF.cont hσ0 fun t ht => hF.re t (ht.2.trans_lt (before σ τ hτ.symm).1)
  obtain ⟨r2, hr2, hr2'⟩ := sup_re pK.cont hτ0 fun t ht => hK.re t (ht.2.trans_lt (before σ τ hτ.symm).2)
  have s1 : s₀ < 1 := lt_of_le_of_ne X.s1 fun h => by
    have := X.D.re0; rw [h, X.right 1 le_rfl] at this; simp at this; linarith [X.wide]
  have s1' : s₀' < 1 := lt_of_le_of_ne X.s1' fun h => by
    have := X.D'.re0; rw [h, X.right' 1 le_rfl] at this; simp at this; linarith [X.wide]
  obtain ⟨r3, hr3, hr3'⟩ := sup_re X.D.proper.cont X.D.s0 fun t ht => X.re t (ht.2.trans_lt s1)
  obtain ⟨r4, hr4, hr4'⟩ := sup_re X.D'.proper.cont X.D'.s0 fun t ht => X.re' t (ht.2.trans_lt s1')
  have l1 : r1 ≤ max (max r1 r2) (max r3 r4) := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : r2 ≤ max (max r1 r2) (max r3 r4) := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : r3 ≤ max (max r1 r2) (max r3 r4) := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : r4 ≤ max (max r1 r2) (max r3 r4) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max (max r1 r2) (max r3 r4), σ, ⟨pF, pK, X.new, same, fun t ht => ?_, ?_, hσ0, ⟨τ, hτ⟩, fun s hs => le_csSup hSb hs, ?_,
    max_lt (max_lt hr1 hr2) (max_lt hr3 hr4), fun s u hs h => ?_⟩, fun t ht => (hr3' t ht).trans l3, fun t ht => (hr4' t ht).trans l4⟩
  · rw [hFd, dev_left ht.le]; simpa using ht
  · have key : ∀ z ∈ Gap F K, ¬ z.re < 0 := by
      intro z hz h
      rcases lt_trichotomy z.im H with h1 | h1 | h1
      · exact Set.disjoint_left.1 pF.sides.2.2.1 hz.1 (ray_down X.D h h1)
      · obtain ⟨t, ht⟩ := X.D.range_iff.2 (Or.inl ⟨h.le, h1⟩)
        exact (range_notMem_sides pF t).1 (by rw [hFd, ht]; exact hz.1)
      · exact Set.disjoint_left.1 pK.sides.2.2.1 (ray_up X.D' h h1) hz.2
    intro z hz
    by_contra h
    obtain ⟨δ, hδ, -, h2⟩ := shift_open (pF.sides.1.inter pK.sides.2.1) hz
    refine key _ h2 ?_
    simp; linarith [not_lt.1 h]
  · refine le_trans ?_ ((hr1' 0 ⟨le_rfl, hσ0⟩).trans l1)
    rw [hFd, dev_left le_rfl]; simp
  · have hs' : s ≤ σ := le_csSup hSb ⟨u, h.symm⟩
    have hu' : u ≤ τ := by
      rcases hs'.eq_or_lt with h1 | h1
      · rw [h1, ← hτ] at h; exact (pK.inj h).ge
      · exact (line_lt pF pK X.new h hτ.symm h1).le
    exact ⟨fun t ht => (hr1' t ⟨ht.1, ht.2.trans hs'⟩).trans l1, fun t ht => (hr2' t ⟨ht.1, ht.2.trans hu'⟩).trans l2⟩

/-- The part of the closed upper side of `f` below the new line, in the closed right half-plane. -/
def Bag (f : ℝ → ℂ) (s₀ H : ℝ) : Set ℂ := {z | z ∈ downSet (dev f s₀ H) ∧ z ∈ closure (upSet f) ∧ 0 ≤ z.re}

/-- **It hangs at one point.** -/
theorem pinch (D : Dev f e s₀ H) (h1 : e ≤ (f s₀).im) (h2 : (f s₀).im < H) (hoff : ∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H) {w : ℂ}
    (hw : w ∈ range (dev f s₀ H)) (h0 : 0 ≤ w.re) (hcl : w ∈ closure (Bag f s₀ H)) : w = f s₀ := by
  have pF := D.dev_proper
  have hb : Below f (dev f s₀ H) := below_of_up D.proper pF (D.above h1 h2)
  have oD := pF.sides.2.1
  -- a point of the vertical piece
  have vert : w.re = 0 → w.im ∈ Icc (f s₀).im H → w = f s₀ := by
    intro hr hi
    by_contra hne
    have hi1 : (f s₀).im < w.im := lt_of_le_of_ne hi.1 fun h => hne (Complex.ext (hr.trans D.re0.symm) h.symm)
    have hwf : w ∉ range f := by rintro ⟨s, rfl⟩; exact hoff s hr ⟨hi1, hi.2⟩
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 (closed_line D.proper).isOpen_compl w hwf
    set ε := if w.im < H then min ε₀ (H - w.im) else ε₀ with hεd
    have hε : 0 < ε := by rw [hεd]; split_ifs with h; exacts [lt_min hε₀ (by linarith), hε₀]
    have hεle : ε ≤ ε₀ := by rw [hεd]; split_ifs; exacts [min_le_left _ _, le_rfl]
    have hball : ball w ε ⊆ (range f)ᶜ := (ball_subset_ball hεle).trans hball₀
    have offF : ∀ z ∈ ball w ε, 0 < z.re ∨ (z.re ≤ 0 ∧ H < z.im) → z ∉ range (dev f s₀ H) := by
      intro z hz h hzF
      rcases D.range_iff.1 hzF with ⟨a, b⟩ | ⟨a, b⟩ | ⟨s, -, hs⟩
      · rcases h with h | h <;> linarith [h]
      · rw [uIcc_of_le h2.le] at b
        rcases h with h | h
        · linarith
        · linarith [b.2, h.2]
      · exact hball hz ⟨s, hs⟩
    have side : ∀ S : Set ℂ, IsPreconnected S → (∀ z ∈ S, z ∉ range (dev f s₀ H)) → (S ∩ downSet (dev f s₀ H)).Nonempty →
        S ⊆ downSet (dev f s₀ H) := fun S hS hS' ⟨x, hx, hx'⟩ =>
      hS.subset_right_of_subset_union pF.sides.1 oD pF.sides.2.2.1 (fun z hz => by rw [pF.sides.2.2.2.1]; exact hS' z hz) ⟨x, hx, hx'⟩
    obtain ⟨z, hz1, hz2, -, hz3⟩ := _root_.mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hε)
    obtain ⟨δ, hδ, ⟨hz4, hz5⟩, -⟩ := shift_open (isOpen_ball.inter oD) ⟨hz1, hz2⟩
    have right : ball w ε ∩ {z | 0 < z.re} ⊆ downSet (dev f s₀ H) := side _
      ((convex_ball w ε).inter (convex_halfSpace_re_gt 0)).isPreconnected (fun z hz => offF z hz.1 (Or.inl hz.2))
      ⟨_, ⟨hz4, by show 0 < (z + (δ : ℂ)).re; simp; linarith⟩, hz5⟩
    rcases hi.2.lt_or_eq with h | h
    · obtain ⟨x, hx1, hx2⟩ := _root_.mem_closure_iff.1 (pF.subset_closure_sides hw).1 _ isOpen_ball (mem_ball_self hε)
      have low : ∀ x ∈ ball w ε, x.im < H := by
        intro x hx
        have a := (Complex.abs_im_le_norm (x - w)).trans_lt (by rwa [mem_ball, dist_eq_norm] at hx)
        have b : ε ≤ H - w.im := by rw [hεd, if_pos h]; exact min_le_right _ _
        rw [Complex.sub_im, abs_lt] at a; linarith [a.2]
      rcases lt_or_ge 0 x.re with h3 | h3
      · exact Set.disjoint_left.1 pF.sides.2.2.1 hx2 (right ⟨hx1, h3⟩)
      · obtain ⟨δ, hδ, -, hx3, hx4⟩ := shift_open (isOpen_ball.inter pF.sides.1) ⟨hx1, hx2⟩
        exact Set.disjoint_left.1 pF.sides.2.2.1 hx4 (ray_down D (by simp; linarith) (low _ hx3))
    · have sm : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → w + ((ε / 3 * a : ℝ) : ℂ) + ((ε / 3 * b : ℝ) : ℂ) * Complex.I ∈ ball w ε := by
        intro a b ha hb
        rw [mem_ball, dist_eq_norm, show w + ((ε / 3 * a : ℝ) : ℂ) + ((ε / 3 * b : ℝ) : ℂ) * Complex.I - w =
          ((ε / 3 * a : ℝ) : ℂ) + ((ε / 3 * b : ℝ) : ℂ) * Complex.I by ring]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by linarith : 0 < ε / 3)]
        nlinarith
      have up := side (ball w ε ∩ {z | H < z.im}) ((convex_ball w ε).inter (convex_halfSpace_im_gt H)).isPreconnected
        (fun z hz => offF z hz.1 ((lt_or_ge 0 z.re).imp id fun h => ⟨h, hz.2⟩))
        ⟨_, ⟨sm 1 1 (by simp) (by simp), by simp [h]; linarith⟩, right ⟨sm 1 1 (by simp) (by simp), by simp [hr]; linarith⟩⟩
      refine Set.disjoint_left.1 pF.sides.2.2.1 (ray_up D ?_ ?_) (up ⟨sm (-1) 1 (by simp) (by simp), ?_⟩)
      · simp [hr]; linarith
      · simp [h]; linarith
      · simp [h]; linarith
  rcases D.range_iff.1 hw with ⟨a, b⟩ | ⟨a, b⟩ | ⟨s, hs, rfl⟩
  · exact vert (le_antisymm a h0) (by rw [b]; exact ⟨h2.le, le_rfl⟩)
  · rw [uIcc_of_le h2.le] at b; exact vert a b
  · rcases hs.eq_or_lt with rfl | hs
    · rfl
    · refine absurd (closure_minimal (fun z hz => ?_) isClosed_closure hcl) (D.tail_off hb hs)
      rw [_root_.mem_closure_iff]
      intro O hO hzO
      obtain ⟨x, hx1, hx2⟩ := _root_.mem_closure_iff.1 hz.2.1 _ (hO.inter oD) ⟨hzO, hz.1⟩
      exact ⟨x, hx1.1, hx2, hx1.2⟩

/-- **A simple path which ends elsewhere does not enter it.** -/
theorem mid_low (D : Dev f e s₀ H) (h1 : e ≤ (f s₀).im) (h2 : (f s₀).im < H) (hoff : ∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H)
    {P : ℝ → ℂ} (hc : ContinuousOn P (Icc 0 1)) (hi : InjOn P (Icc 0 1)) (hP0 : P 0 = (H : ℂ) * Complex.I)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ closure (upSet f) ∧ 0 ≤ (P t).re)
    (hend : P 1 ∈ range (dev f s₀ H) ∨ ∀ t ∈ Icc 0 s₀, (f t).re < (P 1).re) : ∀ t ∈ Icc (0 : ℝ) 1, P t ∉ downSet (dev f s₀ H) := by
  have pF := D.dev_proper
  have hb : Below f (dev f s₀ H) := below_of_up D.proper pF (D.above h1 h2)
  have oD := pF.sides.2.1
  have onF : ∀ {z}, z ∈ range (dev f s₀ H) → z ∉ downSet (dev f s₀ H) := by rintro _ ⟨t, rfl⟩; exact (range_notMem_sides pF t).2
  have b0 : P 0 ∉ downSet (dev f s₀ H) := onF ⟨0, by rw [dev_left le_rfl, hP0]; simp⟩
  have b1 : P 1 ∉ downSet (dev f s₀ H) := by
    rcases hend with h | h
    · exact onF h
    intro hd
    have h3 : P 1 ∉ downSet f := (mem_closure_upSet D.proper).1 (hin 1 ⟨zero_le_one, le_rfl⟩).1
    have hpos : 0 < (P 1).re := (D.pos 0 le_rfl).trans_lt (h 0 ⟨le_rfl, D.s0⟩)
    by_cases h4 : P 1 ∈ upSet f
    · obtain ⟨r, hr, ⟨s, hs, he⟩, -⟩ := D.run_right hb ⟨h4, hd⟩ hpos
      have h5 := congrArg Complex.re he
      simp at h5
      rcases lt_or_ge s 0 with h6 | h6
      · have := D.neg h6; linarith
      · have := h s ⟨h6, hs.le⟩; linarith
    · obtain ⟨s, hs⟩ := mem_range_of_notMem D.proper h4 h3
      rcases le_or_gt s s₀ with h5 | h5
      · rcases lt_or_ge s 0 with h6 | h6
        · have := D.neg h6; rw [hs] at this; linarith
        · have := h s ⟨h6, h5⟩; rw [hs] at this; exact lt_irrefl _ this
      · exact onF (D.range_iff.2 (Or.inr (Or.inr ⟨s, h5.le, hs⟩))) hd
  intro t₀ ht₀ hd
  -- the ends of a stay in the bag
  have fin : ∀ x ∈ Icc (0 : ℝ) 1, P x ∉ downSet (dev f s₀ H) → x ∈ closure {t ∈ Icc (0 : ℝ) 1 | P t ∈ downSet (dev f s₀ H)} → P x = f s₀ := by
    intro x hx hxd hcl
    have h3 : P x ∈ closure (Bag f s₀ H) := by
      refine closure_mono ?_ (((hc x hx).mono (fun t (ht : _ ∧ _) => ht.1)).mem_closure_image hcl)
      rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩; exact ⟨ht', hin t ht⟩
    have h4 : P x ∉ upSet (dev f s₀ H) := (mem_closure_downSet pF).1 (closure_mono (fun z hz => hz.1) h3)
    exact pinch D h1 h2 hoff (mem_range_of_notMem pF h4 hxd) (hin x hx).2 h3
  have cl : IsClosed (Icc (0 : ℝ) 1 ∩ P ⁻¹' (downSet (dev f s₀ H))ᶜ) := hc.preimage_isClosed_of_isClosed isClosed_Icc oD.isClosed_compl
  set A := Icc (0 : ℝ) 1 ∩ P ⁻¹' (downSet (dev f s₀ H))ᶜ
  have hA0 : (0 : ℝ) ∈ A ∩ Iic t₀ := ⟨⟨⟨le_rfl, zero_le_one⟩, b0⟩, ht₀.1⟩
  have hA1 : (1 : ℝ) ∈ A ∩ Ici t₀ := ⟨⟨⟨zero_le_one, le_rfl⟩, b1⟩, ht₀.2⟩
  have u := (cl.inter isClosed_Iic).csSup_mem ⟨0, hA0⟩ ⟨t₀, fun t ht => ht.2⟩
  have v := (cl.inter isClosed_Ici).csInf_mem ⟨1, hA1⟩ ⟨t₀, fun t ht => ht.2⟩
  have hu' : ∀ t ∈ A ∩ Iic t₀, t ≤ sSup (A ∩ Iic t₀) := fun t ht => le_csSup ⟨t₀, fun t ht => ht.2⟩ ht
  have hv' : ∀ t ∈ A ∩ Ici t₀, sInf (A ∩ Ici t₀) ≤ t := fun t ht => csInf_le ⟨t₀, fun t ht => ht.2⟩ ht
  set x := sSup (A ∩ Iic t₀)
  set y := sInf (A ∩ Ici t₀)
  have hx : x < t₀ := lt_of_le_of_ne u.2 fun h => u.1.2 (by rw [h]; exact hd)
  have hy : t₀ < y := lt_of_le_of_ne v.2 fun h => v.1.2 (by rw [← h]; exact hd)
  have e1 := fin x u.1.1 u.1.2 (by
    have : x ∈ closure (Ioc x t₀) := by rw [closure_Ioc hx.ne]; exact ⟨le_rfl, hx.le⟩
    refine closure_mono (fun t ht => ?_) this
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨u.1.1.1.trans ht.1.le, ht.2.trans ht₀.2⟩
    exact ⟨htI, by_contra fun h => absurd (hu' t ⟨⟨htI, h⟩, ht.2⟩) (not_le.2 ht.1)⟩)
  have e2 := fin y v.1.1 v.1.2 (by
    have : y ∈ closure (Ico t₀ y) := by rw [closure_Ico hy.ne]; exact ⟨hy.le, le_rfl⟩
    refine closure_mono (fun t ht => ?_) this
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans ht.1, ht.2.le.trans v.1.1.2⟩
    exact ⟨htI, by_contra fun h => absurd (hv' t ⟨⟨htI, h⟩, ht.1⟩) (not_le.2 ht.2)⟩)
  have := hi u.1.1 v.1.1 (e1.trans e2.symm)
  linarith

/-- **A walk between the old lines stays between the new ones.** -/
theorem mid_of_lane (X : Duo f g e e' s₀ s₀' H M Y Y') (hoff : ∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H)
    (hoff' : ∀ s, (g s).re = 0 → (g s).im ∉ Ico H (g s₀').im)
    {P : ℝ → ℂ} (hc : ContinuousOn P (Icc 0 1)) (hi : InjOn P (Icc 0 1)) (hP0 : P 0 = (H : ℂ) * Complex.I)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ closure (Gap f g) ∧ 0 ≤ (P t).re)
    (hend : (P 1 ∈ range (dev f s₀ H) ∧ P 1 ∈ range (dev g s₀' H)) ∨ (∀ t ∈ Icc 0 s₀, (f t).re < (P 1).re) ∧ ∀ t ∈ Icc 0 s₀', (g t).re < (P 1).re) :
    ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ Mid (dev f s₀ H) (dev g s₀' H) := by
  have a := mid_low X.D X.low X.lt hoff hc hi hP0 (fun t ht => ⟨closure_mono (fun z hz => hz.1) (hin t ht).1, (hin t ht).2⟩)
    (hend.imp And.left And.left)
  have b := mid_low X.D'.conj (neg_le_neg X.high) (neg_lt_neg X.lt') (P := fun t => star (P t)) (fun s hs h => hoff' s hs ?_)
    (continuous_star.comp_continuousOn hc) (fun x hx y hy h => hi hx hy (star_injective h)) (by rw [hP0]; exact star_I H)
    (fun t ht => ⟨?_, (hin t ht).2⟩) (hend.imp (fun h => ?_) And.right)
  · refine fun t ht => ⟨a t ht, fun h => b t ht ?_⟩
    rw [dev_cj, mem_down_cj]; exact h
  · have h3 : (cj g s).im = -(g s).im := rfl
    have h4 : (cj g s₀').im = -(g s₀').im := rfl
    rw [h3, h4] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · have h3 := image_closure_subset_closure_image (f := (star : ℂ → ℂ)) continuous_star (s := Gap f g)
    refine closure_mono ?_ (h3 ⟨_, (hin t ht).1, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩; exact (mem_up_cj g z).2 hz.2
  · obtain ⟨t, ht⟩ := h.2
    rw [dev_cj]; exact ⟨t, congrArg star ht⟩

end IGBlueprint.Lib.N79_1RulPas
