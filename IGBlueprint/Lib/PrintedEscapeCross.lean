import IGBlueprint.Lib.PrintedEscapeHighF
import IGBlueprint.Lib.PrintedEscapeLoop

/-!
# The crossing bound for every `κ < 4`, with no injectivity of the lines

For `κ > 8/3` a line touches itself, so neither the walls nor their arcs are injective. A line is
still locally injective and never runs along a stretch of itself or of a line of the other family.
So the two walls of a mark, cut into short pieces, are finitely many simple arcs which meet in a
totally disconnected set `C`. Arcs no two of which share a stretch cannot all leave a small
neighbourhood of `C`, and a connected set close to `C` is small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq disj_sides cover_sides tr_closure)

/-! ### Totally disconnected compact sets -/

/-- Disjoint closed parts of a compact totally disconnected set are separated by a relatively
clopen part of it. -/
theorem split_td {G A B : Set ℂ} (hG : IsCompact G) (hd : IsTotallyDisconnected G)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ G1 G2 : Set ℂ, IsCompact G1 ∧ IsCompact G2 ∧ Disjoint G1 G2 ∧ G = G1 ∪ G2 ∧
      G ∩ A ⊆ G1 ∧ G ∩ B ⊆ G2 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG
  have : TotallyDisconnectedSpace G := totallyDisconnectedSpace_subtype_iff.2 hd
  obtain ⟨C, hC, hZ, hU⟩ := exists_clopen_of_closed_subset_open
    (X := G) (Z := Subtype.val ⁻¹' A) (U := (Subtype.val ⁻¹' B)ᶜ)
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val).isOpen_compl
    (fun x hx hx' => Set.disjoint_left.1 hAB hx hx')
  refine ⟨Subtype.val '' C, Subtype.val '' Cᶜ, hC.1.isCompact.image continuous_subtype_val,
    hC.compl.1.isCompact.image continuous_subtype_val,
    (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · rintro x ⟨hxG, hxA⟩
    exact ⟨⟨x, hxG⟩, hZ hxA, rfl⟩
  · rintro x ⟨hxG, hxB⟩
    exact ⟨⟨x, hxG⟩, fun h => hU h hxB, rfl⟩

theorem td_union {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G)
    (hFd : IsTotallyDisconnected F) (hGd : IsTotallyDisconnected G) :
    IsTotallyDisconnected (F ∪ G) := by
  intro S hS hSc x hx y hy
  by_contra hxy
  set e := dist x y / 3 with he
  have d0 := dist_pos.2 hxy
  have e0 : 0 ≤ e := by rw [he]; positivity
  have hdis : Disjoint (closedBall x e) (closedBall y e) :=
    closedBall_disjoint_closedBall (by rw [he]; linarith)
  obtain ⟨G1, G2, c1, c2, d12, eG, gA, gB⟩ :=
    split_td hG hGd isClosed_closedBall isClosed_closedBall hdis
  have h1 : IsCompact (closedBall x e ∪ G1) := (isCompact_closedBall x e).union c1
  have h2 : IsCompact (closedBall y e ∪ G2) := (isCompact_closedBall y e).union c2
  have h12 : Disjoint (closedBall x e ∪ G1) (closedBall y e ∪ G2) := by
    refine Disjoint.union_left (Disjoint.union_right hdis ?_) (Disjoint.union_right ?_ d12)
    · refine Set.disjoint_left.2 fun z hz hz2 => ?_
      exact Set.disjoint_left.1 d12 (gA ⟨eG ▸ Or.inr hz2, hz⟩) hz2
    · refine Set.disjoint_left.2 fun z hz1 hz => ?_
      exact Set.disjoint_left.1 d12 hz1 (gB ⟨eG ▸ Or.inl hz1, hz⟩)
  obtain ⟨δ, δ0, hδ⟩ := h12.exists_cthickenings h1 h2.isClosed
  set P := thickening δ (closedBall x e ∪ G1) with hP
  set Q := thickening δ (closedBall y e ∪ G2) with hQ
  have hPQ : Disjoint (closure P) (closure Q) :=
    hδ.mono (closure_thickening_subset_cthickening _ _)
      (closure_thickening_subset_cthickening _ _)
  obtain ⟨F1, F2, f1, f2, f12, eF, fA, fB⟩ :=
    split_td hF hFd isClosed_closure isClosed_closure hPQ
  have hd1 : Disjoint (closure P ∪ F1) (closure Q ∪ F2) := by
    refine Disjoint.union_left (Disjoint.union_right hPQ ?_) (Disjoint.union_right ?_ f12)
    · refine Set.disjoint_left.2 fun z hz hz2 => ?_
      exact Set.disjoint_left.1 f12 (fA ⟨eF ▸ Or.inr hz2, hz⟩) hz2
    · refine Set.disjoint_left.2 fun z hz1 hz => ?_
      exact Set.disjoint_left.1 f12 hz1 (fB ⟨eF ▸ Or.inl hz1, hz⟩)
  have hxP : x ∈ closure P := subset_closure
    (self_subset_thickening δ0 _ (Or.inl (mem_closedBall_self e0)))
  have hyQ : y ∈ closure Q := subset_closure
    (self_subset_thickening δ0 _ (Or.inl (mem_closedBall_self e0)))
  have hcov : S ⊆ (closure P ∪ F1) ∪ (closure Q ∪ F2) := by
    intro z hz
    rcases hS hz with h | h
    · rw [eF] at h
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rw [eG] at h
      rcases h with h | h
      · exact Or.inl (Or.inl (subset_closure (self_subset_thickening δ0 _ (Or.inr h))))
      · exact Or.inr (Or.inl (subset_closure (self_subset_thickening δ0 _ (Or.inr h))))
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hSc _ _
    (isClosed_closure.union f1.isClosed) (isClosed_closure.union f2.isClosed) hcov
    ⟨x, hx, Or.inl hxP⟩ ⟨y, hy, Or.inl hyQ⟩
  exact Set.disjoint_left.1 hd1 hz1 hz2

theorem td_biUnion {ι : Type*} (s : Finset ι) (F : ι → Set ℂ) (hF : ∀ i ∈ s, IsCompact (F i))
    (hd : ∀ i ∈ s, IsTotallyDisconnected (F i)) : IsTotallyDisconnected (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S hS _ x hx
    simpa using hS hx
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact td_union (hF a (Finset.mem_insert_self _ _))
      (s.isCompact_biUnion fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (hd a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- A connected set close to a compact totally disconnected set is small. -/
theorem small_of_td {C : Set ℂ} (hC : IsCompact C) (hd : IsTotallyDisconnected C) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ T : Set ℂ, IsPreconnected T → T ⊆ thickening ε C →
      ∀ y ∈ T, ∀ z ∈ T, dist y z < η := by
  have key : ∀ (s : Finset ℂ) (C : Set ℂ), IsCompact C → IsTotallyDisconnected C →
      C ⊆ ⋃ c ∈ s, ball c (η / 8) → ∃ ε > 0, ∀ T : Set ℂ, IsPreconnected T →
      T ⊆ thickening ε C → ∀ y ∈ T, ∀ z ∈ T, dist y z < η := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro C _ _ h
      have : C = ∅ := subset_empty_iff.1 (by simpa using h)
      refine ⟨1, one_pos, fun T _ hT y hy => ?_⟩
      simpa [this] using hT hy
    | insert a s ha ih =>
      intro C hC hd h
      set O := ⋃ c ∈ s, ball c (η / 8) with hO
      have hOo : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
      have hAB : Disjoint (C \ O) (C \ ball a (η / 8)) := by
        refine Set.disjoint_left.2 fun x h1 h2 => ?_
        have := h h1.1
        rw [Finset.set_biUnion_insert] at this
        rcases this with h3 | h3
        · exact h2.2 h3
        · exact h1.2 h3
      obtain ⟨G1, G2, c1, c2, d12, eG, gA, gB⟩ := split_td hC hd
        (hC.diff hOo).isClosed (hC.diff isOpen_ball).isClosed hAB
      have s1 : G1 ⊆ C := eG ▸ subset_union_left
      have s2 : G2 ⊆ C := eG ▸ subset_union_right
      have b1 : G1 ⊆ ball a (η / 8) := fun x hx => by
        by_contra hcon
        exact Set.disjoint_left.1 d12 hx (gB ⟨s1 hx, s1 hx, hcon⟩)
      have b2 : G2 ⊆ O := fun x hx => by
        by_contra hcon
        exact Set.disjoint_left.1 d12 (gA ⟨s2 hx, s2 hx, hcon⟩) hx
      obtain ⟨δ, δ0, hδ⟩ := d12.exists_thickenings c1 c2.isClosed
      obtain ⟨ε, ε0, hε⟩ := ih G2 c2 (fun u hu => hd u (hu.trans s2)) b2
      refine ⟨min δ (min ε (η / 8)), lt_min δ0 (lt_min ε0 (by positivity)), fun T hT hsub => ?_⟩
      set m := min δ (min ε (η / 8)) with hm
      rw [eG, thickening_union] at hsub
      rcases hT.subset_or_subset isOpen_thickening isOpen_thickening
        (hδ.mono (thickening_mono (min_le_left _ _) _) (thickening_mono (min_le_left _ _) _))
        hsub with h1 | h1
      · intro y hy z hz
        have near : ∀ w ∈ T, dist w a < η / 4 := fun w hw => by
          obtain ⟨g, hg, hwg⟩ := mem_thickening_iff.1 (h1 hw)
          have h3 : dist g a < η / 8 := b1 hg
          have h4 : m ≤ η / 8 := (min_le_right _ _).trans (min_le_right _ _)
          linarith [dist_triangle w g a]
        linarith [near y hy, near z hz, dist_triangle_right y z a]
      · exact hε T hT (h1.trans (thickening_mono
          ((min_le_right _ _).trans (min_le_left _ _)) _))
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun c => ball c (η / 8)) fun c _ =>
    ball_mem_nhds c (by positivity)
  exact key t C hC hd ht

/-! ### Arcs in finitely many simple arcs -/

theorem contOn_invFunOn {β : ℝ → ℂ} {I : Set ℝ} (hI : IsCompact I) (hβ : Continuous β)
    (hi : InjOn β I) : ContinuousOn (Function.invFunOn β I) (β '' I) := by
  refine continuousOn_iff_isClosed.2 fun t ht =>
    ⟨β '' (t ∩ I), ((hI.inter_left ht).image hβ).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨h1, Function.invFunOn_mem h2⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨r, ⟨hr, hrI⟩, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    show Function.invFunOn β I (β r) ∈ t
    rw [hi.leftInvOn_invFunOn hrI]
    exact hr

/-- Two simple arcs with no common stretch meet in a totally disconnected set. -/
theorem td_inter {β γ : ℝ → ℂ} {I J : Set ℝ} (hI : IsCompact I) (hβ : Continuous β)
    (hi : InjOn β I) (h : ∀ p q, p < q → Icc p q ⊆ I → ¬ β '' Icc p q ⊆ γ '' J) :
    IsTotallyDisconnected (β '' I ∩ γ '' J) := by
  intro S hS hSc x hx y hy
  have inv : ∀ z ∈ S, β (Function.invFunOn β I z) = z := fun z hz =>
    Function.invFunOn_eq (hS hz).1
  have hc := hSc.image _ ((contOn_invFunOn hI hβ hi).mono fun z hz => (hS hz).1)
  have sub : (Function.invFunOn β I '' S).Subsingleton := by
    intro a ha b hb
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this hb ha (Ne.symm hab) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
    have hsub := hc.Icc_subset ha hb
    have m : ∀ r ∈ Icc a b, r ∈ I ∧ β r ∈ γ '' J := fun r hr => by
      obtain ⟨z, hz, rfl⟩ := hsub hr
      exact ⟨Function.invFunOn_mem (hS hz).1, (inv z hz).symm ▸ (hS hz).2⟩
    refine h a b hlt (fun r hr => (m r hr).1) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (m r hr).2
  have := sub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [← inv x hx, ← inv y hy, this]

/-- **Arcs in finitely many simple arcs.** Arcs of a definite size, lying in finitely many simple
arcs with no common stretch, cannot be infinitely many without two of them sharing a stretch. No
arc of the family need be injective. -/
theorem arcs_in_arcs {ι : Type*} [Finite ι] (β : ι → ℝ → ℂ) (u v : ι → ℝ)
    (hβ : ∀ i, Continuous (β i)) (hi : ∀ i, InjOn (β i) (Icc (u i) (v i)))
    (hsep : ∀ i j, i ≠ j → ∀ p q, p < q → Icc p q ⊆ Icc (u i) (v i) →
      ¬ β i '' Icc p q ⊆ β j '' Icc (u j) (v j))
    (α : ℕ → ℝ → ℂ) (hα : ∀ n, Continuous (α n)) (a b : ℕ → ℝ) (hab : ∀ n, a n ≠ b n)
    (hin : ∀ n, α n '' uIcc (a n) (b n) ⊆ ⋃ i, β i '' Icc (u i) (v i))
    {η : ℝ} (hη : 0 < η) (hd : ∀ n, η ≤ dist (α n (a n)) (α n (b n)))
    (hno : ∀ m n, m ≠ n → ∀ p q, p < q → Icc p q ⊆ uIcc (a m) (b m) →
      ¬ α m '' Icc p q ⊆ α n '' uIcc (a n) (b n)) : False := by
  classical
  have := Fintype.ofFinite ι
  have hK : ∀ i, IsCompact (β i '' Icc (u i) (v i)) := fun i => isCompact_Icc.image (hβ i)
  set s : Finset (ι × ι) := Finset.univ.filter (fun p => p.1 ≠ p.2) with hs
  set C : Set ℂ := ⋃ p ∈ s, β p.1 '' Icc (u p.1) (v p.1) ∩ β p.2 '' Icc (u p.2) (v p.2) with hCd
  have hC : IsCompact C := s.isCompact_biUnion fun p _ => (hK p.1).inter (hK p.2)
  have hCtd : IsTotallyDisconnected C := by
    refine td_biUnion s _ (fun p _ => (hK p.1).inter (hK p.2)) fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    exact td_inter isCompact_Icc (hβ _) (hi _) (hsep _ _ hne)
  have memC : ∀ i j, i ≠ j → ∀ y, y ∈ β i '' Icc (u i) (v i) → y ∈ β j '' Icc (u j) (v j) →
      y ∈ C := fun i j hij y h1 h2 =>
    mem_biUnion (x := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩) ⟨h1, h2⟩
  obtain ⟨ε, ε0, hsmall⟩ := small_of_td hC hCtd hη
  have hJ : ∀ n, IsPreconnected (α n '' uIcc (a n) (b n)) := fun n =>
    isPreconnected_uIcc.image _ (hα n).continuousOn
  have hex : ∀ n, ∃ x ∈ α n '' uIcc (a n) (b n), x ∉ thickening ε C := by
    intro n
    by_contra hcon
    push Not at hcon
    exact absurd (hsmall _ (hJ n) hcon _ (mem_image_of_mem _ left_mem_uIcc) _
      (mem_image_of_mem _ right_mem_uIcc)) (not_lt.2 (hd n))
  choose x hxJ hxC using hex
  have hxs : ∀ n, ∃ i, x n ∈ β i '' Icc (u i) (v i) := fun n => by
    simpa using hin n (hxJ n)
  choose ix hix using hxs
  obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber ix
  have hfib : (ix ⁻¹' {i}).Infinite := infinite_coe_iff.1 hinf
  set I : Set ℝ := Icc (u i) (v i) with hI
  obtain ⟨h, h0, huc⟩ : ∃ h > 0, ∀ r ∈ Icc (u i - 1) (v i + 1), ∀ t ∈ Icc (u i - 1) (v i + 1),
      |r - t| ≤ h → dist (β i r) (β i t) < min ε (η / 2) := by
    obtain ⟨d, d0, hdd⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := u i - 1) (b := v i + 1)).uniformContinuousOn_of_continuous
        (hβ i).continuousOn) (min ε (η / 2)) (lt_min ε0 (by positivity))
    refine ⟨d / 2, by positivity, fun r hr t ht hrt => hdd r hr t ht ?_⟩
    rw [Real.dist_eq]; linarith
  set h' := min h 1 with hh'
  have h'0 : 0 < h' := lt_min h0 one_pos
  -- each arc covers a stretch of the piece next to its far point
  have side : ∀ n, ix n = i → ∃ s0 ∈ I, β i s0 = x n ∧ ∃ l ∈ I, |l - s0| ≤ h' ∧
      |l + h' - s0| ≤ h' ∧ s0 ∈ Icc l (l + h') ∧
      ∀ r ∈ Icc l (l + h'), r ∈ I ∧ β i r ∈ α n '' uIcc (a n) (b n) := by
    intro n hn
    obtain ⟨s0, hs0, es0⟩ := hn ▸ hix n
    refine ⟨s0, hs0, es0, ?_⟩
    set T := α n '' uIcc (a n) (b n) with hT
    have hsT : β i s0 ∈ T := es0.symm ▸ hxJ n
    have main : (∀ r ∈ Icc s0 (s0 + h'), r ∈ I ∧ β i r ∈ T) ∨
        (∀ r ∈ Icc (s0 - h') s0, r ∈ I ∧ β i r ∈ T) := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hR, hL⟩ := hcon
      push Not at hR hL
      obtain ⟨r2, hr2, n2⟩ := hR
      obtain ⟨r1, hr1, n1⟩ := hL
      have l1 : r1 < s0 := lt_of_le_of_ne hr1.2 fun e => n1 (e ▸ hs0) (e ▸ hsT)
      have l2 : s0 < r2 := lt_of_le_of_ne hr2.1 fun e => n2 (e ▸ hs0) (e ▸ hsT)
      have near : ∀ r ∈ I, r ∈ Icc r1 r2 → dist (β i r) (x n) < min ε (η / 2) := by
        intro r hr hr'
        rw [← es0]
        refine huc r ⟨by linarith [hr.1], by linarith [hr.2]⟩ s0
          ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (abs_le.2 ⟨?_, ?_⟩)
        · linarith [hr'.1, hr1.1, min_le_left h 1]
        · linarith [hr'.2, hr2.2, min_le_left h 1]
      set K : Set ℂ := (⋃ j ∈ Finset.univ.erase i, β j '' Icc (u j) (v j)) ∪
        β i '' (I \ Ioo r1 r2) with hKd
      have hKc : IsCompact K := ((Finset.univ.erase i).isCompact_biUnion fun j _ => hK j).union
        ((isCompact_Icc.diff isOpen_Ioo).image (hβ i))
      have hLc : IsCompact (β i '' (I ∩ Icc r1 r2)) :=
        (isCompact_Icc.inter_right isClosed_Icc).image (hβ i)
      have inK : ∀ y ∈ T, y ∉ K → y ∈ β i '' (I ∩ Ioo r1 r2) := by
        intro y hy hyK
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hin n hy)
        by_cases hji : j = i
        · subst hji
          obtain ⟨r, hr, rfl⟩ := hj
          by_cases hr' : r ∈ Ioo r1 r2
          · exact ⟨r, ⟨hr, hr'⟩, rfl⟩
          · exact absurd (Or.inr ⟨r, ⟨hr, hr'⟩, rfl⟩) hyK
        · exact absurd (Or.inl (mem_biUnion (x := j)
            (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩) hj)) hyK
      have hcov : T ⊆ Kᶜ ∪ (β i '' (I ∩ Icc r1 r2))ᶜ := by
        intro y hy
        by_contra hcon
        rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hcon
        obtain ⟨hyK, r, hr, rfl⟩ := hcon
        rcases hyK with hyK | ⟨r', hr', e'⟩
        · obtain ⟨j, hj, hy'⟩ := mem_iUnion₂.1 hyK
          have hCy := memC i j (Finset.mem_erase.1 hj).1.symm _ (mem_image_of_mem _ hr.1) hy'
          refine hxC n (mem_thickening_iff.2 ⟨_, hCy, ?_⟩)
          rw [dist_comm]
          exact (near r hr.1 hr.2).trans_le (min_le_left _ _)
        · have : r' = r := hi i hr'.1 hr.1 e'
          subst this
          have : r' = r1 ∨ r' = r2 := by
            rcases hr.2.1.eq_or_lt with h1 | h1
            · exact Or.inl h1.symm
            rcases hr.2.2.eq_or_lt with h2 | h2
            · exact Or.inr h2
            exact absurd ⟨h1, h2⟩ hr'.2
          rcases this with rfl | rfl
          · exact n1 hr.1 hy
          · exact n2 hr.1 hy
      have hx1 : x n ∈ Kᶜ := by
        rintro (hk | ⟨r, hr, er⟩)
        · obtain ⟨j, hj, hy'⟩ := mem_iUnion₂.1 hk
          have hCy := memC i j (Finset.mem_erase.1 hj).1.symm _ ⟨s0, hs0, es0⟩ hy'
          exact hxC n (self_subset_thickening ε0 _ hCy)
        · have : r = s0 := hi i hr.1 hs0 (er.trans es0.symm)
          exact hr.2 (this.symm ▸ ⟨l1, l2⟩)
      obtain ⟨y0, hy0, hfar⟩ : ∃ y ∈ T, η / 2 ≤ dist y (x n) := by
        by_contra hcon
        push Not at hcon
        have h1 := hcon _ (mem_image_of_mem _ left_mem_uIcc)
        have h2 := hcon _ (mem_image_of_mem _ right_mem_uIcc)
        linarith [hd n, dist_triangle_right (α n (a n)) (α n (b n)) (x n)]
      have hy2 : y0 ∈ (β i '' (I ∩ Icc r1 r2))ᶜ := by
        rintro ⟨r, hr, rfl⟩
        exact absurd (near r hr.1 hr.2) (not_lt.2 ((min_le_right _ _).trans hfar))
      obtain ⟨y, hy, hy3, hy4⟩ := hJ n _ _ hKc.isClosed.isOpen_compl
        hLc.isClosed.isOpen_compl hcov ⟨x n, hxJ n, hx1⟩ ⟨y0, hy0, hy2⟩
      obtain ⟨r, hr, er⟩ := inK y hy hy3
      exact hy4 ⟨r, ⟨hr.1, Ioo_subset_Icc_self hr.2⟩, er⟩
    rcases main with m | m
    · refine ⟨s0, hs0, ?_, ?_, ⟨le_rfl, by linarith⟩, m⟩
      · simpa using h'0.le
      · rw [add_sub_cancel_left, abs_of_pos h'0]
    · refine ⟨s0 - h', (m _ ⟨le_rfl, by linarith⟩).1, ?_, ?_, ⟨by linarith, by linarith⟩, ?_⟩
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos h'0]
      · rw [sub_add_cancel, sub_self, abs_zero]; exact h'0.le
      · rwa [sub_add_cancel]
  -- two of the arcs cover a common stretch
  set f := hfib.natEmbedding with hf
  have hf' : ∀ k, ix (f k).1 = i := fun k => (f k).2
  choose s0 hs0 es0 l hl h1 h2 h3 h4 using fun k => side (f k).1 (hf' k)
  obtain ⟨t, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hl
  have hC2 := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hC2 (h' / 2) (by positivity)
  have hclose := hN N le_rfl (N + 1) (Nat.le_succ N)
  obtain ⟨k1, k2, hk, hkl⟩ : ∃ k1 k2 : ℕ, k1 ≠ k2 ∧ |l k1 - l k2| < h' / 2 :=
    ⟨φ N, φ (N + 1), (hφ (Nat.lt_succ_self N)).ne, by
      rw [← Real.dist_eq]; exact hclose⟩
  have hmn : (f k1).1 ≠ (f k2).1 := fun e => hk (f.injective (Subtype.ext e))
  set m := (f k1).1 with hm
  set n := (f k2).1 with hn
  set p := max (l k1) (l k2) with hp
  set q := p + h' / 2 with hq
  have hpq : p < q := by rw [hq]; linarith
  have habs := abs_lt.1 hkl
  have in1 : Icc p q ⊆ Icc (l k1) (l k1 + h') := Icc_subset_Icc (le_max_left _ _) (by
    have : p ≤ l k1 + h' / 2 := max_le (by linarith) (by linarith [habs.1])
    linarith)
  have in2 : Icc p q ⊆ Icc (l k2) (l k2 + h') := Icc_subset_Icc (le_max_right _ _) (by
    have : p ≤ l k2 + h' / 2 := max_le (by linarith [habs.2]) (by linarith)
    linarith)
  set K : Set ℂ := (⋃ j ∈ Finset.univ.erase i, β j '' Icc (u j) (v j)) ∪
    β i '' (I \ Ioo p q) with hKd
  have hKc : IsCompact K := ((Finset.univ.erase i).isCompact_biUnion fun j _ => hK j).union
    ((isCompact_Icc.diff isOpen_Ioo).image (hβ i))
  set r0 := (p + q) / 2 with hr0
  have hr0' : r0 ∈ Ioo p q := ⟨by rw [hr0]; linarith, by rw [hr0]; linarith⟩
  have hr0m := h4 k1 r0 (in1 (Ioo_subset_Icc_self hr0'))
  have free : β i r0 ∉ K := by
    rintro (hk | ⟨r, hr, er⟩)
    · obtain ⟨j, hj, hy'⟩ := mem_iUnion₂.1 hk
      have hCy := memC i j (Finset.mem_erase.1 hj).1.symm _ (mem_image_of_mem _ hr0m.1) hy'
      refine hxC m (mem_thickening_iff.2 ⟨_, hCy, ?_⟩)
      rw [dist_comm, ← es0 k1]
      have hr1 := in1 (Ioo_subset_Icc_self hr0')
      have hs1 := h3 k1
      have hsI := hs0 k1
      refine (huc r0 ⟨by linarith [hr0m.1.1], by linarith [hr0m.1.2]⟩ (s0 k1)
        ⟨by linarith [hsI.1], by linarith [hsI.2]⟩ (abs_le.2 ⟨?_, ?_⟩)).trans_le (min_le_left _ _)
      · linarith [hr1.1, hs1.2, min_le_left h 1]
      · linarith [hr1.2, hs1.1, min_le_left h 1]
    · have : r = r0 := hi i hr.1 hr0m.1 er
      exact hr.2 (this.symm ▸ hr0')
  obtain ⟨t0, ht0, et0⟩ := hr0m.2
  have hlt : min (a m) (b m) < max (a m) (b m) := min_lt_max.2 (hab m)
  obtain ⟨p', q', hpq', hsub'⟩ : ∃ p' q' : ℝ, p' < q' ∧
      Icc p' q' ⊆ α m ⁻¹' Kᶜ ∩ uIcc (a m) (b m) := by
    have hO : IsOpen (α m ⁻¹' Kᶜ) := hKc.isClosed.isOpen_compl.preimage (hα m)
    have h5 : t0 ∈ closure (Ioo (min (a m) (b m)) (max (a m) (b m))) := by
      rw [closure_Ioo hlt.ne]; exact ht0
    obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.1 h5 _ hO (by
      show α m t0 ∈ Kᶜ
      rw [et0]; exact free)
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) y ⟨hy1, hy2⟩
    refine ⟨y - ρ / 2, y + ρ / 2, by linarith, fun z hz => ?_⟩
    have := hρ (show z ∈ ball y ρ by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩
  refine hno m n hmn p' q' hpq' (fun z hz => (hsub' hz).2) ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hK1, hJ1⟩ := hsub' ht
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hin m (mem_image_of_mem _ hJ1))
  by_cases hji : j = i
  · rw [hji] at hj
    obtain ⟨r, hr, er⟩ := hj
    have hr' : r ∈ Ioo p q := by
      by_contra hcon
      exact hK1 (Or.inr ⟨r, ⟨hr, hcon⟩, er⟩)
    rw [← er]
    exact (h4 k2 r (in2 (Ioo_subset_Icc_self hr'))).2
  · exact absurd (Or.inl (mem_biUnion (x := j)
      (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩) hj)) hK1

/-! ### Lines which do not run along a stretch -/

/-- A common stretch of two locally injective paths gives a matched arc of times. -/
theorem run_of_shared {x y : ℝ → ℂ} (hx : Continuous x) (hy : Continuous y) (lx : ∀ t, LocArc x t)
    (ly : ∀ t, LocArc y t) {a b c d : ℝ} (hab : a < b) (hsh : x '' Icc a b ⊆ y '' Icc c d) :
    ∃ a2 b2 : ℝ, ∃ f : ℝ → ℝ, a2 ∈ Icc a b ∧ b2 ∈ Icc a b ∧ a2 < b2 ∧
      ContinuousOn f (Icc a2 b2) ∧ (StrictMonoOn f (Icc a2 b2) ∨ StrictAntiOn f (Icc a2 b2)) ∧
      ∀ r ∈ Icc a2 b2, f r ∈ Icc c d ∧ y (f r) = x r := by
  obtain ⟨δa, hδa, hia⟩ := locArc_near (lx a)
  set b1 := min b (a + δa) with hb1
  have hab1 : a < b1 := lt_min hab (by linarith)
  have hinj1 : InjOn x (Icc a b1) := hia.mono (Icc_subset_Icc (by linarith) (min_le_right _ _))
  have : ∀ s ∈ Icc c d, ∃ δ > 0, InjOn y (Icc (s - δ) (s + δ)) := fun s _ => locArc_near (ly s)
  choose! δ hδ hinj using this
  obtain ⟨I, hI, hcov⟩ := (isCompact_Icc (a := c) (b := d)).elim_nhds_subcover
    (fun s => Ioo (s - δ s) (s + δ s)) fun s hs =>
      Ioo_mem_nhds (by linarith [hδ s hs]) (by linarith [hδ s hs])
  set J : ℝ → Set ℝ := fun s => Icc (s - δ s) (s + δ s) ∩ Icc c d with hJ
  have hJc : ∀ s, IsCompact (J s) := fun s => isCompact_Icc.inter_right isClosed_Icc
  obtain ⟨s, hs, a', b', hab', hA, hsub⟩ := interval_of_cover I (fun s => x ⁻¹' (y '' J s))
    (fun s _ => ((hJc s).image hy).isClosed.preimage hx) hab1 fun r hr => by
      have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
      obtain ⟨t, ht, et⟩ := hsh (mem_image_of_mem _ hr')
      have := hcov ht
      simp only [mem_iUnion] at this ⊢
      obtain ⟨s, hs, hts⟩ := this
      exact ⟨s, hs, t, ⟨Ioo_subset_Icc_self hts, ht⟩, et⟩
  set a2 := a' + (b' - a') / 3 with ha2
  set b2 := a' + 2 * (b' - a') / 3 with hb2
  have h22 : a2 < b2 := by rw [ha2, hb2]; linarith
  have hin : Icc a2 b2 ⊆ Ioo a' b' := Icc_subset_Ioo (by rw [ha2]; linarith) (by rw [hb2]; linarith)
  have key : ∀ r ∈ Icc a2 b2, ∃ t ∈ J s, y t = x r := fun r hr => hA (hin hr)
  choose! f hfJ hfz using key
  have hIab : Icc a2 b2 ⊆ Icc a b1 := fun r hr => Ioo_subset_Icc_self (hsub (hin hr))
  have hfc : ContinuousOn f (Icc a2 b2) :=
    contOn_of_inj (hJc s) hy hx ((hinj s (hI s hs)).mono inter_subset_left) hfJ hfz
  have hfi : InjOn f (Icc a2 b2) := fun r hr t ht hrt =>
    hinj1 (hIab hr) (hIab ht) (by rw [← hfz r hr, ← hfz t ht, hrt])
  have m : ∀ r ∈ Icc a2 b2, r ∈ Icc a b := fun r hr =>
    ⟨(hIab hr).1, (hIab hr).2.trans (min_le_left _ _)⟩
  exact ⟨a2, b2, f, m _ (left_mem_Icc.2 h22.le), m _ (right_mem_Icc.2 h22.le), h22, hfc,
    hfc.strictMonoOn_of_injOn_Icc' h22.le hfi, fun r hr => ⟨(hfJ r hr).2, hfz r hr⟩⟩

/-- A path without limit, locally injective and obeying the contact rule with itself, never runs
again as it ran before. -/
theorem no_self_run {x : ℝ → ℂ} {z : ℂ} (R : Ridge x z) (cr : ∀ s t, x s = x t → CR x x s t)
    {s t : ℝ} (hst : s < t) (h : Co x x s t) : False := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
    R.cont.continuousOn
  have hbig : ∀ᶠ r in atTop, M + 1 < ‖x r‖ :=
    (tendsto_norm_cobounded_atTop.comp R.top).eventually_gt_atTop _
  obtain ⟨B, hB, htB⟩ := (hbig.and (eventually_ge_atTop t)).exists
  have nl : ∀ r ∈ Icc s B, ¬Tendsto x atTop (𝓝 (x r)) := fun r _ h' =>
    not_tendsto_atTop_of_tendsto_nhds (tendsto_norm.comp h')
      (tendsto_norm_cobounded_atTop.comp R.top)
  obtain ⟨σ, hσ, F⟩ := follow (B := B) R.cont.continuousOn R.cont (fun b _ => R.arc b) nl
    (fun a _ b _ h1 h2 => (cr a b h1).keep h2) h
  -- the matched times never meet the times
  have nfix : ∀ r ∈ Icc s B, σ r ≠ r := by
    intro r1 hr1 e1
    set E := Icc s B ∩ (fun r => σ r - r) ⁻¹' {0} with hE
    have hEc : IsClosed E := (F.cont.sub continuousOn_id).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
    have hEne : E.Nonempty := ⟨r1, hr1, by simp [e1]⟩
    have hEb : BddBelow E := ⟨s, fun r hr => hr.1.1⟩
    have hm := hEc.csInf_mem hEne hEb
    set r0 := sInf E with hr0
    have e0 : σ r0 = r0 := sub_eq_zero.1 hm.2
    have hs0 : s < r0 := lt_of_le_of_ne hm.1.1 fun e => by
      rw [← e, hσ] at e0; exact hst.ne' e0
    obtain ⟨d, d0, hinj⟩ := locArc_near (R.arc r0)
    have h1 : ∀ᶠ q in 𝓝[Icc s B] r0, σ q ∈ Ioo (r0 - d) (r0 + d) := by
      have := (F.cont r0 hm.1).eventually (show Ioo (r0 - d) (r0 + d) ∈ 𝓝 (σ r0) by
        rw [e0]; exact Ioo_mem_nhds (by linarith) (by linarith))
      exact this
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set q := r0 - min (min (ρ / 2) (d / 2)) ((r0 - s) / 2) with hq
    have m0 : 0 < min (min (ρ / 2) (d / 2)) ((r0 - s) / 2) :=
      lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have mρ : min (min (ρ / 2) (d / 2)) ((r0 - s) / 2) ≤ ρ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have md : min (min (ρ / 2) (d / 2)) ((r0 - s) / 2) ≤ d / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have ms : min (min (ρ / 2) (d / 2)) ((r0 - s) / 2) ≤ (r0 - s) / 2 := min_le_right _ _
    have hqs : q ∈ Icc s B := ⟨by rw [hq]; linarith, by rw [hq]; linarith [hm.1.2]⟩
    have h2 := hρ ⟨show q ∈ ball r0 ρ by
      rw [Real.ball_eq_Ioo]; exact ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩, hqs⟩
    have h3 : σ q = q := hinj ⟨h2.1.le, h2.2.le⟩
      ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩ (F.pos q hqs)
    have h4 : r0 ≤ q := csInf_le hEb ⟨hqs, by simp [h3]⟩
    linarith
  set E := Icc s B ∩ (fun r => ‖x r‖) ⁻¹' Ici (M + 1) with hE
  have hEc : IsClosed E := isClosed_Icc.inter (isClosed_Ici.preimage R.cont.norm)
  have hEne : E.Nonempty := ⟨B, ⟨(hst.le.trans htB), le_rfl⟩, hB.le⟩
  have hEb : BddBelow E := ⟨s, fun r hr => hr.1.1⟩
  have hm := hEc.csInf_mem hEne hEb
  set r0 := sInf E with hr0
  have htr : t < r0 := by
    by_contra hcon
    have h1 := hM r0 ⟨hm.1.1, not_lt.1 hcon⟩
    have h2 : M + 1 ≤ ‖x r0‖ := hm.2
    linarith
  have hsub : Icc s r0 ⊆ Icc s B := Icc_subset_Icc le_rfl hm.1.2
  have hgt : r0 < σ r0 := by
    by_contra hcon
    obtain ⟨r, hr, er⟩ := intermediate_value_Icc' hm.1.1
      ((F.cont.mono hsub).sub continuousOn_id) (show (0 : ℝ) ∈ Icc (σ r0 - r0) (σ s - s) from
        ⟨by linarith [not_lt.1 hcon], by rw [hσ]; linarith⟩)
    exact nfix r (hsub hr) (sub_eq_zero.1 er)
  obtain ⟨r, hr, er⟩ := intermediate_value_Icc hm.1.1 (F.cont.mono hsub)
    (show r0 ∈ Icc (σ s) (σ r0) from ⟨by rw [hσ]; exact htr.le, hgt.le⟩)
  have hlt : r < r0 := lt_of_le_of_ne hr.2 fun e => by rw [e] at er; exact hgt.ne' er
  have h5 : r ∈ E := by
    refine ⟨hsub hr, ?_⟩
    have h6 := F.pos r (hsub hr)
    rw [er] at h6
    show M + 1 ≤ ‖x r‖
    rw [← h6]; exact hm.2
  exact absurd (csInf_le hEb h5) (not_le.2 hlt)

/-- Such a path has no stretch on another stretch of its own. -/
theorem own_no_stretch {x : ℝ → ℂ} {z : ℂ} (R : Ridge x z) (cr : ∀ s t, x s = x t → CR x x s t)
    {a b c d : ℝ} (hab : a < b) (hdis : b < c ∨ d < a) (hsh : x '' Icc a b ⊆ x '' Icc c d) :
    False := by
  obtain ⟨a2, b2, f, ha2, -, h22, hfc, hm, hf⟩ :=
    run_of_shared R.cont R.cont R.arc R.arc hab hsh
  have hm2 : a2 ∈ Icc a2 b2 := left_mem_Icc.2 h22.le
  have hne : a2 ≠ f a2 := fun e => by
    have h1 := (hf a2 hm2).1
    rw [← e] at h1
    rcases hdis with h | h
    · linarith [h1.1, ha2.2]
    · linarith [h1.2, ha2.1]
  have h0 : x a2 = x (f a2) := (hf a2 hm2).2.symm
  rcases hm with hm | hm
  · have hco : Co x x a2 (f a2) := ⟨b2, h22, f, rfl, hfc, hm, fun r hr => (hf r hr).2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact no_self_run R cr h hco
    · exact no_self_run R cr h hco.symm
  · refine (cr a2 (f a2) h0).norev ⟨b2, h22, fun r => -f r, rfl, hfc.neg,
      fun p hp q hq hpq => neg_lt_neg (hm hp hq hpq), fun r hr => ?_⟩
    show x (- -f r) = x r
    rw [neg_neg]
    exact (hf r hr).2

/-- A path has no stretch on a path of the other family. -/
theorem other_no_stretch {x y : ℝ → ℂ} {z w : ℂ} (R : Ridge x z) (R' : Ridge y w)
    (nr : ∀ s t, x s = y t → ¬ Co x y s t ∧ ¬ Co x (neg y) s (-t))
    {a b c d : ℝ} (hab : a < b) (hsh : x '' Icc a b ⊆ y '' Icc c d) : False := by
  obtain ⟨a2, b2, f, -, -, h22, hfc, hm, hf⟩ :=
    run_of_shared R.cont R'.cont R.arc R'.arc hab hsh
  have h0 : x a2 = y (f a2) := (hf a2 (left_mem_Icc.2 h22.le)).2.symm
  rcases hm with hm | hm
  · exact (nr _ _ h0).1 ⟨b2, h22, f, rfl, hfc, hm, fun r hr => (hf r hr).2⟩
  · refine (nr _ _ h0).2 ⟨b2, h22, fun r => -f r, rfl, hfc.neg,
      fun p hp q hq hpq => neg_lt_neg (hm hp hq hpq), fun r hr => ?_⟩
    show y (- -f r) = x r
    rw [neg_neg]
    exact (hf r hr).2

/-- A locally injective path is injective on all short intervals of a compact one. -/
theorem short_inj {x : ℝ → ℂ} (lx : ∀ t, LocArc x t) (M : ℝ) :
    ∃ δ > 0, ∀ a b, -M ≤ a → a ≤ M → b - a ≤ δ → InjOn x (Icc a b) := by
  have : ∀ t : ℝ, ∃ d > 0, InjOn x (Icc (t - d) (t + d)) := fun t => locArc_near (lx t)
  choose d d0 hd using this
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (s := Icc (-M) M)
    (c := fun t => Ioo (t - d t) (t + d t)) isCompact_Icc (fun _ => isOpen_Ioo)
    (fun t _ => mem_iUnion.2 ⟨t, by linarith [d0 t], by linarith [d0 t]⟩)
  refine ⟨δ / 2, by positivity, fun a b h1 h2 h3 => ?_⟩
  obtain ⟨t, ht⟩ := hδ a ⟨h1, h2⟩
  refine (hd t).mono fun r hr => Ioo_subset_Icc_self (ht ?_)
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-! ### The bound -/

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v x : ℂ}

/-- **Lemma F, every `κ < 4`.** Arcs of lines of the first family, no two of which share a
stretch, cannot cross one annulus infinitely often. The lines may touch themselves. -/
theorem no_crossing_arcs_loc (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T)
    (v : ℕ → ℂ) (hv : ∀ n, v n ∈ S) (a b : ℕ → ℝ) (o : ℂ) {r1 r2 R : ℝ} (hr : r1 < r2)
    (ha : ∀ n, dist (pth e (v n) (a n)) o ≤ r1) (hb : ∀ n, r2 ≤ dist (pth e (v n) (b n)) o)
    (hR : ∀ n, ∀ s ∈ uIcc (a n) (b n), dist (pth e (v n) s) o ≤ R)
    (hsh : ∀ m n, m ≠ n → ∀ p q, p < q → Icc p q ⊆ uIcc (a m) (b m) →
      ¬ pth e (v m) '' Icc p q ⊆ pth e (v n) '' uIcc (a n) (b n)) : False := by
  have hc : ∀ n, Continuous (pth e (v n)) := fun n => (W.ridge (hv n)).cont
  -- the times of the marks are bounded
  obtain ⟨A, -, hA⟩ := IGBlueprint.Lib.N37_1Fin.visits F.area.1 o (R + 1)
  have htime : ∀ n, T (v n) ∈ Icc (-A) A := by
    intro n
    obtain ⟨d, hd⟩ := W.alt _ (hv n)
    set x := pth e (v n) (a n) with hx
    have hw : x ∈ walls e e' (v n) := Or.inl (mem_insert_of_mem _ (mem_range_self _))
    have h' := tr_closure W (hv n) hd hw
    have hxb : dist x o < R + 1 := lt_of_le_of_lt (hR n _ left_mem_uIcc) (lt_add_one R)
    obtain ⟨s, hs, es⟩ : x ∈ c.η '' Iic (T (v n)) := by
      rw [past_eq W hS F (hv n) hd]; exact h'.1
    obtain ⟨t, ht, et⟩ : x ∈ c.η '' Ici (T (v n)) := by
      rw [future_eq W hS F (hv n) hd]; exact h'.2
    exact ⟨(hA s (by rw [mem_ball, es]; exact hxb)).1.trans hs,
      le_trans ht (hA t (by rw [mem_ball, et]; exact hxb)).2⟩
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq htime
  set p := c.η τ with hp
  set δ := (r2 - r1) / 4 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  -- a smaller annulus away from `p`
  obtain ⟨s1, s2, h11, h12, h22, haway⟩ : ∃ s1 s2 : ℝ, r1 ≤ s1 ∧ s1 < s2 ∧ s2 ≤ r2 ∧
      ∀ y, s1 ≤ dist y o → dist y o ≤ s2 → δ ≤ dist y p := by
    by_cases h : dist p o ≤ (r1 + r2) / 2
    · refine ⟨(r1 + r2) / 2 + δ, r2, by linarith, by rw [hδ]; linarith, le_rfl, fun y h1 _ => ?_⟩
      have := dist_triangle y p o
      linarith
    · refine ⟨r1, (r1 + r2) / 2 - δ, le_rfl, by rw [hδ]; linarith, by linarith, fun y _ h2 => ?_⟩
      have := dist_triangle p y o
      rw [dist_comm p y] at this
      linarith [not_le.1 h]
  have hsub : ∀ n, ∃ a' b', uIcc a' b' ⊆ uIcc (a n) (b n) ∧ dist (pth e (v n) a') o = s1 ∧
      dist (pth e (v n) b') o = s2 ∧ ∀ t ∈ uIcc a' b', dist (pth e (v n) t) o ∈ Icc s1 s2 :=
    fun n => sub_crossing (f := fun t => dist (pth e (v n) t) o) ((hc n).dist continuous_const)
      ((ha n).trans h11) (h22.trans (hb n)) h12
  choose a' b' hJ hfa hfb hmid using hsub
  -- the curve stays near `p` between the late marks
  obtain ⟨ε, ε0, hε⟩ := Metric.continuousAt_iff.1 (F.thru.cont.continuousAt (x := τ)) (δ / 2)
    (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds τ ε0))
  set w := v (φ N) with hw
  have hwS : w ∈ S := hv _
  have hnear : ∀ n ≥ N, ∀ t ∈ uIcc (T (v (φ n))) (T w), dist (c.η t) p < δ / 2 := by
    intro n hn t ht
    have h1 : T (v (φ n)) ∈ ball τ ε := hN n hn
    have h2 : T w ∈ ball τ ε := hN N le_rfl
    rw [Real.ball_eq_Ioo] at h1 h2
    have : t ∈ ball τ ε := by
      rw [Real.ball_eq_Ioo]
      exact (ordConnected_Ioo.uIcc_subset h1 h2) ht
    exact hε this
  have hwp : dist w p < δ / 2 := by
    have := hnear N le_rfl (T w) right_mem_uIcc
    rwa [F.thru.val w hwS] at this
  set ψ : ℕ → ℕ := fun n => φ (N + n) with hψ
  have ψi : Function.Injective ψ := fun m n h => by
    have := hφ.injective h; omega
  have hfar : ∀ n, ∀ s ∈ uIcc (a' (ψ n)) (b' (ψ n)),
      pth e (v (ψ n)) s ∈ walls e e' w ∧ δ / 2 ≤ dist (pth e (v (ψ n)) s) w ∧
        ‖pth e (v (ψ n)) s‖ ≤ ‖o‖ + R := by
    intro n s hs
    set y := pth e (v (ψ n)) s with hy
    have hyp : δ ≤ dist y p := haway y (hmid _ s hs).1 (hmid _ s hs).2
    refine ⟨confined W hS F (hv _) hwS (Or.inl (mem_insert_of_mem _ (mem_range_self _))) ?_, ?_, ?_⟩
    · rintro ⟨t, ht, et⟩
      have := hnear (N + n) (Nat.le_add_right _ _) t ht
      rw [et] at this
      linarith
    · have := dist_triangle y w p
      linarith
    · have h1 := hR (ψ n) s (hJ _ hs)
      have h2 := norm_le_norm_add_norm_sub' y o
      rw [← dist_eq_norm] at h2
      exact h2.trans (add_le_add le_rfl h1)
  have R1 := W.ridge hwS
  have R2 := (W.nR w hwS).ridge w
  obtain ⟨M1, hM1⟩ := ridge_times R1 (by linarith : 0 < δ / 2) (‖o‖ + R)
  obtain ⟨M2, hM2⟩ := ridge_times R2 (by linarith : 0 < δ / 2) (‖o‖ + R)
  set M := max (max M1 M2) 1 with hM
  have M0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨d1, d10, i1⟩ := short_inj R1.arc M
  obtain ⟨d2, d20, i2⟩ := short_inj R2.arc M
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / min d1 d2)
  have m0 : 0 < min d1 d2 := lt_min d10 d20
  have K0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  set h := 2 * M / K with hh
  have h0 : 0 < h := by positivity
  have hhd : h ≤ min d1 d2 := by
    rw [hh, div_le_iff₀ K0]
    rw [div_lt_iff₀ m0] at hK
    linarith
  have hKh : (K : ℝ) * h = 2 * M := by rw [hh]; field_simp
  -- the pieces of the two walls
  set wl : Bool → ℝ → ℂ := fun σ => cond σ (pth e' w) (pth e w) with hwl
  set cu : Fin K → ℝ := fun j => -M + j * h with hcu
  have cu1 : ∀ j : Fin K, -M ≤ cu j ∧ cu j ≤ M := by
    intro j
    have h1 : (j : ℝ) + 1 ≤ K := by exact_mod_cast j.2
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h0.le
    have h4 := mul_nonneg h2 h0.le
    exact ⟨by simp only [hcu]; linarith, by simp only [hcu]; linarith⟩
  have cum : ∀ j l : Fin K, j < l → cu j + h ≤ cu l := by
    intro j l hjl
    have h1 : (j : ℝ) + 1 ≤ l := by exact_mod_cast (show j.1 + 1 ≤ l.1 from hjl)
    have h3 := mul_le_mul_of_nonneg_right h1 h0.le
    simp only [hcu]; linarith
  have cover : ∀ t ∈ Icc (-M) M, ∃ j : Fin K, t ∈ Icc (cu j) (cu j + h) := by
    intro t ht
    have q0 : 0 ≤ (t + M) / h := div_nonneg (by linarith [ht.1]) h0.le
    have K1 : 0 < K := by exact_mod_cast K0
    refine ⟨⟨min ⌊(t + M) / h⌋₊ (K - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩, ?_, ?_⟩
    · have h1 : ((min ⌊(t + M) / h⌋₊ (K - 1) : ℕ) : ℝ) ≤ (t + M) / h :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le q0)
      rw [le_div_iff₀ h0] at h1
      simp only [hcu]; linarith
    · simp only [hcu]
      rcases le_total ⌊(t + M) / h⌋₊ (K - 1) with hle | hle
      · rw [min_eq_left hle]
        have h1 := Nat.lt_floor_add_one ((t + M) / h)
        rw [div_lt_iff₀ h0] at h1
        linarith
      · rw [min_eq_right hle]
        have h1 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub K1]; simp
        rw [h1]; linarith [ht.2]
  have ridge : ∀ σ, Ridge (wl σ) w := fun σ => by cases σ <;> assumption
  have hinj : ∀ (σ : Bool) (j : Fin K), InjOn (wl σ) (Icc (cu j) (cu j + h)) := by
    intro σ j
    cases σ
    · exact i1 _ _ (cu1 j).1 (cu1 j).2 (by have := hhd.trans (min_le_left _ _); linarith)
    · exact i2 _ _ (cu1 j).1 (cu1 j).2 (by have := hhd.trans (min_le_right _ _); linarith)
  refine arcs_in_arcs (ι := Bool × Fin K) (fun i => wl i.1) (fun i => cu i.2)
    (fun i => cu i.2 + h) (fun i => (ridge i.1).cont) (fun i => hinj i.1 i.2) ?_
    (fun n => pth e (v (ψ n))) (fun n => hc _) (fun n => a' (ψ n)) (fun n => b' (ψ n))
    (fun n he => ?_) (fun n => ?_) (η := s2 - s1) (by linarith) (fun n => ?_)
    (fun m n hmn p q hpq hsubI hcontra => ?_)
  · rintro ⟨σ, j⟩ ⟨σ', l⟩ hij p q hpq hsubI hcontra
    have hp := hsubI (left_mem_Icc.2 hpq.le)
    have hq := hsubI (right_mem_Icc.2 hpq.le)
    by_cases hσ : σ = σ'
    · subst hσ
      have hjl : j ≠ l := fun h => hij (by rw [h])
      set p1 := p + (q - p) / 3 with hp1
      set q1 := p + 2 * (q - p) / 3 with hq1
      have h11' : p1 < q1 := by rw [hp1, hq1]; linarith
      have cr : ∀ s t, wl σ s = wl σ t → CR (wl σ) (wl σ) s t := by
        cases σ
        · exact W.cL w hwS w hwS
        · exact W.cR w hwS w hwS
      refine own_no_stretch (ridge σ) cr h11' (c := cu l) (d := cu l + h) ?_
        ((image_mono (Icc_subset_Icc (by rw [hp1]; linarith) (by rw [hq1]; linarith))).trans
          hcontra)
      rcases lt_or_gt_of_ne hjl with hlt | hlt
      · left
        have := cum j l hlt
        have := hq.2
        dsimp only at this
        rw [hq1]; linarith
      · right
        have := cum l j hlt
        have := hp.1
        dsimp only at this
        rw [hp1]; linarith
    · have nr : ∀ s t, wl σ s = wl σ' t →
          ¬ Co (wl σ) (wl σ') s t ∧ ¬ Co (wl σ) (neg (wl σ')) s (-t) := by
        cases σ <;> cases σ'
        · exact absurd rfl hσ
        · exact fun s t h => ⟨(W.oL w hwS w hwS s t h).out, (W.oL w hwS w hwS s t h).rev⟩
        · exact fun s t h => ⟨(W.oR w hwS w hwS s t h).out, (W.oR w hwS w hwS s t h).rev⟩
        · exact absurd rfl hσ
      exact other_no_stretch (ridge σ) (ridge σ') nr hpq hcontra
  · have h1 := hfa (ψ n)
    rw [he, hfb (ψ n)] at h1
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hwall, hd, hb'⟩ := hfar n s hs
    have hne : pth e (v (ψ n)) s ≠ w := fun h => by rw [h, dist_self] at hd; linarith
    have key : ∀ σ : Bool, ∀ t ∈ Icc (-M) M, wl σ t = pth e (v (ψ n)) s →
        pth e (v (ψ n)) s ∈ ⋃ i : Bool × Fin K, wl i.1 '' Icc (cu i.2) (cu i.2 + h) := by
      intro σ t ht et
      obtain ⟨j, hj⟩ := cover t ht
      exact mem_iUnion.2 ⟨(σ, j), t, hj, et⟩
    have m1 : M1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have m2 : M2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    rcases hwall with hw' | hw'
    · obtain ⟨t, ht⟩ := hw'.resolve_left hne
      rw [← ht] at hd hb'
      have h1 := hM1 t hd hb'
      exact key false t ⟨by linarith [h1.1], h1.2.trans m1⟩ ht
    · obtain ⟨t, ht⟩ := hw'.resolve_left hne
      rw [← ht] at hd hb'
      have h1 := hM2 t hd hb'
      exact key true t ⟨by linarith [h1.1], h1.2.trans m2⟩ ht
  · have h1 := hfa (ψ n)
    have h2 := hfb (ψ n)
    have := dist_triangle (pth e (v (ψ n)) (b' (ψ n))) (pth e (v (ψ n)) (a' (ψ n))) o
    rw [dist_comm (pth e (v (ψ n)) (b' (ψ n))) (pth e (v (ψ n)) (a' (ψ n)))] at this
    linarith
  · exact hsh _ _ (fun h => hmn (ψi h)) p q hpq (hsubI.trans (hJ _))
      (hcontra.trans (image_mono (hJ _)))

end IGBlueprint.Lib.PrintedEscape
