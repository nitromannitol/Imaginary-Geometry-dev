import IGBlueprint.Lib.N27_3PanelDefs

/-! Node 27.3: a countable family of windows that meet the real line only near the two spots. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

private abbrev Code := ℚ × ℚ × ℚ

private def cen (b : Code) : ℂ := ⟨b.1, b.2.1⟩

private def piece (b : Code) : Set ℂ := ball (cen b) b.2.2 ∩ H

private def unionOf (s : Finset Code) : Window :=
  ⟨⋃ b ∈ s, piece b, isOpen_biUnion fun _ _ => isOpen_ball.inter
    (isOpen_lt continuous_const Complex.continuous_im)⟩

private theorem H_eq : H = {z : ℂ | 0 < z.im} := rfl

/-- A rational ball around a point, inside a given closed ball. -/
private theorem exists_code (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Code, z ∈ ball (cen b) b.2.2 ∧ closedBall (cen b) b.2.2 ⊆ closedBall z ε := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show z.re < z.re + ε / 8 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show z.im < z.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (cen (x, y, r)) < ε / 4 := by
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(z - cen (x, y, r)).re| < ε / 8 := by
      show |z.re - (x : ℝ)| < ε / 8
      rw [abs_lt]
      constructor <;> linarith
    have e2 : |(z - cen (x, y, r)).im| < ε / 8 := by
      show |z.im - (y : ℝ)| < ε / 8
      rw [abs_lt]
      constructor <;> linarith
    linarith
  refine ⟨(x, y, r), mem_ball.2 (hd.trans hr1), fun w hw => ?_⟩
  have h1 : dist w (cen (x, y, r)) ≤ (r : ℝ) := hw
  have h2 := dist_triangle w (cen (x, y, r)) z
  rw [dist_comm (cen (x, y, r)) z] at h2
  exact mem_closedBall.2 (by linarith)

theorem spot_windows (sw : Bool) :
    ∃ 𝒲 : Set Window, 𝒲.Countable ∧
      (∀ W ∈ 𝒲, W ≤ hWin ∧ IsConnected (points W) ∧ IsCompact (closure (points W))) ∧
      ∀ ρ : Fin 2 → ℝ, (∀ i, 0 < ρ i) → ∀ C : Set ℂ, IsCompact C →
        C ⊆ H ∪ ⋃ i, Complex.ofReal '' Ioo (spot sw i - ρ i) (spot sw i + ρ i) →
        ∃ W ∈ 𝒲, C ∩ H ⊆ points W ∧ NearSpots W sw ρ := by
  refine ⟨range unionOf ∩ {W | IsConnected (points W)}, (countable_range _).mono inter_subset_left,
    ?_, ?_⟩
  · rintro _ ⟨⟨s, rfl⟩, hc⟩
    refine ⟨?_, hc, ?_⟩
    · show (⋃ b ∈ s, piece b) ⊆ H
      exact iUnion₂_subset fun _ _ => inter_subset_right
    · have hb : (⋃ b ∈ s, piece b) ⊆ ⋃ b ∈ s, closedBall (cen b) b.2.2 :=
        iUnion₂_mono fun _ _ => inter_subset_left.trans ball_subset_closedBall
      have hK : IsCompact (⋃ b ∈ s, closedBall (cen b) (b.2.2 : ℝ)) :=
        s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
      exact hK.of_isClosed_subset isClosed_closure (closure_minimal hb hK.isClosed)
  intro ρ hρ C hC hsub
  set I : Set ℂ := ⋃ i, Complex.ofReal '' Ioo (spot sw i - ρ i) (spot sw i + ρ i) with hI
  -- admissible balls
  set adm : Code → Prop := fun b => ∀ t : ℝ, (t : ℂ) ∈ closedBall (cen b) b.2.2 → (t : ℂ) ∈ I
    with hadm
  have hex : ∀ z ∈ H ∪ I, ∃ b : Code, z ∈ ball (cen b) b.2.2 ∧ adm b ∧ (piece b).Nonempty := by
    intro z hz
    have hεI : ∃ ε > 0, ∀ t : ℝ, (t : ℂ) ∈ closedBall z ε → (t : ℂ) ∈ I := by
      rcases hz with hz | hz
      · refine ⟨z.im / 2, half_pos hz, fun t ht => ?_⟩
        have h0 : ‖(t : ℂ) - z‖ ≤ z.im / 2 := by
          rw [← Complex.dist_eq]
          exact ht
        have h1 := (Complex.abs_im_le_norm ((t : ℂ) - z)).trans h0
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
        exact absurd h1 (not_le.2 ((half_lt_self hz).trans_le (le_abs_self _)))
      · obtain ⟨i, t₀, ht₀, rfl⟩ := mem_iUnion.1 hz
        have hm : 0 < min (t₀ - (spot sw i - ρ i)) (spot sw i + ρ i - t₀) :=
          lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)
        refine ⟨_, half_pos hm, fun t ht => ?_⟩
        have h1 : |t - t₀| ≤ min (t₀ - (spot sw i - ρ i)) (spot sw i + ρ i - t₀) / 2 := by
          have : dist (t : ℂ) (t₀ : ℂ) ≤ _ := ht
          rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
        have h2 := (half_lt_self hm).trans_le (min_le_left _ _)
        have h3 := (half_lt_self hm).trans_le (min_le_right _ _)
        have h4 := abs_le.1 h1
        exact mem_iUnion.2 ⟨i, t, ⟨by linarith [h4.1], by linarith [h4.2]⟩, rfl⟩
    obtain ⟨ε, hε, hεI⟩ := hεI
    obtain ⟨b, hzb, hbz⟩ := exists_code z hε
    refine ⟨b, hzb, fun t ht => hεI t (hbz ht), ?_⟩
    have hzc : z ∈ closure H := by
      rcases hz with hz | hz
      · exact subset_closure hz
      · obtain ⟨i, t₀, -, rfl⟩ := mem_iUnion.1 hz
        rw [H_eq, Complex.closure_setOf_lt_im]
        show 0 ≤ ((t₀ : ℂ)).im
        simp
    exact (_root_.mem_closure_iff.1 hzc) _ isOpen_ball hzb
  have hcover : ∀ K : Set ℂ, IsCompact K → K ⊆ H ∪ I → ∃ s : Finset Code,
      (∀ b ∈ s, adm b ∧ (piece b).Nonempty ∧ (ball (cen b) b.2.2 ∩ K).Nonempty) ∧
        K ⊆ ⋃ b ∈ s, ball (cen b) b.2.2 := by
    intro K hK hKs
    have := fun z : K => hex z (hKs z.2)
    choose b hb1 hb2 hb3 using this
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => ball (cen (b z)) (b z).2.2)
      (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hb1 _⟩)
    refine ⟨t.image b, fun c hc => ?_, fun z hz => ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨hb2 y, hb3 y, y, hb1 y, y.2⟩
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion₂.2 ⟨b y, Finset.mem_image_of_mem _ hy, hzy⟩
  have hIH : (Complex.I : ℂ) ∈ H := by
    show 0 < Complex.I.im
    simp
  obtain ⟨s, hs, hsC⟩ := hcover (C ∪ {Complex.I}) (hC.union isCompact_singleton)
    (union_subset hsub (singleton_subset_iff.2 (Or.inl hIH)))
  -- join every ball to the base point by a segment in the half plane
  have hjoin : ∀ b : s, ∃ p ∈ piece b.1, ∃ t : Finset Code,
      (∀ d ∈ t, adm d ∧ (piece d).Nonempty ∧ (ball (cen d) d.2.2 ∩ segment ℝ Complex.I p).Nonempty)
        ∧ segment ℝ Complex.I p ⊆ ⋃ d ∈ t, ball (cen d) d.2.2 := by
    intro b
    obtain ⟨p, hp⟩ := (hs b.1 b.2).2.1
    have hseg : segment ℝ Complex.I p ⊆ H :=
      (convex_halfSpace_im_gt 0).segment_subset hIH hp.2
    have hsc : IsCompact (segment ℝ Complex.I p) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    obtain ⟨t, ht⟩ := hcover _ hsc (hseg.trans subset_union_left)
    exact ⟨p, hp, t, ht⟩
  choose p hp t ht htc using hjoin
  set u : Finset Code := s ∪ s.attach.biUnion t with hu
  have hsegH : ∀ b : s, segment ℝ Complex.I (p b) ⊆ H := fun b =>
    (convex_halfSpace_im_gt 0).segment_subset hIH (hp b).2
  have hsu : ∀ b ∈ s, piece b ⊆ points (unionOf u) := fun b hb =>
    subset_biUnion_of_mem (u := piece) (Finset.mem_coe.2 (Finset.mem_union_left _ hb))
  have htu : ∀ (b : s), ∀ d ∈ t b, piece d ⊆ points (unionOf u) := fun b d hd =>
    subset_biUnion_of_mem (u := piece) (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_attach _ _, hd⟩)))
  have hsegu : ∀ b : s, segment ℝ Complex.I (p b) ⊆ points (unionOf u) := by
    intro b z hz
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 (htc b hz)
    exact htu b d hd ⟨hzd, hsegH b hz⟩
  have hpc : ∀ d : Code, IsPreconnected (piece d) := fun d =>
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hIU : Complex.I ∈ points (unionOf u) := by
    obtain ⟨d, hd, hId⟩ := mem_iUnion₂.1 (hsC (Or.inr rfl))
    exact hsu d hd ⟨hId, hIH⟩
  have hconn : IsConnected (points (unionOf u)) := by
    refine ⟨⟨_, hIU⟩, isPreconnected_of_forall Complex.I fun y hy => ?_⟩
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 (show y ∈ ⋃ b ∈ u, piece b from hy)
    rcases Finset.mem_union.1 hd with hd | hd
    · refine ⟨segment ℝ Complex.I (p ⟨d, hd⟩) ∪ piece d,
        union_subset (hsegu _) (hsu d hd), Or.inl (left_mem_segment _ _ _), Or.inr hyd, ?_⟩
      exact IsPreconnected.union (p ⟨d, hd⟩) (right_mem_segment _ _ _) (hp ⟨d, hd⟩)
        (convex_segment _ _).isPreconnected (hpc d)
    · obtain ⟨b, -, hdb⟩ := Finset.mem_biUnion.1 hd
      obtain ⟨z, hzd, hzs⟩ := (ht b d hdb).2.2
      refine ⟨segment ℝ Complex.I (p b) ∪ piece d, union_subset (hsegu b) (htu b d hdb),
        Or.inl (left_mem_segment _ _ _), Or.inr hyd, ?_⟩
      exact IsPreconnected.union z hzs ⟨hzd, hsegH b hzs⟩ (convex_segment _ _).isPreconnected
        (hpc d)
  refine ⟨unionOf u, ⟨⟨u, rfl⟩, hconn⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 (hsC (Or.inl hz.1))
    exact hsu d hd ⟨hzd, hz.2⟩
  · intro x hx
    have hb : points (unionOf u) ⊆ ⋃ b ∈ u, closedBall (cen b) b.2.2 :=
      iUnion₂_mono fun _ _ => inter_subset_left.trans ball_subset_closedBall
    have hx' := closure_minimal hb
      (u.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall) hx
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx'
    have hda : adm d := by
      rcases Finset.mem_union.1 hd with hd | hd
      · exact (hs d hd).1
      · obtain ⟨b, -, hdb⟩ := Finset.mem_biUnion.1 hd
        exact (ht b d hdb).1
    obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 (hda x hxd)
    rw [Complex.ofReal_inj] at e
    refine ⟨i, abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [hy.1]
    · linarith [hy.2]

end IGBlueprint.Lib.N27_3
