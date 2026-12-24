import IGBlueprint.Lib.N78_MuaPkt

/-!
# Node 78.1, `heldValue_unique`: two pockets

`pocket_same`: two pockets of one kind with a common point are equal. `pocket_cross`: pockets of the two kinds have no common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1RulHld (Arm Tame)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (chart_strip chart_inj chart_cont chart_zero chart_image)

variable {I : AnnularCut} {A : Curve} {D D' : Chamber} {r r' : Bool}

variable (h : Hold I A) (hc : CleanBank I A) (hP : E3.Pocket I A r D)

/-! ### Two pockets -/

include hP in
theorem off_end {x : Sph} (hx : x ∈ (lift A r).trace ∩ I.base) (hcl : x ∈ closure D.U) (hc : CleanBank I A) :
    x = D.enter ∨ x = D.leave ∨ ∃ ξ : ℝ, 0 < ξ ∧ x = D.chart (realPt (if r then -ξ else ξ)) := by
  obtain ⟨h1, h2, -⟩ := pocket_iff.1 hP
  have hn : x ∉ D.U := fun h3 => by
    obtain ⟨z, -, e⟩ := h1
    rw [e] at h3
    obtain ⟨w, hw, rfl⟩ := (connectedComponentIn_subset _ _ h3).1
    obtain ⟨y, hy⟩ := base_pt hx.2
    have := congrArg Complex.re (N79_1RulHld.pt_emb.injective hy)
    simp at this; linarith [hw.1]
  rcases boundary_cases h2 hcl hn with h3 | h3 | ⟨ξ, h3, h4⟩
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)
  · refine Or.inr (Or.inr ?_)
    have key : ∀ η : ℝ, 0 < η → x ≠ D.chart (realPt (if r then η else -η)) := fun η hη e => by
      refine hc r D hP η hη ?_
      rw [← e]
      cases r
      · exact Or.inr hx.1
      · exact Or.inl hx.1
    cases r <;> rcases lt_or_gt_of_ne h3 with h5 | h5
    · exact absurd (by simpa using h4) (key (-ξ) (by linarith))
    · exact ⟨ξ, h5, by simpa using h4⟩
    · exact ⟨-ξ, by linarith, by simpa using h4⟩
    · exact absurd (by simpa using h4) (key ξ h5)

include h hc in
theorem ends_heights (hP : E3.Pocket I A r D) : ∃ a b : ℝ, a ∈ Icc (I.force - fullTurn) I.force ∧ b ∈ Icc (I.force - fullTurn) I.force ∧
    D.enter = pt ((a : ℂ) * Complex.I) ∧ D.leave = pt ((b : ℂ) * Complex.I) ∧ a ≠ b := by
  have hD := (pocket_iff.1 hP).2.1
  have hs := (side_heights h hc hP).trans Ioo_subset_Icc_self
  obtain ⟨a, ha, e1⟩ := end_height isCompact_Icc hs hP (end_limits (r := r) hD).1
  obtain ⟨b, hb, e2⟩ := end_height isCompact_Icc hs hP (end_limits (r := r) hD).2
  exact ⟨a, b, ha, hb, e1, e2, fun h => ends_ne hD (by rw [e1, e2, h])⟩

/-- The regions of two pockets with a common point are equal. -/
theorem region_eq {W W' : Set Sph} {U U' : Set Sph} (h1 : IsComp (I.strip \ W) U) (h2 : IsComp (I.strip \ W') U') (hs : U ⊆ I.strip \ W')
    (hs' : U' ⊆ I.strip \ W) (hx : (U ∩ U').Nonempty) : U = U' := by
  have key : ∀ {W W' U U' : Set Sph}, IsComp (I.strip \ W) U → IsComp (I.strip \ W') U' → U ⊆ I.strip \ W' → (U ∩ U').Nonempty → U ⊆ U' := by
    rintro W W' U U' ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ hs ⟨x, hx, hx'⟩
    rw [connectedComponentIn_eq hx']
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hs
  exact Subset.antisymm (key h1 h2 hs hx) (key h2 h1 hs' (by rwa [inter_comm]))

/-- The gap is off both lifts. -/
theorem Hold.gap_off (h : Hold I A) (r : Bool) {U : Set Sph} (hU : U ⊆ pt '' I.gap A false) : Disjoint U (lift A r).trace := by
  obtain ⟨y, P⟩ := h.arm
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨z, hz, rfl⟩ := hU hx
  rw [h.gap_eq] at hz
  cases r
  · obtain ⟨t, ht⟩ := (P.shift (-1)).range_iff.2 (Or.inr (Or.inl hx'))
    exact (range_notMem_sides (P.shift (-1)).proper t).1 (ht ▸ hz.1)
  · obtain ⟨t, ht⟩ := P.range_iff.2 (Or.inr (Or.inl hx'))
    exact (range_notMem_sides P.proper t).2 (ht ▸ hz.2)

theorem pocket_strip (hP : E3.Pocket I A r D) : D.U ⊆ I.strip := by
  obtain ⟨⟨z, -, e⟩, -⟩ := pocket_iff.1 hP
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

include h in
theorem pockets_region (hP : E3.Pocket I A r D) (hP' : E3.Pocket I A r' D') (hx : (D.U ∩ D'.U).Nonempty) : D.U = D'.U :=
  region_eq (pocket_iff.1 hP).1 (pocket_iff.1 hP').1
    (fun _ hx => ⟨pocket_strip hP hx, fun h' => Set.disjoint_left.1 (h.gap_off r' (pocket_iff.1 hP).2.2.1) hx h'⟩)
    (fun _ hx => ⟨pocket_strip hP' hx, fun h' => Set.disjoint_left.1 (h.gap_off r (pocket_iff.1 hP').2.2.1) hx h'⟩) hx

include h hc in
/-- **Pockets of the two kinds have no common point.** -/
theorem pocket_cross (hP : E3.Pocket I A true D) (hP' : E3.Pocket I A false D') : ¬ (D.U ∩ D'.U).Nonempty := fun hx => by
  have hU := pockets_region h hP hP' hx
  obtain ⟨a, b, ha, hb, e1, -⟩ := ends_heights h hc hP
  obtain ⟨-, h2, -, -, h5, -⟩ := pocket_iff.1 hP
  obtain ⟨g1, g2, -, -, g5, g6, -, g8⟩ := pocket_iff.1 hP'
  have hA : pt ((a : ℂ) * Complex.I) ∈ A.trace := e1 ▸ h5.1
  have h3 := h.lift_true ha hA
  have hcl : D.enter ∈ closure D'.U := hU ▸ (N79_1Rul.Nea.ends_closure h2).1
  have hn : D.enter ∉ D'.U := fun h => by
    obtain ⟨w, hw, e⟩ := pocket_strip hP' h
    rw [e1] at e
    have := congrArg Complex.re (N79_1RulHld.pt_emb.injective e)
    have hw : 0 < w.re := hw.1
    simp at this; linarith
  have low : D.enter ∉ (AnnularCut.liftShift A (-1)).trace := fun h4 => by
    have := h.lift_false ha (e1 ▸ h4); linarith
  rcases boundary_cases g2 hcl hn with h4 | h4 | ⟨ξ, h4, h6⟩
  · exact low (h4 ▸ g5.1)
  · exact low (h4 ▸ g6.1)
  · rcases lt_or_gt_of_ne h4 with h7 | h7
    · exact hc false D' hP' (-ξ) (by linarith) (Or.inl (by
        have : D'.chart (realPt (if false then -ξ else - -ξ)) = D.enter := by rw [h6]; simp
        rw [this]; exact h5.1))
    · exact low (h6 ▸ (g8 ξ h7).2)

/-- An end is an end of each other pocket with the same region. -/
theorem end_mem (hP : E3.Pocket I A r D) (hP' : E3.Pocket I A r D') (hc : CleanBank I A) (hU : D.U = D'.U) {x : Sph} (hx : x ∈ (lift A r).trace ∩ I.base)
    (hcl : x ∈ closure ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0)) (hxU : x ∈ closure D.U) : x = D'.enter ∨ x = D'.leave := by
  obtain ⟨-, h2, -⟩ := pocket_iff.1 hP
  obtain ⟨-, g2, -, -, g5, g6, -, g8⟩ := pocket_iff.1 hP'
  have sgn : ∀ {ξ : ℝ}, 0 < ξ → ∀ D₀ : Chamber, E3.Pocket I A r D₀ → D₀.chart (realPt (if r then ξ else -ξ)) ∉ (lift A r).trace := fun hξ D₀ h0 h => by
    refine hc r D₀ h0 _ hξ ?_
    cases r
    · exact Or.inr h
    · exact Or.inl h
  -- the closed bank side of the second pocket
  set C : Set ℂ := {z | z.im = 0 ∧ 0 ≤ (if r then z.re else -z.re)} with hC
  have hCc : IsClosed C := by
    have hr : Continuous fun z : ℂ => if r then z.re else -z.re := by cases r <;> simp <;> fun_prop
    exact IsClosed.inter (isClosed_eq Complex.continuous_im continuous_const) (isClosed_le (continuous_const (y := (0 : ℝ))) hr)
  have hCh : pt '' C ∪ {pole} ⊆ closure half := by
    rintro _ (⟨z, hz, rfl⟩ | rfl)
    · exact N59_2Fin.pt_mem_closure hz.1.ge
    · exact N1_1.pole_mem_closure_half
  have hK : IsClosed (D'.chart '' (pt '' C ∪ {pole})) := by
    have h3 : IsClosed (pt '' C ∪ {pole}) := by
      have e : (pt '' C ∪ {pole})ᶜ = pt '' Cᶜ := by
        ext w
        induction w using OnePoint.rec with
        | infty =>
          exact ⟨fun h => absurd (Or.inr rfl) h, fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z)⟩
        | coe z =>
          constructor
          · exact fun h => ⟨z, fun h' => h (Or.inl ⟨z, h', rfl⟩), rfl⟩
          · rintro ⟨w, hw, hw'⟩ (⟨w', h1, h2⟩ | h)
            · exact hw (by rw [N79_1RulHld.pt_emb.injective (hw'.trans h2.symm)]; exact h1)
            · exact OnePoint.coe_ne_infty z h
      exact ⟨by rw [e]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hCc.isOpen_compl⟩
    exact (h3.isCompact.image_of_continuousOn ((chart_cont g2).mono hCh)).isClosed
  have h4 : x ∈ D'.chart '' (pt '' C ∪ {pole}) := by
    refine closure_minimal ?_ hK hcl
    rintro _ ⟨ξ, hξ, rfl⟩
    have hs := sgn hξ D hP
    have hcl' : D.chart (realPt (if r then ξ else -ξ)) ∈ closure D'.U := hU ▸ mark_mem h2 _
    obtain ⟨y, hy, e⟩ := bank_point hP hξ
    have hn : D.chart (realPt (if r then ξ else -ξ)) ∉ D'.U := fun h => by
      obtain ⟨w, hw, e'⟩ := pocket_strip hP' h
      have := congrArg Complex.re (N79_1RulHld.pt_emb.injective (e'.trans e))
      have hw : 0 < w.re := hw.1
      simp at this; linarith
    show D.chart (realPt (if r then ξ else -ξ)) ∈ _
    rcases boundary_cases g2 hcl' hn with h5 | h5 | ⟨η, h5, h6⟩
    · exact absurd (h5 ▸ g5.1) hs
    · exact absurd (h5 ▸ g6.1) hs
    · rw [h6]
      refine ⟨_, Or.inl ⟨(η : ℂ), ⟨by simp, ?_⟩, rfl⟩, rfl⟩
      by_contra h7
      have h7 : (if r then η else -η) < 0 := by
        have := not_le.1 h7
        cases r <;> simpa using this
      refine hs ?_
      rw [h6]
      cases r
      · have := (g8 η (by simpa using h7)).2; simpa using this
      · have := (g8 (-η) (by simpa using h7)).2; simpa using this
  rcases off_end hP' hx (hU ▸ hxU) hc with h5 | h5 | ⟨ξ, hξ, h5⟩
  · exact Or.inl h5
  · exact Or.inr h5
  · exfalso
    obtain ⟨w, hw, hw'⟩ := h4
    have h6 : w = realPt (if r then -ξ else ξ) := chart_inj g2 (hCh hw) (real_mem _) (hw'.trans h5)
    rcases hw with ⟨z, hz, rfl⟩ | rfl
    · have h7 : z = ((if r then -ξ else ξ : ℝ) : ℂ) := N79_1RulHld.pt_emb.injective h6
      have h8 := hz.2
      rw [h7] at h8
      cases r <;> simp at h8 <;> linarith
    · exact OnePoint.coe_ne_infty _ h6.symm

include h hc in
/-- **Two pockets of one kind with a common point are equal.** -/
theorem pocket_same (hP : E3.Pocket I A r D) (hP' : E3.Pocket I A r D') (hx : (D.U ∩ D'.U).Nonempty) : D = D' := by
  have hU := pockets_region h hP hP' hx
  obtain ⟨-, h2, -, -, h5, h6, h7, -⟩ := pocket_iff.1 hP
  obtain ⟨-, g2, -, -, -, -, g7, -⟩ := pocket_iff.1 hP'
  have c := N79_1Rul.Nea.ends_closure h2
  have l := end_limits (r := r) h2
  have e1 := end_mem hP hP' hc hU h5 l.1 c.1
  have e2 := end_mem hP hP' hc hU h6 l.2 c.2
  have hne := ends_ne h2
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · cases D; cases D'; simp only at hU e1 e2; subst hU e1 e2; rfl
  · rw [e1, e2] at h7; exact absurd h7 g7.not_gt
  · exact absurd (e1.trans e2.symm) hne

end IGBlueprint.Lib.N78_Mua
