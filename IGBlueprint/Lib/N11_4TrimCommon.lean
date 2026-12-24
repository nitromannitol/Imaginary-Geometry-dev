import IGBlueprint.Lib.N11_4TrimGateStmt
import IGBlueprint.Lib.N11_4TrimFar
import IGBlueprint.Lib.N14_2Slit

/-!
# Node 11.4: the two cut domains have the same common part

The path's domain is the half plane off `F`, the alternative one is a component of the half plane off
`G`.  Cut both along the closed set `C` (the two gates and the hull of the far end).  If the part of
the first one seen from `p` misses `G`, and `F` and `G` agree on its closure off `C`, then the second
one has the same part.  This is the clause `same` of `TrimAltAt`, apart from the facts about `F`, `G`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg


theorem component_eq_of_agree {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {H F G C : Set X} (hH : IsOpen H) (hF : IsClosed F) (hC : IsClosed C) {p : X}
    (hp : p ∈ (H \ F) \ C) (hG : Disjoint (connectedComponentIn ((H \ F) \ C) p) G)
    (hFG : closure (connectedComponentIn ((H \ F) \ C) p) ∩ (F \ G) ⊆ C) :
    connectedComponentIn ((H \ G) \ C) p = connectedComponentIn ((H \ F) \ C) p := by
  have hopen : IsOpen ((H \ F) \ C) := (hH.sdiff hF).sdiff hC
  set U := connectedComponentIn ((H \ F) \ C) p with hU
  have hUG : U ⊆ (H \ G) \ C := fun q hq => by
    have h := connectedComponentIn_subset _ _ hq
    exact ⟨⟨h.1.1, disjoint_left.1 hG hq⟩, h.2⟩
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have h1 : U ⊆ connectedComponentIn ((H \ G) \ C) p :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hpU hUG
  refine Subset.antisymm ?_ h1
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    hopen.connectedComponentIn ⟨p, h1 hpU, hpU⟩ ?_
  rintro q ⟨hqc, hq⟩
  have hq' := connectedComponentIn_subset _ _ hq
  have hqF : q ∉ F := fun h => hq'.2 (hFG ⟨hqc, h, hq'.1.2⟩)
  have hqO : q ∈ (H \ F) \ C := ⟨⟨hq'.1.1, hqF⟩, hq'.2⟩
  obtain ⟨r, hrq, hrU⟩ := mem_closure_iff.1 hqc _ hopen.connectedComponentIn
    (mem_connectedComponentIn hqO)
  have e : connectedComponentIn ((H \ F) \ C) q = U :=
    (connectedComponentIn_eq hrq).trans
      (connectedComponentIn_eq (show r ∈ connectedComponentIn ((H \ F) \ C) p from hrU)).symm
  exact e ▸ mem_connectedComponentIn hqO

/-- Cutting a component of an open set sees the same as cutting the whole set. -/
theorem component_of_component {X : Type*} [TopologicalSpace X] {D C : Set X} {b p : X}
    (hp : p ∈ connectedComponentIn D b \ C) :
    connectedComponentIn (connectedComponentIn D b \ C) p = connectedComponentIn (D \ C) p := by
  refine Subset.antisymm (connectedComponentIn_mono _
    (sdiff_subset_sdiff_left (connectedComponentIn_subset _ _))) ?_
  have hpD : p ∈ D \ C := ⟨connectedComponentIn_subset _ _ hp.1, hp.2⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpD) fun q hq => ⟨?_, (connectedComponentIn_subset _ _ hq).2⟩
  rw [connectedComponentIn_eq hp.1]
  exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpD)
    ((connectedComponentIn_subset _ _).trans sdiff_subset)) hq

theorem isCompact_frameCut : IsCompact {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} := by
  refine (isCompact_Icc (a := (0:ℝ)) (b := 0)).reProdIm (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    |>.of_isClosed_subset ?_ ?_
  · unfold EndBox.frame
    simp only [mem_Icc, ofPred_and]
    exact ((isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)).inter
      ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  · rintro z ⟨-, h0, h1⟩
    exact ⟨⟨h0.ge, h0.le⟩, abs_le.1 h1⟩

theorem isClosed_hull {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (D : ℝ) :
    IsClosed (hull J κ D) := by
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  refine isClosed_closure.union (isClosed_iUnion_of_finite fun t => ?_)
  unfold behind
  split
  · rename_i P hP
    have hv := h t P hP
    refine (IsCompact.image ?_ (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
    refine IsCompact.union (isCompact_frameCut.image_of_continuousOn (hv.1.mono ?_))
      isClosed_closure.isCompact
    exact fun z hz => hz.1
  · exact isClosed_closure.inter isClosed_closure

/-- **The clause `same`.**  `G` is what is cut out for the alternative chord: it contains the trimmed
flanks and the crossing, and everything else in it is behind a gate, in the hull, or in a set `T` which
stays away from the first part (the completion). -/
theorem trimAlt_same {J₀ J₁ : Junction} {κ : Shape}
    {alt : (ℝ × ℝ) × Key → ChordData} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
    {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x : MidChord} (g : TrimGateAt J₀ J₁ κ phys W x)
    (hreg : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region)
    (late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ hull J₁ κ x.D₁)
    (hfl : FlankBoxes J₁ κ) {G : Set Sph} {b : Sph}
    (hflank : (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ⊆ G)
    (hcross : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ⊆ G)
    {T : Set Sph} (hT : Disjoint (closure (firstPart J₀ J₁ κ phys x)) T)
    (hrest : G ⊆ halfᶜ ∪ (⋃ t, (x.c t).trace) ∪ x.P.trace ∪ (hull J₀ κ x.D₀ ∪ T ∪ hull J₁ κ x.D₁))
    (halt : (alt (trim J₀ J₁ κ x)).region = connectedComponentIn (half \ G) b)
    (hbase : basePt J₀ J₁ κ phys x ∈ (alt (trim J₀ J₁ κ x)).region) :
    connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ firstCut J₀ J₁ κ phys x)
      (basePt J₀ J₁ κ phys x) = firstPart J₀ J₁ κ phys x := by
  set F : Set Sph := (⋃ t, (x.c t).trace) ∪ x.P.trace with hF
  set C : Set Sph := firstCut J₀ J₁ κ phys x with hC
  set p : Sph := basePt J₀ J₁ κ phys x with hp
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hFc : IsClosed F :=
    (isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed).union
      (isCompact_trace _).isClosed
  -- the base point is in the common part
  have hne : NeBot (𝓝[half] (pt 0)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (Lib.N4_5.pt_mem_closure_half (by simp))
  obtain ⟨w, hw⟩ := g.near₀.exists
  have hpreg : p ∈ x.d.region \ C := by
    have := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
    exact this
  -- the path's domain
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, x.d.region = connectedComponentIn (half \ F) b₀ := by
    obtain ⟨b₀, -, e⟩ := hreg
    exact ⟨b₀, e⟩
  have hpb : p ∈ connectedComponentIn (half \ F) b₀ \ C := hb₀ ▸ hpreg
  have eU : firstPart J₀ J₁ κ phys x = connectedComponentIn ((half \ F) \ C) p := by
    show connectedComponentIn (x.d.region \ C) p = _
    rw [hb₀]
    exact component_of_component hpb
  have eV : connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ C) p
      = connectedComponentIn ((half \ G) \ C) p := by
    rw [halt]
    exact component_of_component ⟨halt ▸ hbase, hpreg.2⟩
  have hsub : firstPart J₀ J₁ κ phys x ⊆ x.d.region \ C := connectedComponentIn_subset _ _
  have hregF : x.d.region ⊆ half \ F := hb₀ ▸ connectedComponentIn_subset _ _
  have hhull : hull J₁ κ x.D₁ ⊆ C := subset_union_right
  rw [eV, eU]
  refine component_eq_of_agree N17_2Far.isOpen_half hFc ?_ ⟨hregF hpreg.1, hpreg.2⟩ ?_ ?_
  · refine IsClosed.union (isClosed_iUnion_of_finite fun i => ?_) (isClosed_hull hfl _)
    exact (isCompact_transverse.image_of_continuousOn
      ((g.clear i).cont.mono fun z hz => hz.1)).isClosed
  · rw [← eU]
    refine disjoint_left.2 fun q hq hqG => ?_
    have hq' := hsub hq
    have hqF := hregF hq'.1
    rcases hrest hqG with ((h | h) | h) | ((h | h) | h)
    · exact h hqF.1
    · exact hqF.2 (Or.inl h)
    · exact hqF.2 (Or.inr h)
    · exact disjoint_left.1 g.behind (subset_closure hq) (Or.inl h)
    · exact disjoint_left.1 hT (subset_closure hq) h
    · exact hq'.2 (hhull h)
  · rw [← eU]
    rintro q ⟨hqc, hqF, hqG⟩
    rcases hqF with h | h
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      have hmono : closure (firstPart J₀ J₁ κ phys x) ⊆ closure (connectedComponentIn
          (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse) (basePt J₀ J₁ κ phys x)) :=
        closure_mono (connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left))
      rcases g.short₀ t ⟨hmono hqc, ht⟩ with h1 | h1
      · exact absurd (hflank (mem_iUnion_of_mem t h1)) hqG
      · exact hhull (late t h1)
    · exact absurd (hcross (g.pathOnly ⟨hqc, h⟩)) hqG

/-- What is cut out for the alternative chord of the path `x`, in the coordinates of the path: the
alternative region is a component of its complement in the half plane, and it is the boundary of the
half plane, the trimmed flanks, the crossing, the completion `R` with its piece of `v`, and the
closings. -/
theorem trimAlt_cut (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : Curve) (x : MidChord) :
    let z := trim J₀ J₁ κ x
    let G := dilation (Real.exp (-midS J₁ κ z)) '' trimK J₀ J₁ κ x₀ R z
    dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z =
        connectedComponentIn (half \ G)
          (dilation (Real.exp (-midS J₁ κ z)) (pt (midBasePoint J₁ κ))) ∧
      G = halfᶜ ∪ (⋃ t, (z.2.1 t).trace) ∪
        dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
          midBase (J₀.box κ).F.box R (x.cross J₀ κ) ∪ closings J₀ J₁ κ x₀ z := by
  intro z G
  set h := N14_2.dilationHomeo (Real.exp_pos (-midS J₁ κ z)) with hh
  have hfun : (h : Sph → Sph) = dilation (Real.exp (-midS J₁ κ z)) := rfl
  have hhalf : h '' halfᶜ = halfᶜ := by
    have e : h '' half = half := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (dilation_exp_mem_half _ _).2 hp
      · intro hq
        refine ⟨h.symm q, ?_, h.apply_symm_apply q⟩
        refine (dilation_exp_mem_half (-midS J₁ κ z) _).1 ?_
        rw [← hfun, h.apply_symm_apply]
        exact hq
    rw [image_compl_eq h.bijective, e]
  have hGc : h '' (trimK J₀ J₁ κ x₀ R z)ᶜ = half \ G := by
    rw [image_compl_eq h.bijective]
    refine Subset.antisymm (fun q hq => ⟨?_, hq⟩) fun q hq => hq.2
    by_contra hq'
    refine hq (image_mono (fun p hp => ?_) (hhalf.symm ▸ hq' : q ∈ h '' halfᶜ))
    exact Or.inl (Or.inl (Or.inl hp))
  constructor
  · rw [← hGc, ← hfun]
    unfold trimU Lib.N11_4BorelChart.region
    by_cases hb : pt (midBasePoint J₁ κ) ∈ (trimK J₀ J₁ κ x₀ R z)ᶜ
    · exact h.image_connectedComponentIn hb
    · rw [connectedComponentIn_eq_empty hb, image_empty, connectedComponentIn_eq_empty]
      rintro ⟨p, hp, e⟩
      exact hb (h.injective e ▸ hp)
  · have eS : ∀ A : Set Sph,
        h '' (dilation (Real.exp (midS J₁ κ z)) '' A) = A := fun A => by
      rw [hfun, image_image]
      conv_rhs => rw [← image_id A]
      refine image_congr fun q _ => ?_
      rw [dilation_dilation, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero]
      induction q using OnePoint.rec with
      | infty => rfl
      | coe v =>
        show ((((1:ℝ):ℂ) * v : ℂ) : Sph) = (v : Sph)
        rw [Complex.ofReal_one, one_mul]
    have eT : ∀ A : Set Sph, h '' (dilation (Real.exp (midT J₀ J₁ κ z)) '' A) =
        dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' A := fun A => by
      rw [hfun, image_image]
      refine image_congr fun q _ => ?_
      rw [dilation_dilation, ← Real.exp_add]
      congr 2
      show -midS J₁ κ z + (J₀.e.sign * (x.D₀ + (J₀.box κ).off) + midS J₁ κ z) = _
      rw [neg_add_cancel_comm_assoc]
      rfl
    show h '' trimK J₀ J₁ κ x₀ R z = _
    unfold trimK midK midCut
    simp only [image_union, image_iUnion, hhalf, eS, eT]
    rfl

end IGBlueprint.Lib.N11_4
