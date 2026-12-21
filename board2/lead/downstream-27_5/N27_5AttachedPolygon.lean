import IGBlueprint.Lib.N27_5RationalSquares
import IGBlueprint.Lib.N27_5LastEntry
import IGBlueprint.Lib.SphereTopology

/-! The two gates lie at distinct last entrances into one fixed
polygonal observation component. The earlier removed path is attached
to the exterior, so its addition cannot create holes in that component. -/

set_option autoImplicit false
noncomputable section
open Set Topology Filter Bornology
open scoped Classical

namespace IGBlueprint.Lib.N27_5AttachedPolygon
open N27_5RationalSquares N27_5LastEntry

/-- The component remaining after removing a connected attached
obstacle has connected exterior and is simply connected. -/
theorem attached_component {O P : Set ℂ} (hO : IsOpen O) (hP : IsClosed P)
    (hOconn : IsConnected Oᶜ) (hPconn : IsConnected P)
    (hAttach : (Oᶜ∩P).Nonempty) (hUnbounded : ¬IsBounded Oᶜ)
    {x : ℂ} (hx : x∈O\P) :
    let S := connectedComponentIn (O\P) x
    IsOpen S ∧ IsConnected S ∧ IsConnected Sᶜ ∧ IsSimplyConnected S := by
  let S := connectedComponentIn (O\P) x
  have hS : IsOpen S := (hO.sdiff hP).connectedComponentIn
  have hSc : IsConnected S := isConnected_connectedComponentIn_iff.2 hx
  have he : (Oᶜ∪P)ᶜ=O\P := by ext z; simp
  have hExterior := SphereTopology.isConnected_compl_of_isComp
    (hO.isClosed_compl.union hP) (IsConnected.union hAttach hOconn hPconn)
    (show IsComp (Oᶜ∪P)ᶜ S by rw [he];exact ⟨x,hx,rfl⟩)
  refine ⟨hS,hSc,hExterior,InteractingSLE.isSimplyConnected_of_forall_not_isBounded hS hSc ?_⟩
  intro a ha hBound
  apply hUnbounded
  have hsub : Oᶜ⊆Sᶜ := compl_subset_compl.2 ((connectedComponentIn_subset _ _).trans diff_subset)
  exact hBound.subset (hsub.trans (hExterior.2.subset_connectedComponentIn ha subset_rfl))

/-- A compact protected suffix starting at a seed in the chosen
component stays in that component. This does not require any
restriction on the number of earlier entrances. -/
theorem suffix_in_component {a : ℝ→ℂ} {u v : ℝ} (huv : u≤v)
    (ha : ContinuousOn a (Icc u v)) {O : Set ℂ}
    (hInside : a '' Icc u v⊆O) {r : ℝ} (hr : r∈Icc u v) :
    a '' Icc u v⊆connectedComponentIn O (a r) :=
  ((convex_Icc u v).isPreconnected.image a ha).subset_connectedComponentIn
    (mem_image_of_mem _ hr) hInside

/-- Remove a polygonal buffer of the first incoming prefix, leaving
its later protected tail and the common point in one component. Its
last entry is in the chosen small neighborhood, while the other
incoming tail's last entry lies outside that neighborhood. -/
theorem exists_separate_entries_attached {a b : ℝ→ℂ} {O N : Set ℂ}
    {r y y' s S v t : ℝ}
    (hry : r≤y) (hyy : y<y') (hys : y'<s) (hsS : s≤S) (hvt : v<t)
    (ha : ContinuousOn a (Icc r S)) (hai : InjOn a (Icc r S))
    (hb : ContinuousOn b (Icc v t))
    (hO : IsOpen O)
    (har : a r∉O) (hbv : b v∉O)
    (hTail : a '' Icc y' S⊆O) (hNear : a '' Icc y y'⊆N)
    (hOther : Disjoint (b '' Icc v t) N) (hMeet : a s=b t) :
    ∃ F : Finset SquareIndex,
      let D := connectedComponentIn (O\closedUnion F) (a s)
      IsConnected (closedUnion F) ∧ (Oᶜ ∩ closedUnion F).Nonempty ∧
      a s ∈ O \ closedUnion F ∧ IsOpen D ∧ IsConnected D ∧
      a '' Icc y' S⊆D ∧
      ∃ u∈Ico y y',∃ w∈Ico v t,
        a u∈frontier D ∧ b w∈frontier D ∧ a u≠b w ∧
        (∀ q∈Ioc u S,a q∈D) ∧ (∀ q∈Ioc w t,b q∈D) := by
  let K := a '' Icc r y
  let L := a '' Icc y' S
  have hKsub : Icc r y⊆Icc r S := Icc_subset_Icc_right (hyy.le.trans (hys.le.trans hsS))
  have hLsub : Icc y' S⊆Icc r S := Icc_subset_Icc_left (hry.trans hyy.le)
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (ha.mono hKsub)
  have hL : IsCompact L := isCompact_Icc.image_of_continuousOn (ha.mono hLsub)
  have hKconn : IsConnected K := (isConnected_Icc hry).image a (ha.mono hKsub)
  have hKL : K⊆Lᶜ := by
    rintro _ ⟨u,hu,rfl⟩ ⟨w,hw,he⟩
    exact (not_le_of_gt hyy) (hw.1.trans ((hai (hLsub hw) (hKsub hu) he).le.trans hu.2))
  obtain ⟨F,hF,hFO,hFc⟩ := exists_closed_polygon hK hKconn hL.isClosed.isOpen_compl hKL
  let P := closedUnion F
  let D := connectedComponentIn (O\P) (a s)
  have hAr : a r∈P := open_subset_closed F (hF (mem_image_of_mem _ ⟨le_rfl,hry⟩))
  have hAy : a y∈P := open_subset_closed F (hF (mem_image_of_mem _ ⟨hry,le_rfl⟩))
  have hLinside : L⊆O\P := fun z hz=>⟨hTail hz,fun hP=>hFO hP hz⟩
  have hSIn : a s∈O\P := hLinside (mem_image_of_mem _ ⟨hys.le,hsS⟩)
  have hDo : IsOpen D := (hO.sdiff (isClosed_union F)).connectedComponentIn
  have hDc : IsConnected D := isConnected_connectedComponentIn_iff.2 hSIn
  have hLD : L⊆D := suffix_in_component (hys.le.trans hsS) (ha.mono hLsub)
    hLinside ⟨hys.le,hsS⟩
  have hAentry : a y'∈D := hLD (mem_image_of_mem _ ⟨le_rfl,hys.le.trans hsS⟩)
  have hAN : a y∉D := fun h=> (connectedComponentIn_subset _ _ h).2 hAy
  have hbN : b v∉D := fun h=>hbv (connectedComponentIn_subset _ _ h).1
  have hbT : b t∈D := hMeet ▸ mem_connectedComponentIn hSIn
  obtain ⟨u,hu,huf,huAfter⟩ := exists_last_entry hyy
    (ha.mono (Icc_subset_Icc (hry) (hys.le.trans hsS))) hDo hAN hAentry
  obtain ⟨w,hw,hwf,hwAfter⟩ := exists_last_entry hvt hb hDo hbN hbT
  have hNe : a u≠b w := by
    intro h
    have hN : a u∈N := hNear (mem_image_of_mem _ ⟨hu.1,hu.2.le⟩)
    exact Set.disjoint_left.1 hOther (mem_image_of_mem _ ⟨hw.1,hw.2.le⟩) (h ▸ hN)
  refine ⟨F,hFc,⟨a r,har,hAr⟩,hSIn,hDo,hDc,hLD,u,hu,w,hw,huf,hwf,hNe,?_,hwAfter⟩
  intro q hq
  rcases le_total q y' with hqy|hyq
  · exact huAfter q ⟨hq.1,hqy⟩
  · exact hLD (mem_image_of_mem _ ⟨hyq,hq.2⟩)

/-- The original simple connectedness conclusion follows when the
observation exterior is connected and unbounded. -/
theorem exists_separate_entries {a b : ℝ→ℂ} {O N : Set ℂ}
    {r y y' s S v t : ℝ}
    (hry : r≤y) (hyy : y<y') (hys : y'<s) (hsS : s≤S) (hvt : v<t)
    (ha : ContinuousOn a (Icc r S)) (hai : InjOn a (Icc r S))
    (hb : ContinuousOn b (Icc v t))
    (hO : IsOpen O) (hOconn : IsConnected Oᶜ) (hUnbounded : ¬IsBounded Oᶜ)
    (har : a r∉O) (hbv : b v∉O)
    (hTail : a '' Icc y' S⊆O) (hNear : a '' Icc y y'⊆N)
    (hOther : Disjoint (b '' Icc v t) N) (hMeet : a s=b t) :
    ∃ F : Finset SquareIndex,
      let D := connectedComponentIn (O\closedUnion F) (a s)
      IsOpen D ∧ IsConnected D ∧ IsSimplyConnected D ∧
      a '' Icc y' S⊆D ∧
      ∃ u∈Ico y y',∃ w∈Ico v t,
        a u∈frontier D ∧ b w∈frontier D ∧ a u≠b w ∧
        (∀ q∈Ioc u S,a q∈D) ∧ (∀ q∈Ioc w t,b q∈D) := by
  obtain ⟨F,hFc,hAttach,hIn,hDo,hDc,hLD,hEntries⟩ := exists_separate_entries_attached
    hry hyy hys hsS hvt ha hai hb hO har hbv hTail hNear hOther hMeet
  have hD := attached_component hO (isClosed_union F) hOconn hFc hAttach hUnbounded hIn
  exact ⟨F,hDo,hDc,hD.2.2.2,hLD,hEntries⟩

end IGBlueprint.Lib.N27_5AttachedPolygon

#print axioms IGBlueprint.Lib.N27_5AttachedPolygon.attached_component
#print axioms IGBlueprint.Lib.N27_5AttachedPolygon.exists_separate_entries

#print axioms IGBlueprint.Lib.N27_5AttachedPolygon.exists_separate_entries_attached
