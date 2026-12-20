import IGBlueprint.Lib.N30_1LocalBank
import IGBlueprint.Lib.N30_1Exceptions
import IGBlueprint.Lib.N30_1WindowCover
import IGBlueprint.Lib.N30_1Component

/-! Finite physical exceptions suffice whenever the observed compact
union locally consists of one recorded simple bank off those values.
In particular this proves the geometric access conclusion for finitely
many arcs with finite pairwise intersections, given the circular chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1IsolatedExceptions

/-- The finite-exception conclusion for locally single banks. The finite
circular uniformization is an explicit hypothesis, independently of the
geometric proof of the access conclusion. -/
theorem finiteExceptions_of_local_banks {n : ℕ} {c : Fin n → Curve}
    {V : Window} (hV : smoothBoundary V) (w : Fin n → ℝ → ℂ)
    (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1)) (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hrecord : ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
      ((c i).part s t).Simple ∧
      pt ⁻¹' ((c i).part s t).openTrace = arcInt (N30_1Disk.sub (w i) s t))
    {A O : Set ℂ} {F : SphereMap} (hA : IsComp (points V \ ⋃ i, arc (w i)) A)
    (hAc : IsCompact (closure A)) (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A))
    {E : Set ℂ} (hE : E.Finite)
    (hlocal : ∀ p ∈ frontier A, p ∉ frontier (points V) → p ∉ E →
      ∃ i, p ∈ arcInt (w i) ∧ ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧ N ⊆ points V ∧
        ∀ z ∈ N, z ∈ (⋃ i, arc (w i)) ↔ z ∈ arc (w i)) :
    finiteExceptions c V A := by
  let K := ⋃ i, arc (w i)
  let L := pt '' (frontier (points V) ∪ K)
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i => (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed)
  have hA' := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hLcl : IsClosed (frontier (points V) ∪ K) := isClosed_frontier.union hK
  have hAo := (SphereTopology.isRegion_of_isComp hLcl.isOpen_compl hA').1
  have hfr : frontier A ⊆ frontier (points V) ∪ K := by
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp hLcl.isOpen_compl hA'
  have hLfr : pt '' frontier A ⊆ L := image_mono hfr
  have hLd : Disjoint (pt '' A) L := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    exact SphereTopology.isComp_subset hA' hz (OnePoint.coe_injective he ▸ hy)
  have hLid : L = pt '' frontier (points V) ∪ ⋃ i, (pt ∘ w i) '' Icc 0 1 := by
    unfold L K
    rw [image_union,image_iUnion]
    congr 1
    ext z
    simp only [mem_iUnion,image_image]
    rfl
  obtain ⟨hLc,hCover⟩ := N30_1WindowCover.closed_punctured_window_cover hV (fun i => pt ∘ w i)
    (fun i => OnePoint.continuous_coe.comp_continuousOn (hwc i))
    (fun i => OnePoint.coe_injective.comp_injOn (hwi i))
  rw [← hLid] at hLc hCover
  refine N30_1Exceptions.finiteExceptions_of_bad_values hO hF hAc hLc hLfr hLd (hE.image pt)
    (fun p _ => hCover p) ?_
  intro x hx hxE
  let p := localCoord F x
  by_cases hpV : p ∈ frontier (points V)
  · exact Or.inl hpV
  · right
    have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
    have hpA : p ∈ frontier A := N30_1Chart.mapsTo_frontier hF hOo hAo hAc hx
    have hFx : pt p = F (pt x) := by
      have hFmaps := hF.1.2.2.1.mapsTo.closure_of_continuousOn hF.2
      rw [N30_1Chart.closure_pt_image hAc] at hFmaps
      obtain ⟨y,hy,he⟩ := hFmaps (image_closure_subset_closure_image OnePoint.continuous_coe
        ⟨x,frontier_subset_closure hx,rfl⟩)
      change pt (value (F (pt x))) = F (pt x)
      change pt y = F (pt x) at he
      calc
        pt (value (F (pt x))) = pt (value (pt y)) := congrArg (pt ∘ value) he.symm
        _ = F (pt x) := he
    have hpE : p ∉ E := fun he => hxE (hFx ▸ mem_image_of_mem pt he)
    obtain ⟨i,hip,N,hNo,hpN,hNV,hKloc⟩ := hlocal p hpA hpV hpE
    obtain ⟨-,hfc,hfb,-⟩ := N30_1Chart.coordinate_data hF hAc
    exact ⟨i,N30_1LocalBank.oneSidedAccess_of_isolated_bank hA hO hx (hfc.mono subset_closure)
      ((hfc x (frontier_subset_closure hx)).mono subset_closure) hfb.mapsTo (hwc i) (hwi i)
      hip hNo hpN hNV hKloc (hrecord i)⟩

/-- For finitely many arcs with only finitely many pairwise intersections,
the endpoints and intersections are enough as physical exceptional values. -/
theorem finiteExceptions_of_finite_intersections {n : ℕ} {c : Fin n → Curve}
    {V : Window} (hV : smoothBoundary V) (w : Fin n → ℝ → ℂ)
    (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1)) (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hwV : ∀ i, arc (w i) ⊆ closure (points V))
    (hpair : ∀ i j, i ≠ j → (arc (w i) ∩ arc (w j)).Finite)
    (hrecord : ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
      ((c i).part s t).Simple ∧
      pt ⁻¹' ((c i).part s t).openTrace = arcInt (N30_1Disk.sub (w i) s t))
    {A O : Set ℂ} {F : SphereMap} (hA : IsComp (points V \ ⋃ i, arc (w i)) A)
    (hAc : IsCompact (closure A)) (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A)) :
    finiteExceptions c V A := by
  let K := ⋃ i, arc (w i)
  let E := (⋃ i, {w i 0,w i 1}) ∪ ⋃ i, ⋃ j ∈ {j | j ≠ i}, arc (w i) ∩ arc (w j)
  have hE : E.Finite := (Set.finite_iUnion fun i => finite_insert.mpr (finite_singleton _)).union
    (Set.finite_iUnion fun i => (Set.toFinite {j : Fin n | j ≠ i}).biUnion fun j hj => hpair i j (Ne.symm hj))
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i => (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed)
  have hA' := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hfr : frontier A ⊆ frontier (points V) ∪ K := by
    change frontier A ⊆ frontier (V : Set ℂ) ∪ K
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp
      (isClosed_frontier.union hK).isOpen_compl hA'
  refine finiteExceptions_of_local_banks hV w hwc hwi hrecord hA hAc hO hF hE ?_
  intro p hp hpV hpE
  obtain ⟨i,hip⟩ := mem_iUnion.1 ((hfr hp).resolve_left hpV)
  have hnot0 : p ≠ w i 0 := fun h => hpE (Or.inl (mem_iUnion.2 ⟨i,Or.inl h⟩))
  have hnot1 : p ≠ w i 1 := fun h => hpE (Or.inl (mem_iUnion.2 ⟨i,Or.inr h⟩))
  have hpInt : p ∈ arcInt (w i) := by
    have hi : IsArcFrom (w i) (w i 0) (w i 1) := ⟨hwc i,hwi i,rfl,rfl⟩
    exact ((hi.mem_arc hip).resolve_right (fun h => h.elim hnot0 hnot1))
  let Kother := ⋃ j ∈ {j : Fin n | j ≠ i}, arc (w j)
  have hKother : IsClosed Kother := (Set.toFinite _).isClosed_biUnion fun j hj =>
    (isCompact_Icc.image_of_continuousOn (hwc j)).isClosed
  have hpother : p ∉ Kother := by
    intro he
    obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.1 he
    exact hpE (Or.inr (mem_iUnion.2 ⟨i,mem_iUnion₂.2 ⟨j,hj,hip,hpj⟩⟩))
  let N := points V \ Kother
  have hN : IsOpen N := V.isOpen.sdiff hKother
  have hpV' : p ∈ points V := by
    by_contra hn
    exact hpV (V.isOpen.frontier_eq.symm ▸ ⟨hwV i hip,hn⟩)
  have hpN : p ∈ N := ⟨hpV',hpother⟩
  refine ⟨i,hpInt,N,hN,hpN,sdiff_subset,?_⟩
  intro z hz
  constructor
  · intro hzK
    obtain ⟨j,hj⟩ := mem_iUnion.1 hzK
    by_cases he : j = i
    · exact he ▸ hj
    · exact (hz.2 (mem_iUnion₂.2 ⟨j,he,hj⟩)).elim
  · exact fun h => mem_iUnion.2 ⟨i,h⟩

end IGBlueprint.Lib.N30_1IsolatedExceptions
