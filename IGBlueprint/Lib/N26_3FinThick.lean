import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Capacity

/-!
# Node 26.3: a simply connected proper window has thick boundary

The complement in the sphere of a simply connected plane domain is connected
(`compl_preconnected`): two disjoint closed pieces of it would be separated by open sets, the rest
of the sphere would be a compact subset of the domain, contained in a level, and the complement of
a level is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin

theorem compl_level {S C : Set ℂ} (h : Level S C) : IsPreconnected (pt '' C)ᶜ := by
  have hp : pole ∈ (pt '' C)ᶜ := fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he
  have e : (pt '' C)ᶜ = connectedComponentIn (pt '' C)ᶜ pole := by
    refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
    induction x using OnePoint.rec with
    | infty => exact mem_connectedComponentIn hp
    | coe w =>
      have h1 : w ∈ Cᶜ := fun hw => hx ⟨w, hw, rfl⟩
      rw [← h.full] at h1
      exact h1
  rw [e]
  exact isPreconnected_connectedComponentIn

theorem compl_preconnected_zero {S : Set ℂ} (h : SC S) (h0 : 0 ∈ S) : IsPreconnected (pt '' S)ᶜ := by
  have hS : IsOpen (pt '' S) := OnePoint.isOpenEmbedding_coe.isOpenMap _ h.isOpen
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  have hd : Disjoint ((pt '' S)ᶜ ∩ t) ((pt '' S)ᶜ ∩ t') := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact notMem_empty z (hno ▸ ⟨hz.1, hz.2, hz'.2⟩)
  obtain ⟨O, O', hO, hO', hs, hs', hOO⟩ :=
    normal_separation (hS.isClosed_compl.inter ht) (hS.isClosed_compl.inter ht') hd
  have hA : (pt '' S)ᶜ ⊆ O ∪ O' := fun z hz => (hcov hz).elim (fun h => Or.inl (hs ⟨hz, h⟩))
    fun h => Or.inr (hs' ⟨hz, h⟩)
  have hKc : IsCompact (O ∪ O')ᶜ := (hO.union hO').isClosed_compl.isCompact
  have hKS : (O ∪ O')ᶜ ⊆ pt '' S := compl_subset_comm.1 hA
  have hK : IsCompact (pt ⁻¹' (O ∪ O')ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff
      (hKS.trans (image_subset_range _ _))).2 hKc
  obtain ⟨C, hC, hKC⟩ := h.exists_level h0 hK fun z hz => by
    obtain ⟨w, hw, he⟩ := hKS hz
    exact OnePoint.coe_injective he ▸ hw
  have h1 : (pt '' C)ᶜ ⊆ O ∪ O' := fun z hz => by
    by_contra hz'
    obtain ⟨w, hw, rfl⟩ := hKS hz'
    exact hz ⟨w, interior_subset (hKC hz'), rfl⟩
  have h2 : (pt '' S)ᶜ ⊆ (pt '' C)ᶜ := compl_subset_compl.2 (image_mono hC.sub)
  obtain ⟨z, -, hz, hz'⟩ := compl_level hC O O' hO hO' h1 ⟨x, h2 hx, hs ⟨hx, hxt⟩⟩
    ⟨y, h2 hy, hs' ⟨hy, hyt⟩⟩
  exact Set.disjoint_left.1 hOO hz hz'

theorem compl_preconnected {S : Set ℂ} (h : SC S) : IsPreconnected (pt '' S)ᶜ := by
  obtain ⟨φ, hd, hb⟩ := h
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set a := φ 0 with ha
  have haS : a ∈ S := hb.mapsTo h0
  have h' : SC ((· + a) ⁻¹' S) := by
    refine ⟨fun w => φ w - a, hd.sub_const _, fun w hw => ?_, fun w hw v hv he => ?_, fun w hw => ?_⟩
    · show φ w - a + a ∈ S
      rw [sub_add_cancel]; exact hb.mapsTo hw
    · exact hb.injOn hw hv (sub_left_injective he)
    · obtain ⟨v, hv, he⟩ := hb.surjOn hw
      exact ⟨v, hv, by show φ v - a = w; rw [he]; exact add_sub_cancel_right _ _⟩
  have h1 := (compl_preconnected_zero h' (by show 0 + a ∈ S; rwa [zero_add])).image (translate a)
    (N30_2Trace.continuous_translate a).continuousOn
  convert h1 using 1
  ext x
  constructor
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact ⟨pole, fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he, rfl⟩
    | coe w =>
      refine ⟨pt (w - a), fun ⟨v, hv, he⟩ => hx ⟨w, ?_, rfl⟩, ?_⟩
      · have : v = w - a := OnePoint.coe_injective he
        have hv' : v + a ∈ S := hv
        rwa [this, sub_add_cancel] at hv'
      · show pt (w - a + a) = pt w
        rw [sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩ ⟨w, hw, he⟩
    induction y using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty _ he
    | coe v =>
      have : w = v + a := OnePoint.coe_injective he
      exact hy ⟨v, by show v + a ∈ S; rwa [← this], rfl⟩

/-- **A simply connected proper window has thick boundary.** -/
theorem thick_of_sc {U : Window} (h : scDomain U) (hU : U ≠ ⊤) : thickBoundary U := by
  have hc := compl_preconnected (sc_of_scDomain h)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ points U := by
    by_contra hno
    push Not at hno
    exact hU (TopologicalSpace.Opens.ext (eq_univ_of_forall hno))
  rintro _ ⟨x, hx, rfl⟩
  have e := hc.subset_connectedComponentIn hx Subset.rfl
  exact ⟨pt w, e fun ⟨v, hv, he⟩ => hw (OnePoint.coe_injective he ▸ hv), pole,
    e fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he, OnePoint.coe_ne_infty _⟩

end IGBlueprint.Lib.N26_3Fin
