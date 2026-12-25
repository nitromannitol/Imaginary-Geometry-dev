import IGBlueprint.Lib.N77_3FinFac
import MoT.S05M7A

/-!
# 5.M7, part B: the extension for the half-plane

A boundary point of `U` is sent to `∞`. The boundary of `U` is connected, so it lies in one component `C` of `S`; `U` is a component of the
complement of `C` as well, and `C` is a locally connected continuum. So one Riemann map of `U` extends
(`IGBlueprint.Lib.SphereRiemann.exists_extended`), and with it all (`N25_6Land.extend_chart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology

namespace MoT.S05M7

variable {f g : SphereMap} {S U V : Region}

/-- The components of a compact locally connected set are compact and locally connected. -/
theorem comp_facts (hS : IsCompact S) (hl : LocConn S) {p : Sph} (hp : p ∈ S) :
    IsCompact (connectedComponentIn S p) ∧ LocConn (connectedComponentIn S p) := by
  have hsub := connectedComponentIn_subset S p
  refine ⟨(isClosed_of_closure_subset ?_).isCompact, fun x hx O hO => ?_⟩
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hp)) (closure_minimal hsub hS.isClosed)
  · obtain ⟨W, hW, hWc, hWn⟩ := hl x (hsub hx) O hO
    have hxW : x ∈ W := mem_of_mem_nhdsWithin (hsub hx) hWn
    refine ⟨W, fun y hy => ⟨?_, (hW hy).2⟩, hWc, nhdsWithin_mono _ hsub hWn⟩
    rw [connectedComponentIn_eq hx]
    exact hWc.subset_connectedComponentIn hxW (fun z hz => (hW hz).1) hy

/-- The case where `∞` is a boundary point. -/
theorem extend_pole (hS : IsCompact S) (hl : LocConn S) (hU : IsComp Sᶜ U) (hp : pole ∈ frontier U)
    (hf : IsUniformization f half U) : ∃ g : SphereMap, EqOn g f half ∧ ContinuousOn g (closure half) := by
  have hUo := hf.2.1.1
  have hpU : pole ∉ U := by
    rw [hUo.frontier_eq] at hp; exact hp.2
  have hfr : frontier U ⊆ S := frontier_subset_of_isComp_compl hS.isClosed hU
  set C := connectedComponentIn S pole
  have hpC : pole ∈ C := mem_connectedComponentIn (hfr hp)
  have hfC : frontier U ⊆ C := (frontier_preconnected hf hpU).subset_connectedComponentIn hp hfr
  obtain ⟨hCc, hCl⟩ := comp_facts hS hl (hfr hp)
  obtain ⟨u, hu⟩ := hf.2.1.2.nonempty
  have hUC : U ⊆ Cᶜ := fun x hx hxC => isComp_subset hU hx (connectedComponentIn_subset _ _ hxC)
  have hcomp : IsComp Cᶜ U := by
    refine ⟨u, hUC hu, Subset.antisymm (hf.2.1.2.isPreconnected.subset_connectedComponentIn hu hUC) ?_⟩
    exact Lib.N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨u, mem_connectedComponentIn (hUC hu), hu⟩
      (disjoint_left.2 fun x hx hxf => connectedComponentIn_subset _ _ hx (hfC hxf))
  have hnt : C.Nontrivial := by
    by_contra h
    have hsing := (not_nontrivial_iff.1 h)
    refine no_plane hf fun w => ?_
    have hr : range pt ⊆ U := Lib.N29_8Lens.sub_of_frontier (isPreconnected_range OnePoint.continuous_coe) (by
        obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (show u ≠ OnePoint.infty from fun h => by subst h; exact hpU hu)
        exact ⟨_, ⟨v, rfl⟩, hu⟩)
      (disjoint_left.2 (by
        rintro _ ⟨v, rfl⟩ hv
        exact pt_ne_pole v (hsing (hfC hv) hpC)))
    exact hr ⟨w, rfl⟩
  obtain ⟨h, hh⟩ := exists_extended hCc ⟨⟨_, hpC⟩, isPreconnected_connectedComponentIn⟩ hnt
    (locallyConnectedSpace_of_locConn hCl) hcomp
  obtain ⟨h1, h2, h3⟩ := chart_facts hf hpU
  obtain ⟨F, hF, hFe⟩ := Lib.N25_6Land.extend_chart hh hpU h2 h3
  refine ⟨F, ?_, hF.2⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hFe z hz, h1 z hz]

/-- **The extension for the half-plane.** -/
theorem extend_half (hS : IsCompact S) (hl : LocConn S) (hU : IsComp Sᶜ U) (hf : IsUniformization f half U) :
    ∃ g : SphereMap, EqOn g f half ∧ ContinuousOn g (closure half) := by
  have hne : (frontier U).Nonempty := by
    by_contra h
    refine no_plane hf fun w => ?_
    have := Lib.N29_8Lens.sub_of_frontier (D := U) isPreconnected_univ (by simpa using hf.2.1.2.nonempty)
      (by rw [not_nonempty_iff_eq_empty.1 h]; exact disjoint_empty _)
    exact this (mem_univ _)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hM, hMf⟩ := move hf x
  have hc : IsComp (M '' S)ᶜ (M '' U) := by
    rw [← M.image_compl]; exact isComp_image M hU
  obtain ⟨G, hG, hGc⟩ := extend_pole (hS.image M.continuous) (hl.image_homeomorph M) hc
    (by rw [← M.image_frontier, ← hM]; exact mem_image_of_mem M hx) hMf
  refine ⟨M.symm ∘ G, fun z hz => ?_, M.symm.continuous.comp_continuousOn hGc⟩
  show M.symm (G z) = f z
  rw [hG hz]
  exact M.symm_apply_apply _

/-- A continuous extension is an extended chart. -/
theorem extended_of_eqOn (hf : IsUniformization f V U) (hg : EqOn g f V) (hc : ContinuousOn g (closure V)) :
    Extended g V U := by
  refine ⟨⟨hf.1, hf.2.1, hf.2.2.1.congr hg.symm, hf.2.2.2.1.congr hg, fun z hz hne => ?_⟩, hc⟩
  rw [hg hz] at hne
  refine (hf.2.2.2.2 z hz hne).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_preimage_pt hf.1.1).mem_nhds hz] with y hy
  exact congrArg value (hg hy)

theorem image_closure_eq (hg : Extended g V U) : g '' closure V = closure U := by
  apply Subset.antisymm
  · rw [← hg.1.2.2.1.image_eq]; exact hg.2.image_closure
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hg.2).isClosed
    rw [← hg.1.2.2.1.image_eq]; exact image_mono subset_closure

/-- A chart of the disk read in the half-plane. -/
theorem disc_half (hf : IsUniformization f disc U) : IsUniformization (f ∘ Lib.HydroBdry.T) half U := by
  have hb : BijOn Lib.HydroBdry.T half disc := by
    have := (Lib.HydroBdry.T.injective.injOn (s := half)).bijOn_image
    rwa [Lib.HydroBdry.T_image_half] at this
  refine ⟨Lib.HydroBdry.isRegion_half', hf.2.1, hf.2.2.1.comp hb,
    hf.2.2.2.1.comp Lib.HydroBdry.T.continuous.continuousOn hb.mapsTo, fun z hz hne => ?_⟩
  have hzH : z ∈ H := by obtain ⟨w, hw, e⟩ := hz; exact pt_injective e ▸ hw
  have h1 := Lib.HydroBdry.mem_H_ne hzH
  have h2 := Lib.HydroBdry.T_pt h1
  refine HoloAt.comp (Lib.HydroBdry.holoAt_T h1) Lib.HydroBdry.T.continuous.continuousAt h2 ?_
  refine hf.2.2.2.2 _ (h2 ▸ hb.mapsTo hz) ?_
  rw [← h2]; exact hne

end MoT.S05M7
