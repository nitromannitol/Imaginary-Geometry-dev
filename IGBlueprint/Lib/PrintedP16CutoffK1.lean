import IGBlueprint.Lib.PrintedP16CutoffStatements
import IGBlueprint.Lib.N24_3FinLoss

/-!
# Components cut off by the path: the loss time and the disk map

`k1` is the piece `K1`. A bounded component of the complement of the path has one loss time, it is
already a component at that time, and it is the conformal image of the disk by a map which is
continuous on the closed disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (puncDisc)
open IGBlueprint.Lib.N24_3Fin (hull_trace ray_trace trans_e)
open IGBlueprint.Lib.N22_1Fin (starts_exterior exterior_anti bddAbove_exterior loss_le)

theorem pt_val {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

theorem continuousAt_val {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact SphereRiemann.continuousAt_value z

/-- A component of the complement of a hull which is not the outer one has a disk map. -/
theorem exists_diskMap {K V : Set ℂ} (hK : N24_3Fin.Hull K) (hV : IsComp Kᶜ V)
    (hd : Disjoint V (N24_3Fin.ext K)) : ∃ F, DiskMap F V := by
  obtain ⟨z, hz, hVz⟩ := hV
  have hzV : z ∈ V := hVz ▸ mem_connectedComponentIn hz
  have hpre : pt ⁻¹' (pt '' K)ᶜ = Kᶜ := by
    rw [preimage_compl]
    exact congrArg compl (preimage_image_eq K OnePoint.coe_injective)
  have hzA : pt z ∈ (pt '' K)ᶜ := by
    have h : z ∈ pt ⁻¹' (pt '' K)ᶜ := by rw [hpre]; exact hz
    exact h
  set U : Set Sph := connectedComponentIn (pt '' K)ᶜ (pt z) with hU
  have hUo : IsOpen (unboundedComp K) := hK.isClosed_pt.isOpen_compl.connectedComponentIn
  have hpU : pole ∉ U := fun h => by
    have h1 : U = unboundedComp K := connectedComponentIn_eq h
    refine disjoint_left.1 hd hzV ?_
    show pt z ∈ unboundedComp K
    rw [← h1]
    exact mem_connectedComponentIn hzA
  have hUV : pt ⁻¹' U = V := by
    rw [hU, SphereRiemann.preimage_pt_connectedComponentIn hpU, hpre, hVz]
  have hdis : Disjoint U (unboundedComp K) := by
    refine disjoint_left.2 fun x h1 h2 => hpU ?_
    have h3 : U = connectedComponentIn (pt '' K)ᶜ x := connectedComponentIn_eq h1
    have h4 : unboundedComp K = connectedComponentIn (pt '' K)ᶜ x := connectedComponentIn_eq h2
    rw [h3, ← h4]
    exact mem_connectedComponentIn fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0
  have hpc : pole ∉ closure U := fun h => by
    obtain ⟨x, h1, h2⟩ := mem_closure_iff.1 h _ hUo
      (mem_connectedComponentIn fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0)
    exact disjoint_left.1 hdis h2 h1
  obtain ⟨f, ⟨-, -, hb, hfc, hfd⟩, hfe⟩ := SphereRiemann.exists_extended
    (hK.comp.image OnePoint.continuous_coe)
    (hK.conn.image _ OnePoint.continuous_coe.continuousOn) (hK.nontriv.image OnePoint.coe_injective)
    (SphereRiemann.locallyConnectedSpace_of_locConn (HydroTrack.locConn_pt_image hK.lc))
    (U := U) ⟨pt z, hzA, rfl⟩
  have hm : ∀ x ∈ D, f (pt x) ∈ U := fun x hx => hb.mapsTo (mem_image_of_mem _ hx)
  have hne : ∀ x ∈ D, f (pt x) ≠ pole := fun x hx h => hpU (h ▸ hm x hx)
  have hcl : MapsTo pt (closure D) (closure disc) := fun x hx =>
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hx)
  have hmc : MapsTo f (closure disc) (closure U) := hb.mapsTo.closure_of_continuousOn hfe
  refine ⟨localCoord f, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · have h1 : ContinuousWithinAt (f ∘ pt) (closure D) x :=
      (hfe _ (hcl hx)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    have h2 : f (pt x) ≠ pole := fun h => hpc (by
      have h3 := hmc (hcl hx)
      rwa [h] at h3)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) (continuousAt_val h2) h1
  · exact (hfd x (mem_image_of_mem _ hx) (hne x hx)).differentiableWithinAt
  · have h1 : f (pt x) = f (pt y) := by
      rw [← pt_val (hne x hx), ← pt_val (hne y hy)]
      exact congrArg pt hxy
    exact OnePoint.coe_injective (hb.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) h1)
  · rw [← hUV]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      show pt (value (f (pt x))) ∈ U
      rw [pt_val (hne x hx)]
      exact hm x hx
    · obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hb.surjOn hy
      refine ⟨x, hx, ?_⟩
      show value (f (pt x)) = y
      rw [h]
      rfl

/-- A connected set off the path which meets the outer component lies in it. -/
theorem subset_exterior {e : PlaneRay} {t : ℝ} {A : Set ℂ} (hA : IsPreconnected A)
    (ho : A ⊆ e.outside t) {z : ℂ} (hz : z ∈ A) (hzt : z ∈ e.exterior t) : A ⊆ e.exterior t := by
  have h1 : IsPreconnected (pt '' A) := hA.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' A ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact ho hx (OnePoint.coe_injective hxy ▸ hy)
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem _ hz) h2
  have h4 : e.domain t = connectedComponentIn (pt '' e.trace t)ᶜ (pt z) :=
    connectedComponentIn_eq hzt
  intro x hx
  show pt x ∈ e.domain t
  rw [h4]
  exact h3 (mem_image_of_mem _ hx)

/-- The path after the time `S` runs in the closure of the outer component at `S`. -/
theorem eta_mem_closure_exterior {e : PlaneRay} {T S u : ℝ} (hg : e.geometricTo T) (hSu : S ≤ u)
    (hu : u ≤ T) : e.η u ∈ closure (e.exterior S) := by
  have hS := hull_trace hg (hSu.trans hu)
  have tr := trans_e hg hSu hu
  have hn := N24_3Fin.norm_cis' (-e.U u)
  have h0 : cis (-e.U u) ≠ 0 := by intro h; simp [h] at hn
  have h1 := N24_3Fin.tip_e hg hSu hu
  set y := N24_3Fin.psi e S u (cis (-e.U u))
  have hy : ‖y‖ ≤ 1 := tr.le hn.le
  have hy0 : y ≠ 0 := tr.ne _ hn.le h0
  have hsub : (puncDisc : Set ℂ) ⊆ closedBall 0 1 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  have hc : ContinuousWithinAt (N24_3Fin.F (e.trace S)) puncDisc y :=
    (hS.F_cont y ⟨by simpa using hy, hy0⟩).mono hsub
  have hyc : y ∈ closure (puncDisc : Set ℂ) := by
    have h2 : y ∈ ({0}ᶜ : Set ℂ) ∩ closure (ball 0 1) := by
      rw [closure_ball _ one_ne_zero]; exact ⟨hy0, by simpa using hy⟩
    have h3 := isOpen_compl_singleton.inter_closure h2
    rwa [inter_comm] at h3
  rw [(ray_trace hg (hSu.trans hu)).2.1, ← h1]
  exact hc.mem_closure hyc fun w hw => hS.F_mem hw

theorem k1 : K1 := by
  intro e s V hg hV
  obtain ⟨⟨z₀, hz₀, hVe⟩, hd⟩ := hV
  have hcomp : IsComp (e.outside s) V := ⟨z₀, hz₀, hVe⟩
  have hsub : V ⊆ e.outside s := hVe ▸ connectedComponentIn_subset _ _
  have hz₀V : z₀ ∈ V := hVe ▸ mem_connectedComponentIn hz₀
  have hpre : IsPreconnected V := hVe ▸ isPreconnected_connectedComponentIn
  have hnx : ∀ z ∈ V, z ∉ e.exterior s := fun z hz h => disjoint_left.1 hd hz h
  have hV0 : (0 : ℂ) ∉ V := fun h => hsub h (mem_insert _ _)
  have hne : ∀ z ∈ V, z ≠ 0 := fun z hz h => hV0 (h ▸ hz)
  have hle : ∀ z ∈ V, ∀ w ∈ V, e.loss z ≤ e.loss w := fun z hz w hw => by
    obtain ⟨t₀, ht₀⟩ := starts_exterior hg.1 (hne z hz)
    refine csSup_le ⟨t₀, ht₀ t₀ le_rfl⟩ fun t ht => ?_
    have hts : t ≤ s := le_of_not_gt fun h => hnx z hz (exterior_anti e h.le ht)
    exact le_csSup (bddAbove_exterior (hnx w hw)) (subset_exterior hpre
      (hsub.trans (compl_subset_compl.2 (N21_3.trace_mono e hts))) hz ht hw)
  have hloss : ∀ z ∈ V, e.loss z = e.loss z₀ := fun z hz =>
    le_antisymm (hle z hz _ hz₀V) (hle _ hz₀V z hz)
  have hSs : e.loss z₀ ≤ s := loss_le hg.1 (hne _ hz₀V) (hnx _ hz₀V)
  refine ⟨hV0, exists_diskMap (hull_trace hg le_rfl) hcomp ?_, e.loss z₀, hSs, hloss,
    fun t ht z hz => ?_, ?_⟩
  · rw [← (ray_trace hg le_rfl).2.1]; exact hd
  · exact N24_3Fin.mem_ext_of_lt hg le_rfl (hsub hz) (hnx z hz) (by rwa [hloss z hz])
  set S := e.loss z₀
  have hVS : ∀ z ∈ V, z ∉ e.exterior S := fun z hz => by
    have h := N24_3Fin.notMem_loss hg le_rfl (hsub hz) (hnx z hz)
    rwa [hloss z hz, ← (ray_trace hg hSs).2.1] at h
  have hsS : e.outside s ⊆ e.outside S := compl_subset_compl.2 (N21_3.trace_mono e hSs)
  refine ⟨⟨z₀, hsS hz₀, Subset.antisymm
    (hpre.subset_connectedComponentIn hz₀V (hsub.trans hsS)) ?_⟩, disjoint_left.2 hVS⟩
  set W := connectedComponentIn (e.outside S) z₀
  have hWp : IsPreconnected W := isPreconnected_connectedComponentIn
  have hWs : W ⊆ e.outside S := connectedComponentIn_subset _ _
  have hz₀W : z₀ ∈ W := mem_connectedComponentIn (hsS hz₀)
  have hWo : IsOpen W :=
    (hull_trace hg hSs).comp.isClosed.isOpen_compl.connectedComponentIn
  have hWx : ∀ w ∈ W, w ∉ e.exterior S := fun w hw h =>
    hVS _ hz₀V (subset_exterior hWp hWs hw h hz₀W)
  rw [hVe]
  refine hWp.subset_connectedComponentIn hz₀W fun w hw hws => ?_
  rcases hws with rfl | ⟨u, hu, rfl⟩
  · exact hWs hw (mem_insert _ _)
  · rcases le_or_gt u S with h | h
    · exact hWs hw (mem_insert_of_mem _ ⟨u, h, rfl⟩)
    · obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 (eta_mem_closure_exterior hg h.le hu) W hWo hw
      exact hWx x hx hx'

end IGBlueprint.PrintedIV.Cutoff
