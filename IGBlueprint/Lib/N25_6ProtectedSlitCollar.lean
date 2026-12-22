import IGBlueprint.Lib.N25_6SlitTubeAssembly
import IGBlueprint.Lib.N25_6ReciprocalTail

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- The compact auxiliary connector in the slit-component construction
can be avoided by a smaller genuine endpoint collar. Since the open
half-collar meets the actual crossing, the whole half-collar belongs
to the same simply connected component. -/
theorem protected_slit_collar {A B S U : Set ℂ} {γ : ℝ→ℂ} {J P : ℂ→ℂ}
    {r : ℝ} (hr : 0<r) {t : ℝ} (ht : t∈Icc 0 1)
    (hJs : J 0=γ t) (hJ : ContinuousOn J (ball 0 r))
    (hJm : MapsTo J (ball 0 r∩H) (A∪B)ᶜ)
    (hS : IsClosed S) (hdis : Disjoint S (γ '' Icc 0 1))
    (hU : ∀ V : Set ℂ,IsPreconnected V→V⊆(A∪B∪S)ᶜ→
      (V∩(γ '' Ioo (0:ℝ) 1)).Nonempty→V⊆U)
    (hP : Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] t) (𝓝 0))
    (hPH : ∀ u∈Ioo 0 1,P (γ u)∈H)
    (hJP : ∀ u∈Ioo 0 1,J (P (γ u))=γ u) :
    ∃ δ>0,δ≤r∧MapsTo J (ball 0 δ∩H) U := by
  have hn : J 0∉S := fun h=>Set.disjoint_left.1 hdis h ⟨t,ht,hJs.symm⟩
  have hJc:=hJ.continuousAt (ball_mem_nhds (0:ℂ) hr)
  obtain ⟨d,hd,hdJ⟩:=Metric.eventually_nhds_iff.1
    (hJc.eventually (hS.isOpen_compl.mem_nhds hn))
  let δ:=min r d/2
  have hδ : 0<δ:=half_pos (lt_min hr hd)
  have hδr : δ≤r:=by dsimp [δ];linarith [min_le_left r d]
  have hδd : δ≤d:=by dsimp [δ];linarith [min_le_right r d]
  let V:=J '' (ball (0:ℂ) δ∩H)
  have hVconn : IsPreconnected V :=
    ((convex_ball (0:ℂ) δ).inter convex_H).isPreconnected.image J
      (hJ.mono (inter_subset_left.trans (ball_subset_ball hδr)))
  have hVsub : V⊆(A∪B∪S)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ h
    rcases h with h|h
    · exact hJm ⟨ball_subset_ball hδr hz.1,hz.2⟩ h
    · exact hdJ (ball_subset_ball hδd hz.1) h
  haveI : (𝓝[Ioo (0:ℝ) 1] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one];exact ht)
  have hev := hP.eventually (ball_mem_nhds (0:ℂ) hδ)
  obtain ⟨u,hu,hui⟩:=(hev.and self_mem_nhdsWithin).exists
  have hMeet : (V∩(γ '' Ioo (0:ℝ) 1)).Nonempty :=
    ⟨γ u,⟨P (γ u),⟨hu,hPH u hui⟩,hJP u hui⟩,⟨u,hui,rfl⟩⟩
  exact ⟨δ,hδ,hδr,fun z hz=>hU V hVconn hVsub hMeet ⟨z,hz,rfl⟩⟩

end IGBlueprint.Lib.N25_6
