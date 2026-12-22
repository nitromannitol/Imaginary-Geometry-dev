import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import InteractingSLE.Foundations.Topology.SimplyConnected

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
namespace IGBlueprint.Lib.N25_6
open InteractingSLE

/-- A compact simple crosscut between two different boundary components
can be kept intact while joining the two closed obstacles by an auxiliary
compact connected set. The resulting actual component is simply connected.
The auxiliary set is disjoint from the whole closed crosscut, so local
collars at both endpoints survive. -/
theorem exists_slit_tube_component {A B : Set ℂ} (hAc : IsClosed A) (hBc : IsClosed B)
    (hA : IsConnected A) (hB : IsConnected B) (hunb : ¬ IsBounded A ∨ ¬ IsBounded B)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1))
    (hγ0 : γ 0∈A) (hγ1 : γ 1∈B)
    (hγint : γ '' Ioo (0:ℝ) 1⊆(A∪B)ᶜ)
    (hAn : (A\γ '' Icc (0:ℝ) 1).Nonempty)
    (hBn : (B\γ '' Icc (0:ℝ) 1).Nonempty) :
    ∃ S U : Set ℂ,IsCompact S∧IsConnected S∧Disjoint S (γ '' Icc 0 1)∧
      (S∩A).Nonempty∧(S∩B).Nonempty∧
      U=connectedComponentIn (A∪B∪S)ᶜ (γ (1/2))∧
      IsOpen U∧IsConnected U∧IsSimplyConnected U∧γ '' Ioo (0:ℝ) 1⊆U∧
      ∀ V : Set ℂ,IsPreconnected V→V⊆(A∪B∪S)ᶜ→
        (V∩(γ '' Ioo (0:ℝ) 1)).Nonempty→V⊆U := by
  let K := γ '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγc
  have hKconn : IsConnected Kᶜ :=
    YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hγc hγi
  obtain ⟨a,haA,haK⟩ := hAn
  obtain ⟨b,hbB,hbK⟩ := hBn
  have hpath : IsPathConnected Kᶜ := (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 hKconn
  let h := hpath.joinedIn a haK b hbK
  let S := range h.somePath
  have hSc : IsCompact S := isCompact_range h.somePath.continuous
  have hSconn : IsConnected S := isConnected_range h.somePath.continuous
  have hSK : Disjoint S K := Set.disjoint_left.2 fun z ⟨t,he⟩ hz=>
    (h.somePath_mem t) (he.symm ▸ hz)
  have haS : a∈S := ⟨0,h.somePath.source⟩
  have hbS : b∈S := ⟨1,h.somePath.target⟩
  let F := A∪B∪S
  have hFc : IsClosed F := (hAc.union hBc).union hSc.isClosed
  have hFconn : IsConnected F := by
    rw [show F=(A∪S)∪B from union_right_comm A B S]
    exact IsConnected.union ⟨b,Or.inr hbS,hbB⟩ (IsConnected.union ⟨a,haA,haS⟩ hA hSconn) hB
  have hFunb : ¬ IsBounded F := by
    intro h
    exact hunb.elim (fun hn=>hn (h.subset (subset_union_left.trans subset_union_left)))
      (fun hn=>hn (h.subset (subset_union_right.trans subset_union_left)))
  have hγF : γ '' Ioo (0:ℝ) 1⊆Fᶜ := by
    intro z hz
    exact fun h=>h.elim (hγint hz) (fun hs=>Set.disjoint_left.1 hSK hs (image_mono Ioo_subset_Icc_self hz))
  have hγmid : γ (1/2)∈Fᶜ := hγF ⟨1/2,by norm_num,rfl⟩
  let U := connectedComponentIn Fᶜ (γ (1/2))
  have hUo : IsOpen U := hFc.isOpen_compl.connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hγmid
  have hγU : γ '' Ioo (0:ℝ) 1⊆U :=
    (isPreconnected_Ioo.image _ (hγc.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
      ⟨1/2,by norm_num,rfl⟩ hγF
  have hUcomp : IsPreconnected Uᶜ :=
    InteractingSLE.isPreconnected_compl_connectedComponentIn hFc hFconn _
  have hFsub : F⊆Uᶜ := fun z hzF hzU=>connectedComponentIn_subset _ _ hzU hzF
  have hUsc : IsSimplyConnected U := by
    apply isSimplyConnected_of_forall_not_isBounded hUo hUc
    intro z hz
    have he : connectedComponentIn Uᶜ z=Uᶜ :=
      (connectedComponentIn_subset _ _).antisymm (hUcomp.subset_connectedComponentIn hz subset_rfl)
    rw [he]
    exact fun h=>hFunb (h.subset hFsub)
  refine ⟨S,U,hSc,hSconn,hSK,⟨a,haS,haA⟩,⟨b,hbS,hbB⟩,rfl,hUo,hUc,hUsc,hγU,?_⟩
  intro V hVp hVF hMeet
  obtain ⟨z,hzV,hzγ⟩ := hMeet
  have hzU := hγU hzγ
  rw [show U=connectedComponentIn Fᶜ z from connectedComponentIn_eq hzU]
  exact hVp.subset_connectedComponentIn hzV hVF

end IGBlueprint.Lib.N25_6
