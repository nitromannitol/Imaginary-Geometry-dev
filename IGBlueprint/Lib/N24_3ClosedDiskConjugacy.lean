import IGBlueprint.Lib.N24_3ActualOldConjugacy
import IGBlueprint.Lib.N24_3ImageRadialODE

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A continuous extension of a disk-valued map is closed-disk
valued as well, by the actual interior access limits. -/
theorem mapsTo_closedDisk {A : ℂ→ℂ} (hAc : ContinuousOn A (closure D))
    (hAD : MapsTo A D D) : MapsTo A (closure D) (closure D) := by
  intro z hz
  letI := mem_closure_iff_nhdsWithin_neBot.1 hz
  exact isClosed_closure.mem_of_tendsto ((hAc z hz).mono subset_closure).tendsto
    (eventually_mem_nhdsWithin.mono fun v hv=>subset_closure (hAD hv))

/-- The true forward and reverse closed reciprocal transitions are
inverse even at multiple physical prime-end visits. The identity is
continued from the whole open disk. -/
theorem closed_disk_inverse {A B : ℂ→ℂ}
    (hAc : ContinuousOn A (closure D)) (hBc : ContinuousOn B (closure D))
    (hAD : MapsTo A D D) (hBD : MapsTo B D D)
    (hBA : LeftInvOn B A D) (hAB : LeftInvOn A B D) :
    BijOn A (closure D) (closure D) ∧ BijOn B (closure D) (closure D) ∧
      InvOn A B (closure D) (closure D) := by
  have hAm := mapsTo_closedDisk hAc hAD
  have hBm := mapsTo_closedDisk hBc hBD
  have hBA' : LeftInvOn B A (closure D) :=
    (show EqOn (B∘A) id D from hBA).of_subset_closure
      (hBc.comp hAc hAm) continuous_id.continuousOn subset_closure Subset.rfl
  have hAB' : LeftInvOn A B (closure D) :=
    (show EqOn (A∘B) id D from hAB).of_subset_closure
      (hAc.comp hBc hBm) continuous_id.continuousOn subset_closure Subset.rfl
  exact ⟨⟨hAm,hBA'.injOn,fun z hz=>⟨B z,hBm hz,hAB' hz⟩⟩,
    ⟨hBm,hAB'.injOn,fun z hz=>⟨A z,hAm hz,hBA' hz⟩⟩,hAB',hBA'⟩

/-- The filled relative radial hull is preserved by the genuine
closed disk homeomorphism, including the distinction of the
component containing the marked centre. -/
theorem closed_disk_component_conjugacy {A B : ℂ→ℂ}
    (hAc : ContinuousOn A (closure D)) (hBc : ContinuousOn B (closure D))
    (hAD : BijOn A D D) (hBD : BijOn B D D)
    (hAB : InvOn A B (closure D) (closure D))
    (hA0 : A 0=0) (hB0 : B 0=0)
    {K : Set ℂ} (hK : K⊆closure D) (h0 : (0:ℂ)∈D\K) :
    A '' connectedComponentIn (D\K) 0=connectedComponentIn (D\(A '' K)) 0 := by
  have hAm := mapsTo_closedDisk hAc hAD.mapsTo
  have hAi := hAB.2.injOn
  have hEq : A '' (D\K)=D\(A '' K) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hAD.mapsTo hw.1,?_⟩
      rintro ⟨v,hv,he⟩
      exact hw.2 ((hAi (hK hv) (subset_closure hw.1) he) ▸ hv)
    · intro hz
      obtain ⟨w,hw,he⟩ := hAD.surjOn hz.1
      exact ⟨w,⟨hw,fun hh=>hz.2 ⟨w,hh,he⟩⟩,he⟩
  have hBmaps : MapsTo B (D\(A '' K)) (D\K) := by
    intro z hz
    rw [←hEq] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [hAB.2 (subset_closure hw.1)]
    exact hw
  have h0' : (0:ℂ)∈D\(A '' K) := by rw [←hEq,←hA0];exact mem_image_of_mem _ h0
  have hsub : A '' connectedComponentIn (D\K) 0⊆connectedComponentIn (D\(A '' K)) 0 := by
    have h := (hAc.mono (sdiff_subset.trans subset_closure)).image_connectedComponentIn_subset h0
    rw [hA0] at h
    refine h.trans (connectedComponentIn_mono 0 ?_)
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hAD.mapsTo hx.1,?_⟩
    rintro ⟨k,hk,he⟩
    exact hx.2 ((hAi (hK hk) (subset_closure hx.1) he) ▸ hk)
  apply Subset.antisymm hsub
  intro z hz
  have hz' := connectedComponentIn_subset _ _ hz
  have hBsub := (hBc.mono (sdiff_subset.trans subset_closure)).image_connectedComponentIn_subset h0'
  have hBmem := hBsub (mem_image_of_mem B hz)
  rw [hB0] at hBmem
  have hBset : B '' (D\(A '' K))⊆D\K := hBmaps.image_subset
  refine ⟨B z,connectedComponentIn_mono _ hBset hBmem,?_⟩
  exact hAB.1 (subset_closure hz'.1)

end IGBlueprint.Lib.N24_3
