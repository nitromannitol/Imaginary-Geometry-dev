import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N22_1SeamCutoffs

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The middle cap admits a plane neighborhood avoiding the two target
singularities, whose upper half remains inside the outer cap. The
buffer uses the actual crosscut rather than the radius of a round cap. -/
theorem tube_buffer {o : Opening} {N : Nest} (ho : o.usable N) :
    ∃ r>0, thickening r (closure (points N.middle.inside)) ∩ H ⊆ points N.outer.inside ∧
      o.z ∉ thickening r (closure (points N.middle.inside)) ∧
      star o.z ∉ thickening r (closure (points N.middle.inside)) := by
  have hN := ho.2.1
  let K := closure (points N.middle.inside)
  let E := pt ⁻¹' N.outer.edge.trace
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.2.1
  have hEc : IsClosed E := (N4_1.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  have hKouter : K ⊆ closure (points N.outer.inside) :=
    closure_mono (N4_1.points_subset_of_onSphere hN.2.2.2.2.2.2.1)
  have htarget : o.z ∉ K := fun hz=>ho.2.2 (hKouter hz)
  have htargetPos : 0<o.z.im := by linarith [ho.1.2.1,ho.1.2.2.1]
  have hKupper : K⊆{z : ℂ | 0≤z.im} := closure_minimal
    (fun z hz=>(show 0<z.im from N4_1.inside_le_hWin hN.2.1 hz).le)
    (isClosed_le continuous_const Complex.continuous_im)
  have hconj : star o.z ∉ K := by
    intro hz
    have him := hKupper hz
    change 0≤(star o.z).im at him
    simp at him
    linarith
  have hKE : K⊆Eᶜ := by
    intro y hy he
    have hp : pt y∈closure (onSphere N.middle.inside) :=
      map_mem_closure (f:=pt) OnePoint.continuous_coe hy (mapsTo_image _ _)
    exact Set.disjoint_left.1 hN.2.2.2.2.2.2.2 hp he
  let W : Set ℂ := (E ∪ ({o.z,star o.z} : Set ℂ))ᶜ
  have hWo : IsOpen W := (hEc.union ((Set.finite_insert.mpr (Set.finite_singleton _)).isClosed)).isOpen_compl
  have hKW : K⊆W := by
    intro y hy h
    rcases h with he|ht
    · exact hKE hy he
    · rcases ht with h|h
      · exact htarget (h ▸ hy)
      · exact hconj (h ▸ hy)
  obtain ⟨r,hr,hrW⟩ := hK.exists_thickening_subset_open hWo hKW
  refine ⟨r,hr,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hzy⟩ := mem_thickening_iff.1 hz.1
    obtain ⟨w,hw,hyw⟩ := Metric.mem_closure_iff.1 hy r hr
    let B := ball y r ∩ H
    have hwB : w∈B := ⟨by simpa only [mem_ball,dist_comm] using hyw,
      N4_1.inside_le_hWin hN.2.1 hw⟩
    have hzB : z∈B := ⟨hzy,hz.2⟩
    have hBpre : IsPreconnected (pt '' B) :=
      ((convex_ball y r).inter InteractingSLE.convex_H).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn
    have hBsub : pt '' B ⊆ half \ N.outer.edge.trace := by
      rintro v ⟨u,hu,rfl⟩
      have hu' : u∈thickening r K := mem_thickening_iff.2 ⟨y,hy,hu.1⟩
      refine ⟨⟨u,hu.2,rfl⟩,fun he=>?_⟩
      exact hrW hu' (Or.inl he)
    have hwout : pt w∈onSphere N.outer.inside :=
      hN.2.2.2.2.2.2.1 ⟨w,hw,rfl⟩
    obtain ⟨a,ha,hA⟩ := hN.2.2.1.2.2.2.2.2.1
    rw [hA] at hwout
    have hBin : pt '' B ⊆ onSphere N.outer.inside := by
      rw [hA,connectedComponentIn_eq hwout]
      exact hBpre.subset_connectedComponentIn ⟨w,hwB,rfl⟩ hBsub
    obtain ⟨u,hu,he⟩ := hBin ⟨z,hzB,rfl⟩
    exact OnePoint.coe_injective he ▸ hu
  · intro hz
    exact hrW hz (Or.inr (Or.inl rfl))
  · intro hz
    exact hrW hz (Or.inr (Or.inr rfl))

/-- A smooth cutoff plateau on the actual observation cap, with its
upper-half support lying strictly inside the surrounding tube and
support separated from both target singularities. -/
theorem exists_tube_cutoff {o : Opening} {N : Nest} (ho : o.usable N) :
    ∃ χ : ℂ→ℝ,smooth χ ∧ HasCompactSupport χ ∧
      (∀ z∈closure (points N.middle.inside),χ z=1) ∧
      tsupport χ ∩ H ⊆ points N.outer.inside ∧
      o.z∉tsupport χ ∧ star o.z∉tsupport χ := by
  obtain ⟨r,hr,hcap,ht,htc⟩ := tube_buffer ho
  let K := closure (points N.middle.inside)
  let W : Window := ⟨thickening r K,isOpen_thickening⟩
  obtain ⟨χ,hχ,hOne,hSupp⟩ :=
    N22_1.exists_supported_seam_plateau (N4_1.isCompact_closure_cap ho.2.1.2.1)
      (L:=K) (U:=W) subset_rfl (show 0<r/2 by linarith)
      (show r/2<r by linarith) (show thickening r K ⊆ points W from subset_rfl)
  refine ⟨χ,hχ.1,hχ.2.1,?_,?_,fun h=>ht (hSupp h),fun h=>htc (hSupp h)⟩
  · intro z hz
    exact hOne (self_subset_thickening (show 0<r/2 by linarith) K hz)
  · intro z hz
    exact hcap ⟨hSupp hz.1,hz.2⟩

end IGBlueprint.Lib.N25_6
