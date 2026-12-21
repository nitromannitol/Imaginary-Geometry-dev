import IGBlueprint.Lib.N4_1LaunchFilledCap
import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.N4_1RelativeImage
import IGBlueprint.Lib.N4_1Mean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- The original-coordinate outer and middle caps retain their compact
upper-half-plane buffer under the actual launch embedding. -/
theorem launch_coordinate_buffers {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    let f := localCoord A.embed
    let O := f '' points N.outer.inside
    let U := f '' points N.middle.inside
    let K := closure (points N.outer.inside)
    IsConformalBijection f (points N.outer.inside) O ∧ IsOpen O ∧ IsOpen U ∧ U⊆O ∧ O⊆H ∧
      IsCompact (closure U) ∧ closure U∩H⊆O ∧
      (∀ x : ℝ, (x:ℂ)∈closure U → ∃ r>0, ball (x:ℂ) r∩H⊆O) ∧
      closure U=f '' closure (points N.middle.inside) ∧ closure O=f '' K ∧
      (∀ z∈K, z.im=0 → (f z).im=0) ∧ MapsTo f K Hbar := by
  intro f O U K
  obtain ⟨hc,hi⟩ := launch_closed_outer_coordinate hA
  have hK : IsCompact K := isCompact_closure_cap hN.2.2.1
  have hMid : points N.middle.inside⊆points N.outer.inside := middle_subset_outer hN
  have hCsub := closure_mono hMid
  have hC : IsCompact (closure (points N.middle.inside)) := isCompact_closure_cap hN.2.1
  have hd : DifferentiableOn ℂ f (points N.outer.inside) := hA.2.2.2.2.2.2.1
  have hi₀ : InjOn f (points N.outer.inside) := hi.mono subset_closure
  have hFH : MapsTo f (points N.outer.inside) H := fun z hz => (embed_pt hA hz).2
  have hFHB : MapsTo f K Hbar := by
    rw [←InteractingSLE.closure_H]
    exact hFH.closure_of_continuousOn hc
  have hreal (z : ℂ) (hz : z∈K) (hzi : z.im=0) : (f z).im=0 := by
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzi])
    have hflat := cap_real_mem_flat_of_closure hN.2.2.1 (he ▸ hz)
    rw [he]
    change (localCoord A.embed (z.re:ℂ)).im=0
    rw [localCoord_real hA hflat,ofReal_im]
  have hBij : IsConformalBijection f (points N.outer.inside) O := ⟨hd,mapsTo_image _ _,hi₀,surjOn_image _ _⟩
  have hO : IsOpen O := QuantumZipper.CA.isOpen_image_of_injOn' N.outer.inside.isOpen hd hi₀
  have hU : IsOpen U := QuantumZipper.CA.isOpen_image_of_injOn' N.middle.inside.isOpen (hd.mono hMid) (hi₀.mono hMid)
  have hclU : closure U=f '' closure (points N.middle.inside) :=
    (closure_minimal (image_mono subset_closure) (hC.image_of_continuousOn (hc.mono hCsub)).isClosed).antisymm
      (hc.mono hCsub).image_closure
  have hclO : closure O=f '' K := (closure_minimal (image_mono subset_closure)
    (hK.image_of_continuousOn hc).isClosed).antisymm hc.image_closure
  have hphys : closure (points N.middle.inside)∩H⊆points N.outer.inside := by
    intro z hz
    have h1 : pt z∈closure (onSphere N.middle.inside) :=
      map_mem_closure (f:=pt) OnePoint.continuous_coe hz.1 (mapsTo_image _ _)
    have h2 : pt z∈closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 h1
    rw [closure_eq_self_union_frontier,frontier_of_valid hN.2.2.1] at h2
    rcases h2 with ⟨w,hw,hew⟩|he|⟨r,hr,her⟩
    · exact OnePoint.coe_injective hew ▸ hw
    · exact absurd he (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 h1)
    · have he := OnePoint.coe_injective her
      have him : 0<z.im := hz.2
      rw [←he,ofReal_im] at him
      exact (lt_irrefl _ him).elim
  have hMidHB : closure (points N.middle.inside)⊆Hbar := closure_minimal
    (fun z hz => QuantumZipper.H_subset_Hbar (inside_le_hWin hN.2.1 hz)) QuantumZipper.isClosed_Hbar
  have hclOU : closure U∩H⊆O := by
    rintro z ⟨hz,hzH⟩
    rw [hclU] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    have hvH : v∈H := by
      rcases (show 0≤v.im from hMidHB hv).eq_or_lt with he|he
      · have := hreal v (hCsub hv) he.symm
        exact (ne_of_gt (show 0<(f v).im from hzH) this).elim
      · exact he
    exact ⟨v,hphys ⟨hv,hvH⟩,rfl⟩
  refine ⟨hBij,hO,hU,image_mono hMid,hFH.image_subset,hclU.symm ▸ hC.image_of_continuousOn (hc.mono hCsub),hclOU,?_,hclU,hclO,hreal,hFHB⟩
  intro y hy
  rw [hclU] at hy
  obtain ⟨v,hv,hvy⟩ := hy
  have hv0 : v.im=0 := by
    rcases (show 0≤v.im from hMidHB hv).eq_or_lt with he|he
    · exact he.symm
    · have h := hFH (hphys ⟨hv,he⟩)
      rw [hvy] at h; exact (lt_irrefl _ (show 0<(y:ℂ).im from h)).elim
  have he : v=(v.re:ℂ) := Complex.ext rfl (by simp [hv0])
  obtain ⟨r,hr,hrsub,hfc,hfr,hfi⟩ := flatAt_launch hN hA v.re (he ▸ hv)
  let C' := ball (v.re:ℂ) r∩Hbar
  have hsub : ball (v.re:ℂ) r∩H⊆C' := fun z hz => ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  obtain ⟨ε,hε,hball⟩ := relative_image_halfball hfc hfi
    (fun z hz => hFH (hrsub ⟨hz.1.1,hz.2⟩)) (fun z hz => hfr z hz.1)
    (show (v.re:ℂ)∈Hbar by simp [Hbar]) hr subset_rfl (hd.mono hrsub)
  have hbase : f (v.re:ℂ)=y := by rw [←he,hvy]
  change ball (f (v.re:ℂ)) ε∩H⊆f '' C' at hball
  rw [hbase] at hball
  refine ⟨ε,hε,?_⟩
  intro z hz
  obtain ⟨w,hw,hew⟩ := hball hz
  have hwH : w∈H := by
    rcases (show 0≤w.im from hw.2).eq_or_lt with h0|h0
    · have h := hfr w hw.1 h0.symm
      change (f w).im=0 at h
      rw [hew] at h
      exact (ne_of_gt (show 0<z.im from hz.2) h).elim
    · exact h0
  exact ⟨w,hrsub ⟨hw.1,hwH⟩,hew⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_coordinate_buffers
