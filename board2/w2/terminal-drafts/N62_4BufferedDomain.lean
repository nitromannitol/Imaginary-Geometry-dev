import InteractingSLE.Foundations.Complex.Kernel
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
noncomputable section
open Set Metric Topology Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE

/-- A compact connected full symmetric piece in an open neighborhood
admits a simply connected symmetric open buffer inside that neighborhood. -/
theorem exists_buffered_domain {K O : Set ℂ} (hk : IsCompact K)
    (hc : IsPreconnected K) (h0 : 0∈K) (hfull : IsPreconnected Kᶜ)
    (hs : MapsTo conj K K) (ho : IsOpen O) (hKO : K⊆O) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ IsSimplyConnected U ∧ U≠univ ∧
      K⊆U ∧ U⊆O ∧ MapsTo conj U U := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp
    (hk.cthickening (r:=1)).isBounded
  let R := max r 1
  have hR : 0≤R := le_trans zero_le_one (le_max_right _ _)
  have hKR : cthickening 1 K⊆closedBall 0 R :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  let p : ℂ := ((R+1:ℝ):ℂ)
  have hp : R<‖p‖ := by
    rw [show p=((R+1:ℝ):ℂ) from rfl,norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hpK : p∈Kᶜ := by
    intro h
    exact hp.not_ge (mem_closedBall_zero_iff.mp (hKR (self_subset_cthickening K h)))
  let I := {δ : ℝ // 0<δ ∧ δ≤1}
  haveI : Nonempty I := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  let C (δ : I) := connectedComponentIn (cthickening δ.1 K)ᶜ p
  have hCo (δ : I) : IsOpen (C δ) := isClosed_cthickening.isOpen_compl.connectedComponentIn
  have hdir : Directed (·⊆·) C := by
    intro a b
    let c : I := ⟨min a.1 b.1,lt_min a.2.1 b.2.1,(min_le_left _ _).trans a.2.2⟩
    exact ⟨c,connectedComponentIn_mono p (compl_subset_compl.mpr (cthickening_mono (min_le_left _ _) K)),
      connectedComponentIn_mono p (compl_subset_compl.mpr (cthickening_mono (min_le_right _ _) K))⟩
  have hpc : IsPathConnected Kᶜ := hk.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp
    ⟨⟨p,hpK⟩,hfull⟩
  have hcover : closedBall (0:ℂ) R \ O ⊆ ⋃ δ,C δ := by
    intro x hx
    have hxK : x∈Kᶜ := fun h=>hx.2 (hKO h)
    obtain ⟨γ,hγ⟩ := hpc.joinedIn p hpK x hxK
    have hγc : IsCompact (range γ) := isCompact_range γ.continuous
    have hdisj : K⊆(range γ)ᶜ := by
      intro z hz hzr
      obtain ⟨t,rfl⟩ := hzr
      exact hγ t hz
    obtain ⟨δ,hδ,hδK⟩ := hk.exists_cthickening_subset_open hγc.isClosed.isOpen_compl hdisj
    let a : I := ⟨min δ 1,lt_min hδ zero_lt_one,min_le_right _ _⟩
    have hγa : range γ⊆(cthickening a.1 K)ᶜ := by
      intro z hz hzK
      exact hδK (cthickening_mono (min_le_left _ _) K hzK) hz
    have hcγ : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hpa : p∈range γ := ⟨0,γ.source⟩
    have hxa : x∈range γ := ⟨1,γ.target⟩
    exact mem_iUnion.mpr ⟨a,hcγ.subset_connectedComponentIn hpa hγa hxa⟩
  obtain ⟨δ,hδ⟩ := ((isCompact_closedBall (x:=(0:ℂ)) (r:=R)).diff ho).elim_directed_cover C hCo hcover hdir
  let V := connectedComponentIn (thickening δ.1 K) 0
  have hKV : K⊆V := hc.subset_connectedComponentIn h0 (self_subset_thickening δ.2.1 K)
  have hVo : IsOpen V := isOpen_thickening.connectedComponentIn
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hV0 : 0∈V := hKV h0
  have hVR : V⊆closedBall 0 R := (connectedComponentIn_subset _ _).trans
    ((thickening_subset_cthickening_of_le δ.2.2 K).trans hKR)
  let U := fillHoles V
  have hUo := isOpen_fillHoles hVo hVR hR
  have hUc : IsConnected U := ⟨⟨0,subset_fillHoles V hV0⟩,isPreconnected_fillHoles hVo hVc hV0⟩
  have hUsc := isSimplyConnected_fillHoles hVo hVc hV0 hVR hR
  have hUR := fillHoles_subset_closedBall hVR
  have hUp : Uᶜ=connectedComponentIn Vᶜ p := compl_fillHoles_eq hVR hR
  have hUO : U⊆O := by
    intro x hx
    by_contra hxO
    have hxC := hδ ⟨hUR hx,hxO⟩
    have hCV : C δ⊆connectedComponentIn Vᶜ p := connectedComponentIn_mono p
      (compl_subset_compl.mpr ((connectedComponentIn_subset _ _).trans (thickening_subset_cthickening _ _)))
    exact (hUp.symm ▸ hCV hxC) hx
  have hVsym : MapsTo conj V V := by
    have ht : MapsTo conj (thickening δ.1 K) (thickening δ.1 K) := by
      intro z hz
      obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hz
      exact mem_thickening_iff.mpr ⟨conj y,hs hy,by rwa [dist_conj_conj]⟩
    have him : conj '' thickening δ.1 K=thickening δ.1 K := by
      apply (mapsTo_iff_image_subset.mp ht).antisymm
      intro z hz
      exact ⟨conj z,ht hz,conj_conj z⟩
    have h := continuous_conj.continuousOn.mapsTo_connectedComponentIn (self_subset_thickening δ.2.1 K h0)
    simpa [him,V] using h
  have hsymC : MapsTo conj Vᶜ Vᶜ := by
    intro z hz hz'
    exact hz (by simpa using hVsym hz')
  have hpcV : p∈Vᶜ := fun h=>hp.not_ge (mem_closedBall_zero_iff.mp (hVR h))
  have himC : conj '' Vᶜ=Vᶜ := by
    apply (mapsTo_iff_image_subset.mp hsymC).antisymm
    intro z hz
    exact ⟨conj z,hsymC hz,conj_conj z⟩
  have hsymUcompl : MapsTo conj Uᶜ Uᶜ := by
    rw [hUp]
    have h := continuous_conj.continuousOn.mapsTo_connectedComponentIn hpcV
    simpa [himC,p] using h
  have hUne : U≠univ := by
    intro h
    have hpU : p∈U := by rw [h]; exact mem_univ p
    exact hp.not_ge (mem_closedBall_zero_iff.mp (hUR hpU))
  refine ⟨U,hUo,hUc,hUsc,hUne,hKV.trans (subset_fillHoles V),hUO,?_⟩
  intro z hz
  by_contra hzc
  exact (by simpa using hsymUcompl hzc : z∈Uᶜ) hz

end IGBlueprint.Lib.N62_4
