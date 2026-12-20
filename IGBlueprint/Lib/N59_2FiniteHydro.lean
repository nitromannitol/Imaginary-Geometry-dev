import IGBlueprint.HydroCuts
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N59_2HullArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N59_2
open IGBlueprint InteractingSLE

theorem finite_halfCut_properties {A : Curve} (h0 : ∃ x : ℝ, A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    Continuous A.halfCut.η ∧ (A.halfCut.η 0).im=0 ∧
      ∀ t : ℝ≥0, 0≤(A.halfCut.η t).im := by
  have hall (t : ℝ) : A.run t∈closure half\{pole} := by
    rw [N17_2Window.run_eq]
    let s := projIcc 0 1 zero_le_one t
    have hs : A.run (s:ℝ)=A.rep s := by simp [Curve.run,s.property]
    rw [←hs]
    exact hA ⟨s,s.property,rfl⟩
  have hfin (t : ℝ) : A.run t≠pole := fun he => (hall t).2 (by simp [he])
  have hc : Continuous A.halfCut.η := by
    apply continuous_iff_continuousAt.2
    intro t
    exact ((N4_5.continuousAt_value (hfin t)).comp
      (N17_2Window.continuous_run A).continuousAt).comp continuous_subtype_val.continuousAt
  have h0' : (A.halfCut.η 0).im=0 := by
    obtain ⟨x,hx⟩ := h0
    change (value A.start).im=0
    rw [hx]
    exact Complex.ofReal_im x
  have him (t : ℝ≥0) : 0≤(A.halfCut.η t).im := by
    have he : pt (A.halfCut.η t)=A.run t := N4_5.pt_value' (hfin t)
    have hmem : pt (A.halfCut.η t)∈closure half := by rw [he]; exact (hall t).1
    exact N1_1.mem_closure_half hmem
  exact ⟨hc,h0',him⟩

/-- Every finite half-plane history has the actual selected hydro map.
The existence depends only on the compact prefix. -/
theorem finite_halfCut_hydro {A : Curve} (h0 : ∃ x : ℝ, A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart := by
  obtain ⟨hc,h0',him⟩ := finite_halfCut_properties h0 hA
  obtain ⟨hK,f,hf⟩ := HydroTrack.exists_isHydro_track hc (t:=1) him h0'
  exact Classical.epsilon_spec (p:=fun p : ℝ≥0×SphereMap => A.halfCut.hydro 1 p.1 p.2)
    ⟨⟨_,f⟩,hf⟩


theorem finite_halfCut_exterior {A : Curve} (h0 : ∃ x : ℝ, A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    A.halfCut.exterior 1=H\fillH (A.halfCut.track 1) := by
  exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (finite_halfCut_properties h0 hA).1 1)

theorem finite_halfCut_mapOut {A : Curve} (h0 : ∃ x : ℝ, A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    IsMapOut (fillH (A.halfCut.track 1)) (A.halfCut.g 1) := by
  obtain ⟨hc,h0',him⟩ := finite_halfCut_properties h0 hA
  have hK := Hydro.isHPHull_fillH_track (t:=1) hc.continuousOn h0'.le
  obtain ⟨g,hg⟩ := hK.exists_isMapOut
  have hh := finite_halfCut_hydro h0 hA
  change Hydro.IsHydro (A.halfCut.exterior 1) (A.halfCut.cap 1) A.hydroChart at hh
  rw [finite_halfCut_exterior h0 hA] at hh
  have he : EqOn (A.halfCut.g 1) g (H\fillH (A.halfCut.track 1)) :=
    fun z hz => N29_3M.localCoord_inverseOn_eq_of_isMapOut hK hh hg hz
  refine ⟨⟨hg.1.1.congr he,?_⟩,?_⟩
  · refine ⟨fun z hz => he hz ▸ hg.1.2.mapsTo hz,?_,?_⟩
    · intro z hz y hy hzy
      exact hg.1.2.injOn hz hy (by simpa only [←he hz,←he hy] using hzy)
    · intro z hz
      obtain ⟨y,hy,hyg⟩ := hg.1.2.surjOn hz
      exact ⟨y,hy,(he hy).trans hyg⟩
  · refine hg.2.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (H\fillH (A.halfCut.track 1)))] with z hz
    rw [he hz]

theorem finite_halfCut_arg {A : Curve} (h0 : ∃ x : ℝ, A.start=realPt x)
    (hA : A.trace⊆closure half\{pole}) :
    Lift (A.halfCut.exterior 1) (A.halfCut.g 1) (A.halfCut.argDeriv 1) ∧
      Tendsto (A.halfCut.argDeriv 1) (cocompact ℂ ⊓ 𝓟 (A.halfCut.exterior 1)) (𝓝 0) := by
  obtain ⟨hc,h0',him⟩ := finite_halfCut_properties h0 hA
  have hK := Hydro.isHPHull_fillH_track (t:=1) hc.continuousOn h0'.le
  have hg := finite_halfCut_mapOut h0 hA
  obtain ⟨a,ha,hlim⟩ := hull_argument_exists hK hg
  change Lift (H\fillH (A.halfCut.track 1)) (A.halfCut.g 1) a at ha
  change Tendsto a (cocompact ℂ ⊓ 𝓟 (H\fillH (A.halfCut.track 1))) (𝓝 0) at hlim
  rw [←finite_halfCut_exterior h0 hA] at ha hlim
  exact Classical.epsilon_spec (p:=fun α => Lift (A.halfCut.exterior 1) (A.halfCut.g 1) α ∧
    Tendsto α (cocompact ℂ ⊓ 𝓟 (A.halfCut.exterior 1)) (𝓝 0)) ⟨a,ha,hlim⟩

end IGBlueprint.Lib.N59_2
