import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N30_1Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper SupercriticalConformalCovariance

/-- The entire finite closed upper half-plane is available to a compact
opening, including long tubes not contained in the round opening. -/
theorem opening_closed_specs (o : Opening) (hz : 0<o.z.im) :
    ContinuousOn o.f Hbar ∧ MapsTo o.f Hbar (closure D) ∧
    (∀ u∈Hbar,o.f u≠o.poleImage ∧ o.inv (o.f u)=u) ∧
    (∀ v∈closure D,v≠o.poleImage→
      ContinuousAt o.inv v ∧ o.inv v∈Hbar ∧ o.f (o.inv v)=v) := by
  have hden (u : ℂ) (hu : u∈Hbar) : u-star o.z≠0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    have hu' : 0≤u.im := hu
    linarith
  have hf : ContinuousOn o.f Hbar := by
    intro u hu
    unfold Opening.f
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) (hden u hu)).continuousWithinAt
  have hdisk : IsConformalBijection o.f (points hWin) (points dWin) :=
    N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
  have hdisk' : IsConformalBijection o.f H D := by
    rw [show points hWin=H from rfl,show points dWin=D from isOpen_ball.interior_eq] at hdisk
    exact hdisk
  have hLeft : ∀ u∈Hbar,o.f u≠o.poleImage ∧ o.inv (o.f u)=u := by
    intro u hu
    change 0≤u.im at hu
    rcases hu.eq_or_lt with he|hlt
    · have he' : u=(u.re:ℂ) := Complex.ext (by simp) (by simpa using he.symm)
      rw [he']
      exact N29_1.opening_inv_f_real o hz u.re
    · exact N28_3.opening_inv_f_inside o hz hlt
  have hmap : MapsTo o.f Hbar (closure D) := by
    rw [←CA.Car.closure_H_eq_Hbar]
    apply hdisk'.2.mapsTo.closure_of_continuousOn
    rwa [show closure H=Hbar from CA.Car.closure_H_eq_Hbar]
  have hinvD (v : ℂ) (hv : v∈D) : o.inv v∈H ∧ o.f (o.inv v)=v := by
    obtain ⟨u,hu,rfl⟩ := hdisk'.2.surjOn hv
    rw [(hLeft u (show 0≤u.im from (show 0<u.im from hu).le)).2]
    exact ⟨hu,rfl⟩
  refine ⟨hf,hmap,hLeft,?_⟩
  intro v hv hP
  have hi : ContinuousAt o.inv v := by
    unfold Opening.inv
    exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hP)
  have hvH : o.inv v∈Hbar := by
    rw [←CA.Car.closure_H_eq_Hbar]
    exact hi.continuousWithinAt.mem_closure hv (fun w hw=>(hinvD w hw).1)
  have hfd : ContinuousWithinAt (o.f ∘ o.inv) D v := by
    apply (hf (o.inv v) hvH).comp hi.continuousWithinAt
    exact fun w hw => (show 0<(o.inv w).im from (hinvD w hw).1).le
  have hEq : o.f (o.inv v)=v := by
    haveI : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hv
    have hid : Tendsto (o.f ∘ o.inv) (𝓝[D] v) (𝓝 v) :=
      (show Tendsto id (𝓝[D] v) (𝓝 v) from continuousWithinAt_id).congr'
        ((eventually_mem_nhdsWithin (s:=D) (a:=v)).mono fun w hw=>(hinvD w hw).2.symm)
    exact tendsto_nhds_unique hfd hid
  exact ⟨hi,hvH,hEq⟩

/-- Each finite closed cap lies in the closed half-plane. -/
theorem cap_closure_Hbar {C : Cap} (hC : C.valid) :
    closure (points C.inside)⊆Hbar := by
  rw [← CA.Car.closure_H_eq_Hbar]
  exact closure_mono (N4_1.inside_le_hWin hC)

/-- The image of a closed cap has an actual open relative neighborhood
in the closed disk at every point off its edge. -/
theorem opening_cap_local {C : Cap} (hC : C.valid) (o : Opening) (hz : 0<o.z.im)
    {v : ℂ} (hv : v∈o.f '' closure (points C.inside))
    (hE : v∉o.f '' (pt ⁻¹' C.edge.trace)) :
    ∃ O : Set ℂ,IsOpen O ∧ v∈O ∧ O∩closure D⊆o.f '' closure (points C.inside) := by
  obtain ⟨hf,hmap,hleft,hright⟩ := opening_closed_specs o hz
  obtain ⟨u,hu,rfl⟩ := hv
  have huH := cap_closure_Hbar hC hu
  have hne : o.f u≠o.poleImage := (hleft u huH).1
  have huE : pt u∉C.edge.trace := fun h=>hE ⟨u,h,rfl⟩
  have hloc : ∃ B : Set ℂ,IsOpen B ∧ u∈B ∧ B∩Hbar⊆closure (points C.inside) := by
    by_cases hi : u∈points C.inside
    · exact ⟨_,C.inside.isOpen,hi,inter_subset_left.trans subset_closure⟩
    · have hfr : pt u∈frontier (onSphere C.inside) := by
        rw [(N4_1.isOpen_onSphere C.inside).frontier_eq,onSphere,N30_1Chart.closure_pt_image (N4_1.isCompact_closure_cap hC)]
        exact ⟨⟨u,hu,rfl⟩,fun ⟨w,hw,he⟩=>hi (OnePoint.coe_injective he ▸ hw)⟩
      rw [N4_1.frontier_of_valid hC] at hfr
      obtain ⟨x,hx,hxu⟩ := hfr.resolve_left huE
      have he : (x:ℂ)=u := OnePoint.coe_injective hxu
      subst u
      obtain ⟨ε,hε,-,hεF⟩ := N4_1.nhd_inside hC hx huE
      refine ⟨ball (x:ℂ) ε,isOpen_ball,mem_ball_self hε,?_⟩
      intro w hw
      have hs := hεF w hw.1 hw.2
      rw [onSphere,N30_1Chart.closure_pt_image (N4_1.isCompact_closure_cap hC)] at hs
      obtain ⟨w',hw',he⟩ := hs
      exact OnePoint.coe_injective he ▸ hw'
  obtain ⟨B,hBo,huB,hBF⟩ := hloc
  have hi := (hright _ (hmap huH) hne).1
  have hB : B∈𝓝 (o.inv (o.f u)) := by rw [(hleft u huH).2];exact hBo.mem_nhds huB
  have hN : o.inv ⁻¹' B∩{o.poleImage}ᶜ∈𝓝 (o.f u) :=
    inter_mem (hi.preimage_mem_nhds hB) (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨O,hO,hOo,huO⟩ := _root_.mem_nhds_iff.1 hN
  refine ⟨O,hOo,huO,?_⟩
  intro w hw
  have hwB := hO hw.1
  obtain ⟨-,hwH,hwf⟩ := hright w hw.2 hwB.2
  exact ⟨o.inv w,hBF ⟨hwB.1,hwH⟩,hwf⟩

end IGBlueprint.Lib.N25_6
