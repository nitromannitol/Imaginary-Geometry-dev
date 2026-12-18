import IGBlueprint.Lib.N4_6BankStrip
import IGBlueprint.Lib.N4_6PostPhys

/-! A shared forward real point identifies the receiving component of both
post-stop charts by compact clearance. No crossing or transversality at the
incoming arc is needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6ComponentAccess

open IGBlueprint IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys
open QuantumZipper (Hbar)

/-- A boundary point which is off the compact stopped trace has a full local
upper collar in the physical complement. -/
theorem localOff_collar {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hC : C.valid)
    (hA : A.good C v s) {V : Set ℂ} (hsub : V ⊆ points C.inside) {y : ℝ}
    (hy : y ∈ Ioo C.l C.r) {c : Curve} (hmiss : A.f (realPt y) ∉ c.trace)
    (hV : ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ V) :
    ∃ δ > 0, ball (y : ℂ) δ ∩ QuantumZipper.H ⊆ localOff V A c := by
  obtain ⟨ε,hε,hεV⟩ := hV
  have hyK := IGBlueprint.Lib.N4_1.realPt_mem_closure hC (Ioo_subset_Icc_self hy)
  obtain ⟨ρ,hρ,-,hclosed⟩ := IGBlueprint.Lib.N4_1.nhd_inside hC (Ioo_subset_Icc_self hy)
    (IGBlueprint.Lib.N4_6BankNhd.base_not_mem_edge hC hy)
  let K := ball (y : ℂ) ρ ∩ Hbar
  have hcont : ContinuousWithinAt (A.f ∘ pt) K (y : ℂ) :=
    (hA.2.1 (pt (y : ℂ)) hyK).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt
      (fun (z : ℂ) (hz : z ∈ K) => hclosed z hz.1 hz.2)
  have hnhd : 𝓝[QuantumZipper.H] (y : ℂ) ≤ 𝓝[K] (y : ℂ) := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    exact Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hρ))
      (eventually_nhdsWithin_of_forall fun z hz => show z ∈ Hbar from le_of_lt (show 0 < z.im from hz))
  have he := (hcont.tendsto.mono_left hnhd).eventually
    ((N37_3.isCompact_trace c).isClosed.isOpen_compl.mem_nhds hmiss)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 he)
  refine ⟨min ε δ,lt_min hε hδ,fun z hz => ?_⟩
  exact ⟨hεV ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩,
    hball (ball_subset_ball (min_le_right _ _) hz.1) hz.2⟩

/-- A continuous physical half-ball access landing in a genuine forward bank
collar belongs to the component of that collar. -/
theorem image_component_of_boundary_contact {U : Set ℂ} (hUH : U ⊆ QuantumZipper.H)
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    {y p : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r) (he : F p = y)
    {ε : ℝ} (hε : 0 < ε) (hcol : ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U)
    {a : ℂ} (ha : a ∈ ball (y : ℂ) ε ∩ QuantumZipper.H) :
    F '' (ball (0 : ℂ) r ∩ QuantumZipper.H) ⊆ connectedComponentIn U a := by
  let D := ball (0 : ℂ) r ∩ QuantumZipper.H
  let E := ball (y : ℂ) ε ∩ QuantumZipper.H
  have hD : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hE : Convex ℝ E := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hsub : D ⊆ ball (0 : ℂ) r ∩ Hbar := fun z hz => ⟨hz.1,show z ∈ Hbar from le_of_lt (show 0 < z.im from hz.2)⟩
  have hpcl : (p : ℂ) ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [Hbar]
  have hpD : (p : ℂ) ∈ closure D := isOpen_ball.inter_closure ⟨hp,hpcl⟩
  have hFc : ContinuousWithinAt F D (p : ℂ) := (hc _ ⟨hp,by simp [Hbar]⟩).mono hsub
  have hycl : (y : ℂ) ∈ closure (F '' D) := he ▸ hFc.mem_closure_image hpD
  obtain ⟨z,hzball,hzD⟩ := mem_closure_iff.1 hycl _ isOpen_ball (mem_ball_self hε)
  have hzE : z ∈ E := ⟨hzball,hUH ((image_subset_iff.2 hm) hzD)⟩
  have hzC := hE.isPreconnected.subset_connectedComponentIn ha hcol hzE
  rw [connectedComponentIn_eq hzC]
  exact (hD.isPreconnected.image F (hc.mono hsub)).subset_connectedComponentIn hzD (image_subset_iff.2 hm)

/-- Two accesses landing at the same forward real point in a common local
trace complement enter the same receiving component, selected by any probe
in that point's upper collar. -/
theorem common_component_of_access {U : Set ℂ} (hUH : U ⊆ QuantumZipper.H)
    {F G : ℂ → ℂ} {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hF : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hG : ContinuousOn G (ball (0 : ℂ) q ∩ Hbar))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hGm : MapsTo G (ball (0 : ℂ) q ∩ QuantumZipper.H) U)
    {y p p' : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r) (hp' : (p' : ℂ) ∈ ball (0 : ℂ) q)
    (he : F p = y) (he' : G p' = y) {ε : ℝ} (hε : 0 < ε)
    (hcol : ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U)
    {a : ℂ} (ha : a ∈ ball (y : ℂ) ε ∩ QuantumZipper.H) :
    F '' (ball (0 : ℂ) r ∩ QuantumZipper.H) ⊆ connectedComponentIn U a ∧
      G '' (ball (0 : ℂ) q ∩ QuantumZipper.H) ⊆ connectedComponentIn U a ∧
      ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ connectedComponentIn U a :=
  ⟨image_component_of_boundary_contact hUH hr hF hFm hp he hε hcol ha,
    image_component_of_boundary_contact hUH hq hG hGm hp' he' hε hcol ha,
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.subset_connectedComponentIn ha hcol⟩

end IGBlueprint.Lib.N4_6ComponentAccess
