import IGBlueprint.Lib.N62_4DiskCodeCarrier

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N62_4
open N6_3Nest

/-- The actual spherical embedding supplied by any disk certificate
is the continuous code on the entire closed outer cap, including its
real diameter. -/
theorem disk_code_embed_eq {i : DiskRadii} {L : Launch} {F : ℂ → ℂ}
    (hc : ContinuousOn F (ball 0 1))
    (hlim : ∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),
      value z∈QuantumZipper.Hbar ∧
      Tendsto (fun u=>pt (F u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) :
    EqOn L.embed (fun z=>pt (F (value z))) (closure (onSphere (diskRadiiNest i).outer.inside)) := by
  intro z hz
  obtain ⟨hbar,hL⟩ := hlim z hz
  let c : ℝ := i.1.2.2
  have hc0 : 0<c := by
    dsimp [c]
    exact_mod_cast i.2.1.trans (i.2.2.1.trans i.2.2.2.1)
  have hc1 : c<1 := by dsimp [c]; exact_mod_cast i.2.2.2.2
  have hdom : z∈pt '' cdisk c := by
    change z∈closure (onSphere (hCap c)) at hz
    rwa [onSphere_hCap,closure_semi hc0] at hz
  obtain ⟨u,hu,rfl⟩ := hdom
  have huB : u∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (hu.2.trans_lt hc1)
  have hlim' : Tendsto (fun v=>pt (F v)) (𝓝[QuantumZipper.H] u) (𝓝 (pt (F u))) :=
    OnePoint.continuous_coe.continuousAt.tendsto.comp ((hc.continuousAt (isOpen_ball.mem_nhds huB)).tendsto.mono_left nhdsWithin_le_nhds)
  have hucl : u∈closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hu.1
  haveI : (𝓝[QuantumZipper.H] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hucl
  change L.embed (pt u)=pt (F (value (pt u)))
  rw [N4_1.value_pt] at hL ⊢
  exact tendsto_nhds_unique hL hlim'

end IGBlueprint.Lib.N62_4
