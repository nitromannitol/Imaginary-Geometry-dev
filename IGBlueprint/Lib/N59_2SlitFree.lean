import IGBlueprint.Lib.N59_2SlitExterior
import IGBlueprint.Lib.N59_2HydroFreeAccess

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- For an unlanded simple stem the filled finite trace has no real
point other than its starting point in its compact closure. -/
theorem simple_slit_free_nonzero {A : Curve} (hA : A.Simple) (h0 : A.start=pt 0)
    (hopen : A.openTrace⊆half) (hfin : A.finish∈half) {x : ℝ} (hx : x≠0) :
    ∃ ρ>0,Disjoint (ball (x:ℂ) ρ) (fillH (A.halfCut.track 1)) := by
  have htrace := simple_slit_trace h0 hopen hfin
  have hAcomp : IsCompact A.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)
  have hAc : ContinuousOn value A.trace := fun p hp =>
    (N4_5.continuousAt_value (fun h => (htrace hp).2 (by simp [h]))).continuousWithinAt
  let C := value '' A.trace
  have hCc : IsCompact C := hAcomp.image_of_continuousOn hAc
  have hxC : (x:ℂ)∉C := by
    rintro ⟨_,⟨t,ht,rfl⟩,he⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · have h : A.run t=pt 0 := by rw [←ht0]; exact h0
      rw [h] at he
      change (0:ℂ)=(x:ℂ) at he
      exact hx (by exact_mod_cast he.symm)
    · obtain ⟨w,hw,he'⟩ := simple_slit_run_half hopen hfin ⟨ht0,ht.2⟩
      rw [←he'] at he
      have hew : w=(x:ℂ) := he
      rw [hew] at hw
      simpa [H,QuantumZipper.H] using hw
  have hfill : fillH (A.halfCut.track 1)⊆C := by
    intro z hz
    have hzH : z∈H := hz.1
    have hpt : pt z∈A.trace := by
      by_contra h
      have hmem : pt z∈pt '' A.halfCut.exterior 1 := by
        rw [simple_slit_exterior hA h0 hopen hfin]
        exact ⟨⟨z,hzH,rfl⟩,h⟩
      obtain ⟨w,hw,he⟩ := hmem
      have he' : w=z := OnePoint.coe_injective he
      subst w
      rw [finite_halfCut_exterior ⟨0,h0⟩ htrace] at hw
      exact hw.2 hz
    exact ⟨pt z,hpt,rfl⟩
  obtain ⟨ρ,hρ,hρC⟩ := Metric.mem_nhds_iff.1 (hCc.isClosed.isOpen_compl.mem_nhds hxC)
  exact ⟨ρ,hρ,disjoint_left.2 fun z hz hz' => hρC hz (hfill hz')⟩

end IGBlueprint.Lib.N59_2
