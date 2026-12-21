import IGBlueprint.Lib.N25_6TubeBankIntervals
import IGBlueprint.Lib.N25_6FrontRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The actual physical inverse along the tail is the inverse of the
reciprocal Jordan chart along its marked reciprocal read. Its launch
limit is the true distinguished access, by compact inverse continuity. -/
theorem inverse_access_of_reciprocal_read {G F : SphereMap} {A : Region}
    (hF : ChordChart F A (F (pt 0)) (F pole))
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    {p : ℂ} (hG₀ : G (pt 0)=pt p)
    {e : PlaneRay} {s : ℝ} {z : ℂ}
    (hEq : F=translate z∘e.inv s∘G)
    {L : Filter ℝ} {γ η : ℝ→ℂ}
    (hγ : Tendsto γ L (𝓝 p))
    (hRead : ∀ᶠ t in L,∃ w∈half,G w=pt (γ t)∧
      translate z (e.inv s (pt (γ t)))=pt (η t)) :
    Tendsto (fun t=>InverseOn F half (pt (η t))) L (𝓝 (pt 0)) := by
  let I (t:ℝ):=InverseOn F half (pt (η t))
  have hI : ∀ᶠ t in L,I t∈closure half∧G (I t)=pt (γ t) := by
    filter_upwards [hRead] with t ht
    obtain ⟨w,hw,hGw,hη⟩:=ht
    have hFw : F w=pt (η t) := by rw [hEq];change translate z (e.inv s (G w))=_
      rw [hGw,hη]
    have hI' : I t∈half∧F (I t)=pt (η t) :=
      Classical.epsilon_spec (show ∃ u,u∈half∧F u=pt (η t) from ⟨w,hw,hFw⟩)
    have hEqI : I t=w := hF.1.1.2.2.1.injOn hI'.1 hw (hI'.2.trans hFw.symm)
    exact ⟨subset_closure hI'.1,hEqI ▸ hGw⟩
  exact tendsto_inv_of_isCompact isClosed_closure.isCompact hGc hGi
    (OnePoint.continuous_coe.continuousAt.tendsto.comp hγ)
    (N9_8.realPt_mem_closure_half 0) hG₀
    (hI.mono fun _ ht=>ht.1) (hI.mono fun _ ht=>ht.2)

end IGBlueprint.Lib.N25_6
