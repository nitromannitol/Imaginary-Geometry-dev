import IGBlueprint.Lib.N5_2SegmentTransfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A connected subset of a simple path that contains its start and
one later value contains the whole initial subarc to that value. -/
theorem prefix_subset_of_connected {b : Curve} (hb : b.Simple) {E : Set Sph}
    (hE : IsPreconnected E) (hsub : E⊆b.trace) (h0 : b.start∈E)
    {t : ℝ} (ht : t∈unitInterval) (htE : b.run t∈E) : b.run '' Icc 0 t⊆E := by
  let g : Sph → ℝ := fun z=>Classical.epsilon fun r=>r∈unitInterval ∧ b.run r=z
  have hg (z : Sph) (hz : z∈b.trace) : g z∈unitInterval ∧ b.run (g z)=z := Classical.epsilon_spec hz
  have hgb (r : ℝ) (hr : r∈unitInterval) : g (b.run r)=r := by
    have h := hg _ ⟨r,hr,rfl⟩
    exact hb h.1 hr h.2
  have hgc : ContinuousOn g b.trace := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨b.run '' (unitInterval∩C), (isCompact_Icc.inter_right hC).image (N17_2Window.continuous_run b) |>.isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz,hzt⟩
      exact ⟨⟨g z,⟨(hg z hzt).1,hz⟩,(hg z hzt).2⟩,hzt⟩
    · rintro ⟨⟨r,⟨hr,hC'⟩,rfl⟩,hz⟩
      refine ⟨?_,hz⟩
      change g (b.run r)∈C
      rw [hgb r hr]
      exact hC'
  have hpre := hE.image g (hgc.mono hsub)
  have hG0 : 0∈g '' E := ⟨b.start,h0,hgb 0 unitInterval.zero_mem⟩
  have hGt : t∈g '' E := ⟨b.run t,htE,hgb t ht⟩
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨z,hz,he⟩ := hpre.ordConnected.out hG0 hGt hr
  rw [←he,(hg z (hsub hz)).2]
  exact hz

end IGBlueprint.Lib.N5_2
