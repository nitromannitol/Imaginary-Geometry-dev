import IGBlueprint.Lib.N76_1CirclePatch

/-! Clipping at a positive continuous admissible coarse radius extends
an actual local circle process continuously to all positive radii, while
its small-radius values are unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N76_1ClippedContinuity

open N76_1CirclePatch

/-- The clipped original circle reading is continuous on the whole
open center/radius parameter domain under the exact ball guard. -/
theorem continuous_clipped {U : Window} {D : Set ℂ} {Y : ℂ×ℝ→ℝ} {R : ℂ→ℝ}
    (hY : ContinuousOn Y (circleDomain U)) (hR : ContinuousOn R D)
    (hRp : ∀ x∈D,0<R x) (hB : ∀ x∈D,closedBall x (R x)⊆points U) :
    ContinuousOn (fun p : ℂ×ℝ=>Y (p.1,min p.2 (R p.1))) (D×ˢIoi 0) := by
  have hS : ContinuousOn (Prod.snd : ℂ×ℝ→ℝ) (D×ˢIoi 0) := continuous_snd.continuousOn
  have hR' : ContinuousOn (fun p : ℂ×ℝ=>R p.1) (D×ˢIoi 0) := hR.comp continuousOn_fst (fun p hp=>hp.1)
  apply hY.comp (continuousOn_fst.prodMk (continuous_min.comp_continuousOn (hS.prodMk hR')))
  intro p hp
  exact ⟨lt_min hp.2 (hRp p.1 hp.1),(closedBall_subset_closedBall (min_le_right _ _)).trans (hB p.1 hp.1)⟩

/-- A fixed compact support has a uniform positive lower coarse radius. -/
theorem compact_radius_buffer {D K : Set ℂ} (hK : IsCompact K) (hKD : K⊆D)
    {R : ℂ→ℝ} (hR : ContinuousOn R D) (hRp : ∀ x∈D,0<R x) :
    ∃ δ : ℝ,0<δ ∧ ∀ x∈K,δ≤R x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne (hR.mono hKD)
    exact ⟨R x,hRp x (hKD hx),fun y hy=>hm hy⟩
  · exact ⟨1,one_pos,fun x hx=>(hne ⟨x,hx⟩).elim⟩

/-- On any fixed compact patch the clipped reading and original
reading are literally equal for all sufficiently small positive radii. -/
theorem eventually_clipped_eq {D K : Set ℂ} (hK : IsCompact K) (hKD : K⊆D)
    {Y : ℂ×ℝ→ℝ} {R : ℂ→ℝ} (hR : ContinuousOn R D) (hRp : ∀ x∈D,0<R x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ x∈K,Y (x,min r (R x))=Y (x,r) := by
  obtain ⟨δ,hδ,hd⟩ := compact_radius_buffer hK hKD hR hRp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  intro x hx
  rw [min_eq_left (hr.le.trans (hd x hx))]

end IGBlueprint.Lib.N76_1ClippedContinuity

#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.continuous_clipped
#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.compact_radius_buffer
#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.eventually_clipped_eq
