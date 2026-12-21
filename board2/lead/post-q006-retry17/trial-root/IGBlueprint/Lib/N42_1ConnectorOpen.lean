import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N15_6P

/-! A finite fresh real connector removes no additional point of the
ambient open half-plane. Hence the physical conditional covariance and
harmonic domain are identical before and after that deterministic read. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N42_1ConnectorOpen

open N42_1RayProfile

/-- The closed interval traversed by a finite connector is entirely on
the selected real ray except at the old endpoint. -/
theorem connector_interval_ray {s : Side} {r x : ℝ} (hr : 0≤r)
    (hx : x∈uIcc 0 (s.sign*r)) (h0 : x≠0) : x∈s.ray := by
  cases s
  · rw [uIcc_of_ge (by simp [Side.sign,hr])] at hx
    change 0<(-1:ℝ)*x
    linarith [lt_of_le_of_ne hx.2 h0]
  · rw [uIcc_of_le (by simpa [Side.sign] using hr)] at hx
    change 0<(1:ℝ)*x
    linarith [lt_of_le_of_ne hx.1 h0.symm]

/-- The actual new accumulated trace differs only on the boundary,
including if the old endpoint is an earlier nonzero contact. -/
theorem finite_connector_open {c d : Cursor} (hc : N42_1RayProfile.Profile c) (s : Side) {r : ℝ} (hr : 0≤r)
    (hfresh : ∀ x∈s.ray,c.chart (realPt x)∉c.past.trace)
    (hTrace : d.past.trace=c.past.trace∪(c.chart∘realPt) '' uIcc 0 (s.sign*r)) :
    H \ d.past.finiteTrace = H \ c.past.finiteTrace := by
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    refine ⟨hz,fun h=>hn ?_⟩
    change pt z∈d.past.trace
    rw [hTrace]
    exact Or.inl h
  · rintro ⟨hz,hn⟩
    refine ⟨hz,?_⟩
    intro h
    change pt z∈d.past.trace at h
    rw [hTrace] at h
    rcases h with h|⟨x,hx,he⟩
    · exact hn h
    · change c.chart (realPt x)=pt z at he
      by_cases h0 : x=0
      · apply hn
        change pt z∈c.past.trace
        rw [←he,h0]
        exact hc.2.1
      have hxr := connector_interval_ray hr hx h0
      obtain ⟨y,hy,hread,_⟩ := hc.2.2.1 s x hxr (hfresh x hxr)
      have hhalf : c.chart (realPt x)∈half := by rw [he];exact ⟨z,hz,rfl⟩
      rw [hread] at hhalf
      exact N15_6P.realPt_not_half y hhalf

end IGBlueprint.Lib.N42_1ConnectorOpen

#print axioms IGBlueprint.Lib.N42_1ConnectorOpen.finite_connector_open
