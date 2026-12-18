import IGBlueprint.Lib.N30_1RayPrefix

/-! Simple ordinary rays retain simplicity when stopped and translated
in the actual survey record, including the initial seed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1SimplePrefix

open N30_1PrefixParts

/-- A simple past traversal avoiding its seed has a simple compact
prefix under the logarithmic time parameter. -/
theorem simple_of_prefix {η : ℝ → ℂ} {z : ℂ} {T : ℝ}
    (hc : ContinuousOn η (Iic T)) (hl : Tendsto η atBot (𝓝 z))
    (hi : InjOn η (Iic T)) (hz : ∀ t ≤ T, η t ≠ z) :
    (Curve.ofRaw (prefixRaw η z T hc hl)).Simple := by
  apply N4_5B.simple_ofRaw
  intro a b he
  have h := OnePoint.coe_injective he
  change prefixParam η z T a = prefixParam η z T b at h
  have ht (u : unitInterval) : T + Real.log u ≤ T := by
    linarith [Real.log_nonpos u.2.1 u.2.2]
  by_cases ha : (a : ℝ) ≤ 0
  · by_cases hb : (b : ℝ) ≤ 0
    · exact Subtype.ext ((le_antisymm ha a.2.1).trans (le_antisymm hb b.2.1).symm)
    · rw [prefixParam,if_pos ha,prefixParam,if_neg hb] at h
      exact (hz _ (ht b) h.symm).elim
  · by_cases hb : (b : ℝ) ≤ 0
    · rw [prefixParam,if_neg ha,prefixParam,if_pos hb] at h
      exact (hz _ (ht a) h).elim
    · rw [prefixParam,if_neg ha,prefixParam,if_neg hb] at h
      have hh := hi (ht a) (ht b) h
      exact Subtype.ext (Real.strictMonoOn_log.injOn (not_le.1 ha) (not_le.1 hb)
        (add_left_cancel hh))

/-- The ordinary simple-ray criterion applies to the frozen positive
cut record and its actual translated seed. -/
theorem simple_prefixTo_map {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T)
    (hi : InjOn e.η (Iic T)) (hz : ∀ t ≤ T, e.η t ≠ 0) (z : ℂ) :
    ((e.prefixTo T).map (translate z)).Simple := by
  have h := N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  dsimp at h
  rw [h]
  apply simple_of_prefix
  · intro a ha b hb hab
    exact hi ha hb (add_right_cancel hab)
  · intro t ht he
    exact hz t ht (add_right_cancel (he.trans (zero_add z).symm))

end IGBlueprint.Lib.N30_1SimplePrefix
