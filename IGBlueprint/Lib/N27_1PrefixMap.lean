import IGBlueprint.Lib.N30_1PrefixParts

/-! Node 27.1 (board draft, igc-c2): **the translated stopped prefix as a raw curve, S27-free.**

`SimpleLink` needs the identification of the translated stopped prefix `(e.prefixTo T).map
(translate z)` with the raw curve `prefixRaw (η + z) z T`, and its finite trace. Lib states both in
`N30_1RayPrefix` (`prefixTo_map_eq_raw`, `finiteTrace_prefixTo_map`). That module imports
`S30Access`, whose closure contains `S27Arrival`, so a 27.1 root patch could not import it without
a cycle. These are independent proofs of the same two statements from the S27-free
`N30_1PrefixParts` (with `N17_2Chart`, `N15_3G1Cut`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N30_1PrefixParts

namespace PrefixMap

theorem prefixTo_map_eq_raw {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) :
    let hη : ContinuousOn (fun t => e.η t + z) (Iic T) := hgeo.2.2.1.add continuousOn_const
    let hlim : Tendsto (fun t => e.η t + z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
    (e.prefixTo T).map (translate z) =
      Curve.ofRaw (prefixRaw (fun t => e.η t + z) z T hη hlim) := by
  let p₀ := prefixRaw e.η 0 T hgeo.2.2.1 hgeo.1
  let p := prefixRaw (fun t => e.η t + z) z T (hgeo.2.2.1.add continuousOn_const)
    (by simpa using hgeo.1.add_const z)
  have he : e.prefixTo T = Curve.ofRaw p₀ := by
    apply N17_2Chart.ofFun_eq
    intro u
    change pt (prefixParam e.η 0 T u) = _
    unfold prefixParam
    by_cases h : (u : ℝ) ≤ 0
    · simp [h]
    · simp [h]
  have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  change (e.prefixTo T).map (translate z) = Curve.ofRaw p
  rw [he, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) htr.continuousOn]
  congr 1
  ext u
  change translate z (pt (prefixParam e.η 0 T u)) = pt (prefixParam (fun t => e.η t + z) z T u)
  by_cases h : (u : ℝ) ≤ 0
  · simp [prefixParam, h, translate, atInfinity, pt]
  · simp [prefixParam, h, translate, atInfinity, pt]

theorem finiteTrace_prefixTo_map {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) :
    ((e.prefixTo T).map (translate z)).finiteTrace =
      insert z ((fun t => e.η t + z) '' Iic T) := by
  have he := prefixTo_map_eq_raw hgeo z
  dsimp at he
  unfold Curve.finiteTrace
  rw [he, N15_3G1Cut.trace_ofRaw, range_prefixRaw]
  exact OnePoint.coe_injective.preimage_image _

end PrefixMap

end IGBlueprint.Lib.N27_1
