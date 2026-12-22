import IGBlueprint.Lib.N25_6FrontRead
import IGBlueprint.Lib.N17_2Ends

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N30_1PrefixParts

/-- The physical front has exactly the translated whole old centered
trace, and its endpoint is the actual live cursor. -/
theorem front_trace_finish {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s) :
    let e:=Ray.atClock (around U z) γ s
    (Ray.front U z γ s).trace=translate z '' (pt '' e.trace s) ∧
    (Ray.front U z γ s).finish=pt (e.η s+z) := by
  intro e
  have hgeo : e.geometricTo s := atClock_geometric hAd hs
  let R := prefixRaw e.η 0 s hgeo.2.2.1 hgeo.1
  let P := prefixRaw (fun t=>e.η t+z) z s (hgeo.2.2.1.add continuousOn_const)
    (by simpa using hgeo.1.add_const z)
  have hR : e.prefixTo s=Curve.ofRaw R := by
    apply N17_2Chart.ofFun_eq
    intro u
    change pt (prefixParam e.η 0 s u)=_
    unfold prefixParam
    by_cases hu : (u:ℝ)≤0 <;> simp [hu]
  have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  have hmap : Ray.front U z γ s=Curve.ofRaw P := by
    change (e.prefixTo s).map (translate z)=Curve.ofRaw P
    rw [hR,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _) htr.continuousOn]
    congr 1
    ext u
    change translate z (pt (prefixParam e.η 0 s u))=
      pt (prefixParam (fun t=>e.η t+z) z s u)
    by_cases hu : (u:ℝ)≤0 <;> simp [prefixParam,hu,translate,atInfinity,pt]
  constructor
  · rw [hmap,N15_3G1Cut.trace_ofRaw,range_prefixRaw]
    unfold PlaneRay.trace
    have h0 : translate z (pt 0)=pt z := by
      change pt (0+z)=pt z
      rw [zero_add]
    simp only [image_insert_eq,image_image,h0]
    rfl
  · rw [hmap,N4_3Rep.finish_ofRaw]
    change pt (prefixParam (fun t=>e.η t+z) z s 1)=_
    norm_num [prefixParam]

end IGBlueprint.Lib.N25_6
