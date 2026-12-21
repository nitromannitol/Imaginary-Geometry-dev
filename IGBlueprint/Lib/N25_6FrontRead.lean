import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N15_3G1Cut

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N30_1PrefixParts

/-- On a live compact past, the physical cursor is the actual continuous
curve in the selected record. -/
theorem atPoint_past_eq {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s) :
    EqOn (fun t=>(Ray.atClock (around U z) γ s).η t+z)
      (Ray.atPoint U z γ) (Iic s) := by
  intro t ht
  have h := congrArg (fun e : PlaneRay=>e.η t) (atClock_absolute_eq hEx hC hAd ht hs)
  change (Ray.atClock (around U z) γ s).η (min t t)=(Ray.atClock (around U z) γ t).η t at h
  simp only [min_self] at h
  exact congrArg (·+z) h

/-- The physical live cursor has a continuous compact past and
converges to the prescribed seed in the infinite backward clock. -/
theorem atPoint_past_continuous {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s) :
    ContinuousOn (Ray.atPoint U z γ) (Iic s) ∧ Tendsto (Ray.atPoint U z γ) atBot (𝓝 z) := by
  have hgeo := atClock_geometric hAd hs
  have he := atPoint_past_eq hEx hC hAd hs
  refine ⟨(hgeo.2.2.1.add continuousOn_const).congr he.symm,?_⟩
  have hh : Tendsto (fun t=>(Ray.atClock (around U z) γ s).η t+z) atBot (𝓝 z) := by
    simpa using hgeo.1.add_const z
  apply hh.congr'
  filter_upwards [eventually_le_atBot s] with t ht
  exact he ht

/-- The finite physical trace of the actual front is precisely the
seed and the earlier physical cursor values. -/
theorem front_finiteTrace {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s) :
    (Ray.front U z γ s).finiteTrace=insert z (Ray.atPoint U z γ '' Iic s) := by
  let e := Ray.atClock (around U z) γ s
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
  unfold Curve.finiteTrace
  have hpt : Function.Injective pt := OnePoint.coe_injective
  rw [hmap,N15_3G1Cut.trace_ofRaw,range_prefixRaw,hpt.preimage_image,
    (atPoint_past_eq hEx hC hAd hs).image_eq]

end IGBlueprint.Lib.N25_6
