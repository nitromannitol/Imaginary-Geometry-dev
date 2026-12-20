import IGBlueprint.Lib.N4_6RandomEdge

/-! A curve mapped by a varying continuous map of a fixed compact set is a
Borel observation on curves whose trace is contained in that compact set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6RandomMap

open IGBlueprint IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : Set Sph}

/-- The raw image in a moving continuous chart. Outside the domain of the
observation it has the constant value `pole`. -/
def rawImage (f : C(K,Sph)) (c : Curve) : RawCurve :=
  if h : c.trace ⊆ K then
    ⟨fun u => f ⟨c.rep u,h (rep_mem_trace c u)⟩,
      f.continuous.comp (c.rep.continuous.subtype_mk _)⟩
  else ContinuousMap.const _ pole

/-- The raw image is jointly Borel. -/
theorem measurable_rawImage (hK : IsCompact K) (a : K) :
    Measurable fun p : C(K,Sph) × Curve => rawImage p.1 p.2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  let D : Set Curve := {c | c.trace ⊆ K}
  have hD : MeasurableSet D := (isClosed_traceIn hK.isClosed).measurableSet
  let ptK (c : Curve) : K := if hc : c ∈ D then ⟨c.rep u,hc (rep_mem_trace c u)⟩ else a
  have hpt : Measurable ptK := by
    have he : (fun c => (ptK c : Sph)) = fun c => if c ∈ D then c.rep u else (a : Sph) := by
      funext c
      by_cases hc : c ∈ D <;> simp [ptK,hc]
    have h : Measurable fun c => (ptK c : Sph) := by
      rw [he]
      exact Measurable.ite hD ((ContinuousMap.measurable_eval u).comp measurable_rep) measurable_const
    exact h.subtype_mk
  have he : (fun p : C(K,Sph) × Curve => rawImage p.1 p.2 u) =
      fun p => if p.2 ∈ D then p.1 (ptK p.2) else pole := by
    funext p
    by_cases hp : p.2 ∈ D
    · simp [rawImage,ptK,D] at hp ⊢
      simp [hp]
    · have h : ¬ p.2.trace ⊆ K := hp
      simp [rawImage,ptK,D,h]
  rw [he]
  exact Measurable.ite (measurable_snd hD)
    (continuous_eval.measurable.comp (measurable_fst.prodMk (hpt.comp measurable_snd))) measurable_const

/-- The moving chart image agrees with the frozen curve map whenever the
original curve stays on the compact set. -/
theorem rawImage_eq {F : SphereMap} {f : C(K,Sph)} (hK : IsCompact K) (hF : ContinuousOn F K)
    (hf : ∀ z : K, f z = F z) {c : Curve} (hc : c.trace ⊆ K) :
    Curve.ofRaw (rawImage f c) = c.map F := by
  rw [map_eq hK hc hF,rawImage,dif_pos hc]
  congr 1
  ext u
  exact hf ⟨c.rep u,hc (rep_mem_trace c u)⟩

end IGBlueprint.Lib.N4_6RandomMap
