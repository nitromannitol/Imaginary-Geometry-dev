import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.LiftedFuture

/-! Borel inverse observations for a compact receiving chart and its first
edge. The two observations compose to the frozen launch segment. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6SegmentCode

open IGBlueprint IGBlueprint.Lib.N4_6CompactInverse IGBlueprint.Lib.N4_6ChartCode
open IGBlueprint.Lib.N4_6RandomMap IGBlueprint.Lib.N4_6RandomEdge
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Borel inverse curve mapping on a varying compact image. -/
theorem exists_inverse_curve_code {K : Set Sph} (hK : IsCompact K) (a : K) :
    ∃ S : C(K,Sph) × Curve → Curve, Measurable S ∧
      ∀ (f : C(K,Sph)) (F : SphereMap), ContinuousOn F K → InjOn F K →
        (∀ z : K, f z = F z) → ∀ c, c.trace ⊆ F '' K →
          S (f,c) = c.map (InverseOn F K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  letI : Nonempty K := ⟨a⟩
  obtain ⟨G,hG,hGi⟩ := exists_measurable_compact_inverse (X := K) (Y := Sph)
  let raw (p : C(K,Sph) × Curve) (u : unitInterval) : Sph :=
    G (p.1,p.2.rep u)
  have hraw (u : unitInterval) : Measurable fun p => raw p u :=
    measurable_subtype_coe.comp (hG.comp (measurable_fst.prodMk
      ((ContinuousMap.measurable_eval u).comp (measurable_rep.comp measurable_snd))))
  obtain ⟨Q,hQ,hQc⟩ := exists_continuous_code (Ω := C(K,Sph) × Curve) (X := unitInterval) (Y := Sph) hraw
  refine ⟨Curve.ofRaw ∘ Q,CurveBorel.continuous_ofRaw.measurable.comp hQ,?_⟩
  intro f F hFc hFi he c htrace
  have hfi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [he,he] at h
    exact hFi x.2 y.2 h
  have hleft (z : Sph) (hz : z ∈ K) : InverseOn F K (F z) = z := by
    have h : InverseOn F K (F z) ∈ K ∧ F (InverseOn F K (F z)) = F z :=
      Classical.epsilon_spec (show ∃ w ∈ K, F w = F z from ⟨z,hz,rfl⟩)
    exact hFi h.1 hz h.2
  have hcon : ContinuousOn (InverseOn F K) (F '' K) := by
    refine (LiftedFuture.continuousOn_invFunOn hK hFc hFi).congr ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hleft z hz).trans (hFi.leftInvOn_invFunOn hz).symm
  have hinv (u : unitInterval) : raw (f,c) u = InverseOn F K (c.rep u) := by
    obtain ⟨z,hz,hze⟩ := htrace (IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u)
    have hval : f ⟨z,hz⟩ = c.rep u := (he _).trans hze
    unfold raw
    rw [← hval,hGi f hfi,he,hleft z hz]
  have hrawc : Continuous (raw (f,c)) := by
    have h := hcon.comp_continuous c.rep.continuous (fun u => htrace (IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u))
    exact h.congr (fun u => (hinv u).symm)
  have hQe : ∀ u, Q (f,c) u = InverseOn F K (c.rep u) := fun u => (hQc (f,c) hrawc u).trans (hinv u)
  change Curve.ofRaw (Q (f,c)) = c.map (InverseOn F K)
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (hK.image_of_continuousOn hFc) htrace hcon]
  congr 1
  ext u
  exact hQe u

end IGBlueprint.Lib.N4_6SegmentCode
