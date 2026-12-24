import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N11_4SubArcs
import IGBlueprint.Lib.S2_N11_4MiddleTest

/-! # Node 11.4: the initial parts of a compact set of simple curves

`pfx_compact`, `pfx_closed`: they form a compact set, and a closed set of parametrized curves. `box_pfx_closed`: so for the set `K` of the box of a walk at a
junction with `OK`. This is what `measurableSet_startIn` asks for the clause `Sofar.boxed`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Shw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

section
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The initial parts of the members of a compact set of simple curves form a compact set. -/
theorem pfx_compact {K : Set Curve} (hK : IsCompact K) (hs : ∀ c ∈ K, c.Simple) : IsCompact {c : Curve | ∃ c' ∈ K, c.Prefix c'} := by
  refine isCompact_iff_isSeqCompact.2 fun f hf => ?_
  choose m hm b hb hfm using hf
  obtain ⟨m0, hm0, u, hu, hl⟩ := hK.tendsto_subseq (x := m) hm
  obtain ⟨k, hk, a0, ha0, b0, hb0, h1, h2, -, -⟩ :=
    N11_4S.tendsto_sub hl (fun _ => 0) (fun n => b (u n)) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun n => hb _)
  have h3 : Tendsto (fun n => ((m ∘ u) (k n)).run 0) atTop (𝓝 (m0.run 0)) :=
    ((N4_3Start.continuous_start).tendsto m0).comp (hl.comp hk.tendsto_atTop)
  have h4 : a0 = 0 := hs m0 hm0 ha0 ⟨le_rfl, zero_le_one⟩ (tendsto_nhds_unique h2 h3)
  subst h4
  refine ⟨m0.part 0 b0, ⟨m0, hm0, b0, hb0, rfl⟩, u ∘ k, hu.comp hk, ?_⟩
  exact h1.congr fun n => hfm (u (k n))

theorem pfx_closed' {K : Set Curve} (hK : IsCompact K) (hs : ∀ c ∈ K, c.Simple) :
    IsClosed (Curve.ofRaw ⁻¹' {c : Curve | ∃ c' ∈ K, c.Prefix c'}) :=
  (pfx_compact hK hs).isClosed.preimage CurveBorel.continuous_ofRaw
end

/-- **The initial parts of a compact set of simple curves**, in the sense of `measurableSet_startIn`. -/
theorem pfx_closed {K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) :
    IsClosed (Curve.ofRaw ⁻¹' {c : Curve | ∃ c' ∈ K, c.Prefix c'}) :=
  pfx_closed' (N11_4Ar.isCompact_of_compactCurves hK) hs

/-- **The initial parts of the members of the set `K` of the box of a walk.** -/
theorem box_pfx_closed {J : Junction} (hJ : J.OK) {s : Side} (hs : J.allows (.walk s)) :
    IsClosed (Curve.ofRaw ⁻¹' {c : Curve | ∃ c' ∈ (J.box (.walk s)).K, c.Prefix c'}) :=
  pfx_closed (hJ.central.edgeCompact _ s hs).1 fun c hc => ((hJ.central.edgeCompact _ s hs).2 c hc).1

end IGBlueprint.Lib.N11_4Shw
