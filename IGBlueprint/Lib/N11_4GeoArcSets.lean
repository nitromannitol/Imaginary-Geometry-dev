import IGBlueprint.Lib.N11_4SubArcs
import IGBlueprint.Lib.N10_9CpFin

/-!
# 11.4, "Labels": compact sets of arcs

The parts of the members of a compact set of curves form a compact set, and it stays compact under
closed conditions on the two ends and on the trace of a part, and under a continuous map of the
sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4As
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The parts, run forward, of the members of `Λ`. -/
def parts (Λ : Set Curve) : Set Curve :=
  {x | ∃ m ∈ Λ, ∃ a ∈ I, ∃ b ∈ I, a ≤ b ∧ x = m.part a b}

theorem isCompact_parts {Λ : Set Curve} (hΛ : IsCompact Λ) : IsCompact (parts Λ) := by
  refine isCompact_iff_isSeqCompact.2 fun f hf => ?_
  choose m hm a ha b hb hab hfm using hf
  obtain ⟨m0, hm0, u, hu, hl⟩ := hΛ.tendsto_subseq (x := m) hm
  obtain ⟨k, hk, a0, ha0, b0, hb0, h1, -, -, h4⟩ :=
    N11_4S.tendsto_sub hl (fun n => a (u n)) (fun n => b (u n)) (fun n => ha _) (fun n => hb _)
  refine ⟨m0.part a0 b0, ⟨m0, hm0, a0, ha0, b0, hb0, h4 fun n => hab _, rfl⟩, u ∘ k, hu.comp hk, ?_⟩
  refine h1.congr fun n => ?_
  exact (hfm (u (k n))).symm

theorem isCompact_arcs {Λ : Set Curve} (hΛ : IsCompact Λ) {V W R : Set Sph} (hV : IsClosed V)
    (hW : IsClosed W) (hR : IsClosed R) {g : SphereMap} (hg : Continuous g) :
    IsCompact ((fun x : Curve => x.map g) ''
      (parts Λ ∩ ({x | x.start ∈ V} ∩ {x | x.finish ∈ W} ∩ {x | x.trace ⊆ R}))) :=
  ((isCompact_parts hΛ).inter_right
    (((hV.preimage N4_3Start.continuous_start).inter
      (hW.preimage N17_2Ends.continuous_finish)).inter (N17_2Chart.isClosed_traceIn hR))).image
    (N17_2Chart.continuous_mapCurve hg)

end IGBlueprint.Lib.N11_4As
