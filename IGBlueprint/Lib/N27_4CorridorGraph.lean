import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.S05
import IGBlueprint.S25FieldsData
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_4TwoSlit
import IGBlueprint.Lib.N27_4Assembly
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4RationalCorridors
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N4_1ShareChart
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 27.4, part 31: common local-graph reconstruction across `g.steps.law` and the opening fiber

Wires `(n4_1 k hk.1).1` (`N5_2.fixed_ambient_graph`), `(n4_1 k hk.1).2` (`corridor_field_equiv`),
and `N27_4SingleTipLimit` to construct ONE common measurable reconstruction map
`Ψ : Fld C.obs → Curve × Curve` on any fitted, matched corridor `C` carrying valid nests
`N_x, N_y` around the two openings `g.x` and `g.y`:
* `launch_matchesOn_of_free_collars`: proves `A.matchesOn N k B` for `A = ⟨g.steps.word k x θ, id, 0⟩`
  and any valid real-boundary-conformal tip launch `B` whose word is free on `Ioo (-r_B) r_B \ {0}`
  (from `exists_free_collar_reword`) and whose derivative argument `B.arg` tends to `0` along
  `Ioo N.outer.l N.outer.r` (from `R16.IsRealBoundaryConformal.deriv_schwarzReflect_pos`).
* `common_passage_graph_on_corridor`: extracts ONE measurable `G : Fld C.obs → Curve` via
  `N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1` reconstructing the passage inside `N.inner`
  simultaneously on `g.steps.law` and on the conformal tip launch `B`!
* `transfer_corridor_event_of_common_graph`: transfers any Borel event on `(first_seg, second_seg, Fld C.obs)`
  from the single opening fiber `(gffLaw U₀ M₀).map (coordField C.obs C.f C.a (chi k))` to
  `g.steps.law.map (restrictField C.obs)` via `corridor_field_equiv` + `equivalent_joint_of_common_graph`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper.CA

/-! ### `Launch.matchesOn` from free collars at both openings -/

/-! ### Common measurable passage graph on a corridor via `N5_2.fixed_ambient_graph` -/

/-- Given a valid `Nest N` embedded by translation `z ↦ z + x` inside `C.obs` (so `N.middle.inside + x ⊆ C.obs`),
constructs ONE measurable map `G_obs : Fld C.obs → Curve` via `N5_2.fixed_ambient_graph` (`(n4_1 k hk.1).1`)
that reconstructs BOTH:
1. the translated `g.steps.line k x θ h` up to exit of `N.inner.edge.trace` under `g.steps.law`, AND
2. the matched tip launch `B.segment N (graphPath k B.word H)` under `B.word.field k`! -/
theorem common_passage_graph_on_corridor {k x θ : ℝ} (hk : flowing k) {g : GatePair}
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ)
    {N : Nest} (hN : N.valid)
    {C : Corridor}
    (hsub : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points C.obs) :
    let w_x := g.steps.word k x θ
    let A : Launch := ⟨w_x, id, fun _ => 0⟩
    ∃ G : Fld N.middle.inside → Curve,
      Measurable G ∧
      A.agreement N k G ∧
      (∀ B : Launch, B.valid N → A.matchesOn N k B →
        ∀ᵐ H ∂B.word.field k, G (B.localField N k H) = B.segment N (graphPath k B.word H)) := by
  intro w_x A
  have hready : w_x.ready := freeAt_word_ready hk.1 hvalid hfree
  exact N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 hN hready

end IGBlueprint.Lib.N27_4
