import IGBlueprint.Lib.N47_2FinWalUmt
import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N48_1FinGiv
import IGBlueprint.Lib.N47_2FinFil

/-!
# Node 47.2, WalkStep and FillStep

**`walkStep : WalkStep`**. For fixed boundary data which permit the two walks, the walks and the path of the returned field satisfy the
conditions `Tri` almost surely (`tri_fixed`). These conditions are a universally measurable set of triples (`um_tri`) and the three curves
are measurable functions of the state at the tip (`aem_walk`, `aem_chord`), so the statement passes to the random data at the tip of the
slit (`slit_transfer`). `Tri.order` gives the frontier order. **`fillStep : FillStep`** follows (`fillStep_of_walk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

attribute [-instance] curveTopology

section Run

variable {k : ℝ} {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- The trace of a program started at the tip is measurable. -/
theorem aem_walk (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) :
    AEMeasurable (fun ω => (Outward.result k ((c ω).stepMean k) v (c ω).state.h).state.past)
      (P.restrict {ω | (c ω).state.done = false}) := by
  let := upgradeStandardBorel Curve
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun m => (inv_mo hk hv h hG m).past) ?_
  have h1 : ∀ᵐ ω ∂P.restrict {ω | (c ω).state.done = false}, (c ω).state.done = false := ae_restrict_mem₀ (inv_live h)
  filter_upwards [h1, Measure.restrict_le_self.absolutelyContinuous.ae_le (inv_path hk hv h hG)] with ω e1 e2
  have e3 := e2 e1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (bound ((c ω).stepMean k) v)] with m hm
  show _ = (Outward.atStage k ((c ω).stepMean k) v (c ω).state.h m).state.past
  rw [atStage_ended hm (ended_bound hk hv.2.2 e3), result_eq hk hv.2.2 e3]

omit [IsProbabilityMeasure P] [StandardBorelSpace C] in
/-- The path read off the field at the tip is measurable. -/
theorem aem_chord {K : ℝ} (hK : 4 < K) (h : Inv P (dual K) b u c n d Φ γ) :
    AEMeasurable (fun ω => tipChord (c ω) K) (P.restrict {ω | (c ω).state.done = false}) := by
  have h0 := h.mo.mono (Measure.restrict_le_self (s := {ω | (c ω).state.done = false})).absolutelyContinuous
  have h1 : ∀ᵐ ω ∂P.restrict {ω | (c ω).state.done = false}, (c ω).state.done = false := ae_restrict_mem₀ (inv_live h)
  exact Wal.jointGraph_spec.1.comp_aemeasurable ((aemeasurable_const.prodMk
    ((Wal.measurable_inner hK).comp_aemeasurable (h0.w.prodMk h0.last))).prodMk ((N48_1Fin.meas_in _).comp_aemeasurable (aem_field h0 h1)))

end Run

/-- The conditions for the frontier order, for the data `b` and the field `g`. -/
def TriAt (K : ℝ) (b : Steps) (g : HField) : Prop :=
  Wal.Tri (Wal.wk (dual K) b .left g) (Wal.wk (dual K) b .right g) (jointGraph ((K, b.innerWord K), signedIn (dual K) g))

/-- **WalkStep.** -/
theorem walkStep : WalkStep := by
  intro _ K w d hK hw hd
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permits hK hw hd
  have hside : ∀ s : Side, ∀ᵐ h ∂((d.profile K w).moved d.x).law,
      (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.done = false →
        ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).stepMean (dual K)).permits (dual K) [foreverTurn s.θ s] :=
    fun s => hG.mono fun h h1 h2 => permits_mono (h1 h2) (side_sub s)
  have hT := (aem_walk hk (side_valid .left) hI (hside .left)).prodMk
    ((aem_walk hk (side_valid .right) hI (hside .right)).prodMk (aem_chord hK hI))
  have hN := Wal.um_tri.pre hT
  have hE := inv_live hI
  have key : ∀ᵐ g ∂w.field K, d.available K w g → TriAt K ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h := by
    refine slit_transfer hK hw hd (q := TriAt K) (fun b' hb' ha' => Wal.tri_fixed hK hb' ha') ?_
    obtain ⟨t, -, ht, hte⟩ := hN.exists_measurable_superset_ae_eq
    have h2 := (ae_restrict_iff'₀ hE).1 hte.mem_iff
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false}ᶜ ∨ ω ∈ t) ↔
      ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false → _)
    by_cases h3 : (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false
    · exact ⟨fun e2 _ => (e1 h3).1 (e2.resolve_left fun e3 => e3 h3), fun e2 => Or.inr ((e1 h3).2 (e2 h3))⟩
    · exact ⟨fun _ e2 => absurd e2 h3, fun _ => Or.inl h3⟩
  filter_upwards [key] with g h1 ha
  have h2 : Wal.Tri (d.walks K w g .left) (d.walks K w g .right) (tipChord (d.slit K w g) K) := h1 ha
  obtain ⟨a, h3, h4⟩ := h2.nice
  have h5 := h3.halfChord
  rw [h4] at h5
  exact ⟨h5.1, h5.2.1, h2.order⟩

/-- **FillStep.** -/
theorem fillStep : FillStep := fillStep_of_walk walkStep

end IGBlueprint.Lib.N47_2Fin
