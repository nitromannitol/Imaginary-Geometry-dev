import IGBlueprint.InteriorTests
import IGBlueprint.S04Local
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1Avoid

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The joint law comparison of the compact restart suffices to transfer
the full common Borel graph, including all avoided perturbations and all
matching coordinates. The reference graph is chosen once for the nest. -/
theorem tested_of_equivalent {k : ℝ} (hk : 0<k) {o : Opening} {N : Nest}
    (hN : N.valid) (hw : o.word.ready)
    {J : Measure (Curve×Fld N.middle.inside)}
    (hJ : Equivalent J (o.model.experiment N k)) :
    o.tested N k J := by
  have hA : o.model.valid N := N5_2L.launch_valid_id hN hw
  have hself : o.model.matchesOn N k o.model := fun _ _=>
    ⟨Iff.rfl,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,fun _=>rfl⟩
  obtain ⟨G,hG,hAG,hBG⟩ := N5_2.fixed_launch_graph hk (n4_1 k hk).1 hN hA hself
  have hE : MeasurableSet {x : Curve×Fld N.middle.inside | G x.2=x.1} :=
    measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  have hAG' : ∀ᵐ x∂o.model.experiment N k,G x.2=x.1 := by
    unfold Launch.experiment
    exact (ae_map_iff (N4_1.aemeasurable_segField hk hN hA) hE).2 hAG.1
  exact ⟨hJ,G,hG,hJ.1.ae_le hAG',hAG,hBG⟩

/-- The corridor comparison is the actual second clause of the original
chordal local-graph theorem. -/
theorem corridor_comparison (k : ℝ) (hk : flowing k) :
    ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ→ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m :=
  (n4_1 k hk.1).2

/-- The local test depends on the equivalence class of its actual
observed joint measure. The same Borel graph and avoided-translation
agreement are retained. -/
theorem tested_equiv {k : ℝ} {o : Opening} {N : Nest}
    {J J' : Measure (Curve×Fld N.middle.inside)}
    (hJ : o.tested N k J) (hEq : Equivalent J' J) :
    o.tested N k J' := by
  obtain ⟨hRef,G,hG,hGraph,hAgree,hAll⟩ := hJ
  exact ⟨⟨hEq.1.trans hRef.1,hRef.2.trans hEq.2⟩,
    G,hG,hEq.1.ae_le hGraph,hAgree,hAll⟩

end IGBlueprint.Lib.N25_6
