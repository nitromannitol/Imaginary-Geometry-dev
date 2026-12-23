import IGBlueprint.Lib.N77_5FinPrdSlwLns
import IGBlueprint.Lib.N77_5FinPrdSlwAsm

/-!
# 77.5, the product clause: the law of the first path given the second one

`fibreStep`: for one second path, both tips are in one lens (`two_of`), the component with both tips is the image of the domain in this lens
(`tip_chart`, `tip_image`), and the middle path is the image of the piece of the chord (`mid_eq`); so `one_lens` gives the statement.
`secondLaw`: with the assembly `second_of`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord)

namespace Slw

/-- **The statement for one second path.** -/
theorem fibreStep : FibreStep := by
  intro p hp Y μ _ hc s t hn hR hT N hN
  obtain ⟨X₀, hX₀⟩ := hn.exists
  obtain ⟨ι, _, L, hF⟩ := N77_5FinFst.exists_fam hc hX₀.1.ord
  have hq : p.q ∈ Ioo 0 4 := hp.1
  have h := fun i => one_lens hp hc hF (hn.mono fun X h => h.1) hR hT hN i
  have hD := ae_all_iff.2 fun i => (h i).1
  have hmid := N13_1Fin.bare_mid (k := p.q) ⟨hq.1, hq.2.le⟩
  have hAB := forall_congr' fun i => (h i).2
  rw [← ae_all_iff, ← ae_all_iff] at hAB
  refine Iff.trans (eventually_congr ?_) (hAB.trans (eventually_congr ?_))
  · filter_upwards [hn, hD] with X h1 h2
    constructor
    · intro H i hs a b T ho
      obtain ⟨g, hg⟩ := h2 i hs a b T
      rw [← mid_eq hF h1.1 T]
      exact H hs _ _ (tip_chart hF h1.1 T hg) (tip_in hF h1.1 T hg ho)
    · intro H hs G f hf hm
      obtain ⟨hA, hE⟩ := h1.2 hs
      obtain ⟨i, a, b, T⟩ := two_of hF h1.1 hs hA hE hf
      rw [mid_eq hF h1.1 T]
      refine H i hs a b T (half_of hF h1.1 T hA hE (disjoint_left.2 fun x hx hY => ?_))
      obtain ⟨x₀, -, e⟩ := hf.1
      have hx' := hm hx
      rw [e] at hx'
      exact connectedComponentIn_subset _ _ hx' (.inr hY)
  · filter_upwards [hn, hD] with X h1 h2
    have mN : MeasurableSet {m : Curve | (retainedPair X s t, m) ∈ N} := measurable_prodMk_left hN
    -- the chart in the lens
    have hmm : ∀ {i : ι} {z : Curve × Curve} {g : SphereMap}, Dom z g → ((∀ᵐ m ∂inChart (lensMap (L i) ∘ g) (chordal p.q .bare),
        (retainedPair X s t, m) ∈ N) ↔ ∀ᵐ m ∂chordal p.q .bare, (retainedPair X s t, (m.map g).map (lensMap (L i))) ∈ N) := by
      intro i z g hg
      have hcl := lens_cont' hF h1.1 i
      have m1 : AEMeasurable (fun c : Curve => c.map (lensMap (L i) ∘ g)) (chordal p.q .bare) :=
        N14_1.aemeasurable_map_chordal hq.1 N1_3.ordered_bare (hcl.comp hg.fine.cont hg.fine.maps)
      refine (ae_map_iff m1 mN).trans (eventually_congr (hmid.mono fun m hm => ?_))
      rw [N17_2Chart.map_map half_compact half_compact hm.1.2.2 hg.fine.cont hg.fine.maps hcl]
    constructor
    · intro H hs G f hf
      obtain ⟨hA, hE⟩ := h1.2 hs
      obtain ⟨i, a, b, T⟩ := two_of hF h1.1 hs hA hE hf
      obtain ⟨g, hg⟩ := h2 i hs a b T
      rw [tip_law hF h1.1 T hq.1 hg hf]
      exact (hmm hg).2 (H i hs a b T g hg)
    · intro H i hs a b T g hg
      exact (hmm hg).1 (H hs _ _ (tip_chart hF h1.1 T hg))

end Slw

/-- **6. Law given the second path.** -/
theorem secondLaw : SecondLaw := Slw.second_of Slw.fibreStep

end IGBlueprint.Lib.N77_5FinPrd
