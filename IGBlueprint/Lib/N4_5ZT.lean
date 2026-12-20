import IGBlueprint.Lib.N4_5ZR

/-! The chord marginal and the support event for legal words, before Section 4.5. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N4_5ZT

open IGBlueprint IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR

/-- The path marginal of the paired law is the chordal law. -/
theorem paired_fst {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.fst = chordal k w := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, hXh, hlaw⟩ :
      IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists
  have hstage : (coupled k w).map Prod.fst = stageLaw k w := by
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXh]
    exact N4_5ZN.map_stageLaw hk hw hC hXm hfg
  have hpath : AEMeasurable Stage.path ((coupled k w).map Prod.fst) := by
    rw [hstage]
    exact PathMeasurable.aemeasurable_path hk hw
  have e : (paired k w).map Prod.fst = (coupled k w).map (Stage.path ∘ Prod.fst) := by
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aem_pair hk hw)]
    rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable hpath measurable_fst.aemeasurable, hstage]
  rfl

/-- For legal words, a finite ball union lies in the eligible pockets on a null-measurable event. -/
theorem nullMeasurableSet_cover_legal {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (hl : w.legal) (s : Finset (ℚ × ℚ × ℚ)) :
    NullMeasurableSet {c : Curve | ob s ⊆ Vs w c} ((paired k w).map Prod.fst) := by
  rw [paired_fst hk.1 hw.1]
  by_cases hs : ob s ⊆ H
  · refine (measurableSet_meet (isOpen_ob s)).compl.nullMeasurableSet.congr ?_
    filter_upwards [ae_Vs_legal hk hw hl] with c hc
    change (¬ (c.finiteTrace ∩ ob s).Nonempty) = (ob s ⊆ Vs w c)
    rw [hc]
    apply propext
    constructor
    · exact fun h _ hz => ⟨hs hz, fun ht => h ⟨_, ht, hz⟩⟩
    · exact fun h ⟨_, ht, hz⟩ => (h hz).2 ht
  · refine (nullMeasurableSet_empty (μ := chordal k w)).congr (Filter.Eventually.of_forall ?_)
    intro c
    change False = (ob s ⊆ Vs w c)
    exact propext ⟨False.elim, fun h => hs (h.trans ((Vs_sub w c).trans sdiff_subset))⟩

end IGBlueprint.Lib.N4_5ZT
