import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_1CommonGraph
import IGBlueprint.Lib.N27_1CommonDecoder
import IGBlueprint.Lib.N27_1OpeningWord

/-! Node 27.3, `ownTests`: the fixed bare decoder and its transfer to every tested opening law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The bare decoder, and a measurable core of any full set of the bare experiment which every
tested law of a matching lifted-word opening still charges fully. -/
theorem own_core {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      (∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
        ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) ∧
      ∀ T : Set (Curve × Fld N.middle.inside),
        (∀ᵐ y ∂baseLaunch.experiment N k, y ∈ T) →
        ∃ T' : Set (Curve × Fld N.middle.inside), MeasurableSet T' ∧
          (∀ y ∈ T', G y.2 = y.1 ∧ y ∈ T) ∧
          ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
            (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
            o.usable N → baseLaunch.matchesOn N k o.model → o.tested N k J →
            ∀ᵐ y ∂J, y ∈ T' := by
  obtain ⟨G, hG, -, huniv⟩ := N27_1.CommonGraph.exists_universal_bare_graph hk.1 hN
  refine ⟨G, hG.1, huniv, fun T hT => ?_⟩
  set M := baseLaunch.experiment N k with hM
  have hdec : ∀ᵐ y ∂M, G y.2 = y.1 := N27_1.ae_decode_idLaunch hk.1 hN hG
  have hgood : ∀ᵐ y ∂M, G y.2 = y.1 ∧ y ∈ T := hdec.and hT
  set B := toMeasurable M {y | ¬ (G y.2 = y.1 ∧ y ∈ T)} with hB
  have hB0 : M B = 0 := by
    rw [hB, measure_toMeasurable]
    exact ae_iff.1 hgood
  have hBc : ∀ᵐ y ∂M, y ∈ Bᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, setOf_mem_eq] using hB0
  refine ⟨Bᶜ, (measurableSet_toMeasurable _ _).compl, fun y hy => ?_, ?_⟩
  · by_contra h
    exact hy (subset_toMeasurable M {y | ¬ (G y.2 = y.1 ∧ y ∈ T)} h)
  · intro o e ρ s J hρ ha hu hm ht
    have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
    have hw : o.word.ready := N27_1.OpeningWord.word_ready_lifted o hu.1 hz hρ ha
    have hmod : o.model.valid N := N4_6.idLaunch_valid hN hw
    have hbase : baseLaunch.valid N := N4_6.idLaunch_valid hN N4_6.ready_bare
    have hE := (N27_1.launch41_of hk.1 N baseLaunch o.model hN hbase hmod hm).1
    exact ht.1.1.ae_le (hE.2.ae_le hBc)

end IGBlueprint.Lib.N27_3
