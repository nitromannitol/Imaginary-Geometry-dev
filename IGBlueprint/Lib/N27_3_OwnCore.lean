import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_1CommonGraph
import IGBlueprint.Lib.N27_1CommonDecoder
import IGBlueprint.Lib.N27_1OpeningWord
import IGBlueprint.Lib.N8_2DropZero

/-! Node 27.3, `ownTests`: the fixed bare decoder and its transfer to every tested opening law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- A force point of weight zero does not change the law of an opening word. -/
theorem paired_zero {k : ℝ} (hk : flowing k) (o : Opening) {e : PlaneRay} {s : ℝ}
    (ha : o.a = e.lifted 0 s) (hw : o.word.ready) : paired k o.word = paired k Word.bare := by
  have hdata : ∀ a : CircleWord, a = e.lifted 0 s →
      a.data.length = 1 ∧ ∀ i : a.Idx, a.ρ i = 0 := by
    rintro a rfl
    refine ⟨rfl, fun i => ?_⟩
    revert i
    show ∀ i : Fin 1, _
    intro i
    fin_cases i
    rfl
  obtain ⟨hlen, hzero⟩ := hdata o.a ha
  have hside : ∀ t : Side, (o.word.atSide t).length ≤ 1 ∧ ∀ p ∈ o.word.atSide t, p.2 = 0 := by
    intro t
    cases t <;> refine ⟨?_, fun p hp => ?_⟩
    all_goals first
      | (refine (List.length_map _).le.trans ((List.length_filter_le _ _).trans ?_)
         simp only [List.length_reverse, List.length_ofFn]
         exact hlen.le)
      | (obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
         exact hzero i)
  set δ : Side → ℕ := fun t => (o.word.atSide t).length with hδ
  have hnil : ∀ t : Side, Word.bare.atSide t = [] := fun t => by cases t <;> rfl
  have hd : N8_2Arc.HeadDrop δ o.word Word.bare :=
    { le_one := fun t => (hside t).1
      drop := fun t => by rw [hnil]; exact (List.drop_length).symm
      len := fun t => by rw [hnil]; simp [hδ]
      zero := fun t p hp => (hside t).2 p (List.mem_of_mem_take hp) }
  have h := N8_2Arc.coupled_drop hk.1 hw.1 N4_6.ready_bare.1 hd
  have hm : Measurable (Prod.map
      (N8_2Arc.dropStage δ fun t => (Word.bare.atSide t).length) (id : HField → HField)) :=
    (N8_2Arc.measurable_dropStage _ _).prodMap measurable_id
  have hf := N37_3.aemeasurable_pathPair hk.1 (w := Word.bare) N4_6.ready_bare.1
  unfold paired
  rw [h] at hf ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hf hm.aemeasurable]
  rfl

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
            o.usable N → (ρ = 0 ∨ baseLaunch.matchesOn N k o.model) → o.tested N k J →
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
    rcases hm with h0 | hm
    · have heq : o.model.experiment N k = M := by
        rw [hM]
        show (paired k o.word).map _ = (paired k Word.bare).map _
        rw [paired_zero hk o (h0 ▸ ha) hw]
        rfl
      exact ht.1.1.ae_le (heq ▸ hBc)
    · have hE := (N27_1.launch41_of hk.1 N baseLaunch o.model hN hbase hmod hm).1
      exact ht.1.1.ae_le (hE.2.ae_le hBc)

end IGBlueprint.Lib.N27_3
