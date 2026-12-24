import IGBlueprint.Lib.N63_9FinLaw

/-!
# Node 63.9: the chords at almost every regular landing

`chordsStep`: given the landing record, a legal chord has the chordal law of its word (62.5: the field in the slit has the law of its data), so it is
simple, avoids the near bank (5.1) and misses the far corner (a fixed point).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Good nearLen)

/-- **The chords at almost every regular landing.** -/
theorem chordsStep : ChordsStep := fun c e => by
  have hk := flow5
  have hk2 : dual 5 ≠ 2 := by unfold dual; norm_num
  have hb := N64_3Fin.const_valid c
  have hz := N64_3Fin.I_H
  have hprob : IsProbabilityMeasure (StepConstant c).law := N43_2Fin.isProb_law hk hb
  have hkn := N62_5Fin.known_ae N62_1Fin.statement N62_5Fin.seamStep (θ := e.θ + π) narrow5 hb hz
  obtain ⟨hN, hGu⟩ := N62_5Fin.lawStep (dual 5) (e.θ + π) (StepConstant c) Complex.I hk hk2 hb hz hkn
  set A := con c e with hA
  set P := (StepConstant c).law.restrict {g | (A g).regularHit} with hP
  have hrm : AEMeasurable (fun g => (A g).record) P := hGu.1
  have hun : AEMeasurable (fun g => (A g).unzipped) P := hGu.2.1
  have hkA : ∀ᵐ g ∂P, N62_5Fin.Known (A g) := (ae_restrict_iff'₀ hN).2 hkn
  have hslit : ∀ᵐ g ∂P, Slit (A g).stem Complex.I (A g).x (A g).port (A g).seam := hkA.mono fun g h => h.slit
  obtain ⟨κ, hG⟩ := N62_5Fin.exists_id hrm
  have hcon := N62_5Fin.const_ae hG
  have hlu := N62_5Fin.law_ae hG hGu
  have hsame : ∀ g g', (A g').record = (A g).record → SameRecord.sameSetting (A g') (A g) := fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hchord : ∀ᵐ g ∂P, ∀ j, (j ≤ (A g).turns ∧ ((A g).word j).legal) →
      Good (nearLen (A g) j) (chord (A g) j) ∧ realPt (-(A g).width) ∉ (chord (A g) j).trace := by
    rw [ae_all_iff]; intro j
    obtain ⟨m1, m2⟩ := N62_7Fin.meaStep (dual 5) (e.θ + π) (StepConstant c) Complex.I P id inferInstance hk hb hrm hun hslit j
    have m3 : AEMeasurable (fun g => (A g).width) P := (N62_5Fin.place_meas (h := id) hrm hslit).1
    have hE : NullMeasurableSet {g | Good (nearLen (A g) j) (chord (A g) j) ∧ realPt (-(A g).width) ∉ (chord (A g) j).trace} P :=
      ((m1.prodMk m2).nullMeasurableSet_preimage N62_7Fin.goodStep).inter ((m3.prodMk m2).nullMeasurableSet_preimage meas_miss)
    refine N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns ∧ ((A g).word j).legal) ?_
    filter_upwards [hcon, hlu, hkA] with g a1 a2 a3 ⟨hj, hleg⟩
    obtain ⟨-, v2⟩ := N62_5Fin.viewStep (A g) hk hb a3.slit
    -- the law of the layer, and of the chord
    have h1 : HasLawOn (κ (A g).record) (fun g' => N62_5Fin.layerOf (A g) j (A g').unzipped) (((A g).word j).field (dual 5)) := by
      have hT : HasLawOn ((κ (A g).record).map fun g' => (A g').unzipped) (N62_5Fin.layerOf (A g) j) (((A g).word j).field (dual 5)) := by
        rw [a2.2]; exact v2 j
      exact ⟨hT.1.comp_aemeasurable a2.1, (AEMeasurable.map_map_of_aemeasurable hT.1 a2.1).symm.trans hT.2⟩
    have hp := N62_5Fin.pathOf_joint hk.1 hleg h1
    obtain ⟨n1, -⟩ := N62_7Fin.wordStep (A g) hk hb a3.slit j hj
    have hord : ordinary (dual 5) := ⟨hk.1, hk.2.le⟩
    have hgood := (N62_7Fin.chordStep (dual 5) ((A g).word j) (nearLen (A g) j) _ hord hleg
      (N62_7Fin.nearLen_pos a3.slit j) (N62_7Fin.avoid_le hk j) n1).and
      (N14_2.ordinary_polar hord hleg (x := -(A g).width) (neg_ne_zero.2 (N62_7Fin.width_pos a3.slit).ne'))
    rw [← N15_6.paired_fst hk.1 hleg.1, ← hp.2] at hgood
    filter_upwards [ae_of_ae_map hp.1 (ae_of_ae_map measurable_fst.aemeasurable hgood), a1] with g' b1 b2
    have hs := hsame g g' b2
    have e1 : nearLen (A g') j = nearLen (A g) j := by
      unfold nearLen N62_7Fin.nearEnd
      rw [SameRecord.turns_eq hs, SameRecord.width_eq hs, SameRecord.chosen_eq hs, SameRecord.seam_eq hs, SameRecord.port_eq hs]
    have e2 : chord (A g') j = N47_2Fin.jointGraph ((dual 5,(A g).word j),N62_5Fin.layerOf (A g) j (A g').unzipped) := by
      show N47_2Fin.jointGraph ((dual 5,(A g').word j),N62_7Fin.layer N43_3Fin.flip (A g') j) = _
      rw [SameRecord.word_eq hs j, N62_5Fin.layer_eq, N62_5Fin.layerOf_same hs]
    show Good (nearLen (A g') j) (chord (A g') j) ∧ realPt (-(A g').width) ∉ (chord (A g') j).trace
    rw [e1, e2, SameRecord.width_eq hs]
    exact b1
  filter_upwards [(ae_restrict_iff'₀ hN).1 (hkA.and hchord)] with g h hreg
  obtain ⟨h1, h2⟩ := h hreg
  exact ⟨h1.law, h1.slit, fun j hj hl => h2 j ⟨hj, hl⟩⟩

end IGBlueprint.Lib.N63_9Fin
