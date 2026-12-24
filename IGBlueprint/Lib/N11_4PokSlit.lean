import IGBlueprint.Lib.N11_4PokArc
import IGBlueprint.Lib.N13_1FinSlit
import IGBlueprint.Lib.N6_3Leg
import IGBlueprint.Lib.N11_3FinAft

/-!
# Node 11.4, `pastOk`: the chord after a simple path into the half plane

`past_facts`: for a legal word `w` and a simple path `P` from `0` into the half plane, the chord with the word
`segWord w P` and the chart `segChart P` is good, keeps every bound of `w`, starts at the end of `P`, goes to infinity,
and its domain is the whole half plane without `P`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Pok

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N13_1Fin

/-- The word after a part of a stage is legal if the word is. No law enters. -/
theorem legal_after {w : Word} (hw : w.legal) {c : Stage} (hc : c ∈ GoodSt) (hm : c ∈ wordM w) (t : ℝ≥0) :
    (c.reword w t).legal := by
  have hW : Continuous fun r : ℝ => c.W r.toNNReal := hc.2.2.1.1.comp continuous_real_toNNReal
  have hWt : c.W (t : ℝ).toNNReal = c.W t := by rw [Real.toNNReal_coe]
  obtain ⟨h1, h2⟩ := N18_1Fin.img_of_wordM hc hm t
  have t0 := t.coe_nonneg
  refine N6_3.legal_reword hw ⟨fun i => ?_, fun i j hij => ?_, fun j => ?_, fun i j hij => ?_, fun i j e => ?_,
    fun i j e => ?_⟩
  · rw [h1 i]
    have := le_rightImg (w := fun r : ℝ => -c.W r.toNNReal) hW.neg (-w.xL i) t0
    simp only [hWt] at this
    linarith
  · rw [h1 i, h1 j]
    exact neg_le_neg (rightImg_mono_index (w := fun r : ℝ => -c.W r.toNNReal) hW.neg t0 (neg_le_neg (hw.1.1 hij)))
  · rw [h2 j]
    have := le_rightImg (w := fun r : ℝ => c.W r.toNNReal) hW (w.xR j) t0
    simpa only [hWt] using this
  · rw [h2 i, h2 j]
    exact rightImg_mono_index (w := fun r : ℝ => c.W r.toNNReal) hW t0 (hw.1.2.2.1 hij)
  · rw [h1 i, h1 j, e]
  · rw [h2 i, h2 j, e]

/-- The half plane without a simple path from `0` is connected. -/
theorem diff_conn {P : Curve} (hP : Stub P) : IsPreconnected (half \ P.trace) := by
  obtain ⟨h, r, hs⟩ := exists_slit hP
  rw [← hs.chart.1.1.2.2.1.image_eq]
  have h1 : IsPreconnected (half : Set Sph) :=
    (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  exact h1.image _ (hs.chart.1.2.mono subset_closure)

theorem comp_all {P : Curve} (hP : Stub P) {U : Region} (hU : IsComp (half \ P.trace) U) : U = half \ P.trace := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact (diff_conn hP).connectedComponentIn hz

/-- **The chord after a simple path.** -/
theorem past_facts {w : Word} (hl : w.legal) (hg : (⟨w, id⟩ : ChordData).good) {P : Curve} (hP : Stub P) :
    ∃ (c : Stage) (t : ℝ≥0), c ∈ GoodSt ∧ c ∈ wordM w ∧ 0 < t ∧ P = c.segment t ∧ segWord w P = c.reword w t ∧
      (⟨segWord w P, segChart P⟩ : ChordData).good ∧
      (∀ (N : ℕ) (B : ℝ), (⟨w, id⟩ : ChordData).bounded N B → (⟨segWord w P, segChart P⟩ : ChordData).bounded N B) ∧
      segChart P (pt 0) = P.finish ∧ segChart P pole = pole ∧ segChart P '' half = half \ P.trace := by
  obtain ⟨c, t, hc, hm, ht, e⟩ := exists_stage w hP.simple hP.start fun u hu => hP.sub ⟨u, hu, rfl⟩
  have hw : segWord w P = c.reword w t := by rw [e]; exact segment_word w hc hm ht
  have haw := N11_3Fin.after_word (d := ⟨w, id⟩) hl.1 hc hm t
  have heq : EqOn (segChart P) (c.zipChart t) (closure half) := by rw [e]; exact segChart_spec hc ht
  have hag := N11_3Fin.after_good (d := ⟨w, id⟩) hg hc ht (by rw [haw]; exact N5_2.ready_of_legal (legal_after hl hc hm t))
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  rw [← e] at hU hch
  refine ⟨c, t, hc, hm, ht, e, hw, ?_, fun N B hb => ?_, hch.2.1, hch.2.2, ?_⟩
  · refine N11_4Gate.good_congr (d := (⟨w, id⟩ : ChordData).after c t) ?_ ?_ hag
    · exact hw.trans haw.symm
    · intro q hq; exact heq hq
  · have h1 := N11_3Fin.after_lengths (d := ⟨w, id⟩) hl.1 hb hc hm t
    intro s
    have h2 := h1 s
    rw [haw] at h2
    show ((segWord w P).atSide s).length ≤ N ∧ ∀ r : ℝ, 0 ≤ r → |(segWord w P).cum s r| ≤ B
    rw [hw]
    exact h2
  · rw [← comp_all hP hU]
    exact hch.1.1.2.2.1.image_eq

end IGBlueprint.Lib.N11_4Pok

end
