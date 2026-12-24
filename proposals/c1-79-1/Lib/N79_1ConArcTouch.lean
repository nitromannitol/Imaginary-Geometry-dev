import IGBlueprint.Lib.N79_1ConContactNext
import IGBlueprint.Lib.N79_1HitLemmaOBoth
import IGBlueprint.Lib.N79_1HitHitMovedRoot
import IGBlueprint.Lib.N79_1DkxEnd

/-! `ArcTouch` from `ArcNext.ContactNext`: the closing contact of `forceImageB` is the furthest one from the force mark up to
the time `T`, so it cannot be followed at once by further ones. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

theorem arcTouch_of (p : PairParameters) (hp : p.good) (hN : IGBlueprint.ArcNext.ContactNext p) : ArcTouch p := by
  intro I hI s hs K hK
  have e1 := ae_ae_of_given hK (IGBlueprint.Line2Contacts.lineOneArcT p hp I hI)
  have e2 := ae_ae_of_given hK (hN I hI.1 hI.2.1 hI.2.2)
  filter_upwards [e1, e2] with J g1 g2
  intro hm _ _ hsep
  filter_upwards [g1, g2] with h k1 k2
  intro A T hA hG Φ hR _ _ Φc hc hne hre
  have hTI : T ∈ Ioo (0:ℝ) 1 := hG.1
  have hsepI : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hft : (0:ℝ) < fullTurn := by linarith [hsepI.1, hsepI.2]
  obtain ⟨tp, htp, F⟩ := forceImageB p I J hI hm hsep A T hA.1 hA.2.1 hA.2.2.2.1
    (fun t ht hb => by
      obtain ⟨-, y, hy, e⟩ := k1 A hA t ht hb
      exact ⟨y, turnArc_out hsepI hy, e⟩) hG Φ hR Φc hc hne hre
  rcases F with ⟨hlt, ⟨u, hu, hAu⟩, hmax⟩ | ⟨hlt, ⟨u, hu, hAu⟩, hmin⟩
  · refine ⟨u, ⟨hu.1, hu.2.le⟩, 0, by simp [hAu, htp], fun t' ht' => ?_⟩
    by_contra hno
    push_neg at hno
    obtain ⟨v, hv, y', hAv, hup, -⟩ := k2 A hA u ⟨hu.1, hu.2.trans hTI.2⟩ tp hAu
      ⟨u - t', by linarith, fun t ht => hno t ⟨by linarith [ht.1], ht.2⟩⟩ (T - u) (by linarith [hu.2])
    have h1 := hmax v ⟨by linarith [hu.1, hv.1], by linarith [hv.2]⟩ y' hAv
    linarith [hup hlt]
  · refine ⟨u, ⟨hu.1, hu.2.le⟩, -1, ?_, fun t' ht' => ?_⟩
    · rw [hAu, htp]
      congr 1
      push_cast
      ring
    by_contra hno
    push_neg at hno
    obtain ⟨v, hv, y', hAv, -, hdn⟩ := k2 A hA u ⟨hu.1, hu.2.trans hTI.2⟩ (tp - fullTurn) hAu
      ⟨u - t', by linarith, fun t ht => hno t ⟨by linarith [ht.1], ht.2⟩⟩ (T - u) (by linarith [hu.2])
    have h1 := hmin v ⟨by linarith [hu.1, hv.1], by linarith [hv.2]⟩ y' hAv
    linarith [hdn (by linarith)]

end IGBlueprint.Root79Line2
