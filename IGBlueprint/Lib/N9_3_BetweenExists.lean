import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_ComposeImage
import IGBlueprint.Lib.N9_3_FullPocket
import IGBlueprint.Lib.N9_3_ShieldOrder
import IGBlueprint.Lib.N9_3_PullShield

set_option autoImplicit false

/-! 9.3/53. A between chart exists. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem BetweenExists {M : Curve} {W : Walks} (hm : Middle M)
    (hl : SafeWalks .left M W.1) (hr : SafeWalks .right M W.2) :
    ∃ (U : Region) (f : SphereMap), U ⊆ half ∧
      IsBetween (shield W.1) (shield W.2) U f := by
  obtain ⟨hLh, hLs, hLr, hRh, hRs, hRU, hRL⟩ := ShieldOrder hm hl hr
  set L := shield W.1
  set R := shield W.2
  have hLp := FullPocket (s := .right) hLh hLs hLr
  dsimp only at hLp
  obtain ⟨hf, hfU, hfr, hfl⟩ := hLp
  have hfl' : bank (incident L Side.right.sign).chart .left = L.openTrace := hfl
  set f := (incident L Side.right.sign).chart
  set U := onSphere (incident L Side.right.sign).dom
  obtain ⟨S, hSh, hSs, hSd, hSR⟩ := PullShield hf hRh hRs hRU (by rw [hfl']; exact hRL)
  have hSp := FullPocket (s := .left) hSh hSs hSd
  dsimp only at hSp
  obtain ⟨hg, hgV, hgl, hgr⟩ := hSp
  have hgr' : bank (incident S Side.left.sign).chart .right = S.openTrace := hgr
  set g := (incident S Side.left.sign).chart
  set V := onSphere (incident S Side.left.sign).dom
  have hgm : MapsTo g (closure half) (closure half) := by
    intro z hz
    have h : g z ∈ closure V := by rw [← (StripEdges hg).1]; exact mem_image_of_mem g hz
    exact closure_mono hgV h
  have h := ComposeImage (f := f) (g := g) hf.1.1 hfU hg.1.1 hgV hgm
  refine ⟨f '' V, f ∘ g, h.2, ⟨⟨h.1, ?_, ?_⟩, hf.2.comp hg.2 hgm⟩, ?_, ?_, ?_, ?_⟩
  · show f (g (pt 0)) = L.start
    rw [hg.1.2.1, hf.1.2.1, hLh.1]
  · show f (g pole) = L.finish
    rw [hg.1.2.2, hf.1.2.2, hLh.2.1]
  · rw [hRh.1, hLh.1]
  · rw [hRh.2.1, hLh.2.1]
  · show (f ∘ g) '' Side.left.physicalRay = L.openTrace
    rw [image_comp]
    change f '' bank g .left = L.openTrace
    rw [hgl]
    exact hfl'
  · show (f ∘ g) '' Side.right.physicalRay = R.openTrace
    rw [image_comp]
    change f '' bank g .right = R.openTrace
    rw [hgr']
    exact hSR

end IGBlueprint.Lib.N9_3
