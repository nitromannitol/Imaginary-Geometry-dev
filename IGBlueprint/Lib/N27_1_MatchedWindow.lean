import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_IntervalData
import IGBlueprint.Lib.N27_1_RoomArc
import IGBlueprint.Lib.N27_1_RetainedDisk
import IGBlueprint.Lib.N27_1_RealLanding
import IGBlueprint.Lib.N27_1_CommonRadii
import IGBlueprint.Lib.N27_1_PairedInside
import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_WallReady
import IGBlueprint.Lib.N27_1_WallOrder
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

/-- IG 27.1 item 3: one observation carries the chart, the word, the landings and the positive mass. -/
theorem matchedWindow {k : ℝ} (hk : flowing k) : I3 k := by
  intro i s e r y f a hr d hd M m
  intro V w hv he hg hm hp
  obtain ⟨hb,I,hI,hz,hy,hcol⟩ := intervalData hk hr hv he hg hm hp
  obtain ⟨c,hc,h0,h1,ht⟩ := roomArc hr
  have hsave := hr
  obtain ⟨hrs,_,_,_,_,_,_,_,_,_,_,_,_,_,hbank,_⟩ := hr
  obtain ⟨hside,hdf,hif,hmap,hflank,_⟩ := hbank
  have hne := wallPoint_ne hside
  obtain ⟨obs,ho,htube,hball,hdisk⟩ := retainedDisk hc h0 h1 hne ht hI hz hy a
  obtain ⟨b,hb0,hle,hY,hsub,hrec,hlaunch⟩ :=
    commonRadii hne ho hball (realLanding (d:=d) (e:=e) (k:=k) (i:=i) (s:=s) (r:=r)
      (y:=y) (f:=f) (a:=a) hsave hd)
  have hpos := pairedInside hk hside hb0 hle hc h0 h1 htube
  have hoSave := ho
  obtain ⟨hreg,hcc,hH,hs0,hsy,hct,_⟩ := ho
  have hmap' : MapsTo f IGBlueprint.H (points (cutResidual WallU r)) := by
    rw [← hrs] at hmap
    exact hmap
  obtain ⟨_,hfit,hmatched,_⟩ := MatchedObs (obs:=obs) hside hv hdf hif hmap' hflank.1 hm hb
    hreg hcc hH hs0 hsy (fun u hu => hcol u (hct hu))
  exact ⟨obs,I,Ioo (y-b) (y+b),hoSave,hfit,hmatched,(WallReady (k:=k) hside).1,
    isOpen_Ioo,hY,hsub,hrec,hlaunch,hdisk,hpos⟩

end IGBlueprint.Lib.N27_1.Q025
