import IGBlueprint.Lib.N28_2MappedTrialLanding
import IGBlueprint.Lib.N28_2FreshVisit
import IGBlueprint.Lib.N28_2LiveClock
import IGBlueprint.Lib.N28_2TrialMerger

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The seed separation argument for a unique earlier visit also
applies at an arbitrary prescribed ordinary physical helper seed. -/
theorem fresh_of_translated_unique_past_visit {e : PlaneRay} {a : Passage}
    {s : ℝ} {z : ℂ}
    (hg : e.geometricTo s) (hne : e.η s≠0) (ha : a.localArc s)
    (hpos : ∀ t≤s,a.pos t=e.η t+z)
    (hunique : ∀ t<s,e.η t≠e.η s) : a.fresh s := by
  obtain ⟨d,hd,hI,_,_,_⟩ := ha
  have hsI : s∈a.I := hI ⟨by linarith,by linarith⟩
  refine ⟨ha,⟨hsI,le_rfl⟩,?_⟩
  intro N hN
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsingle (t : ℝ) (ht : t≤s) (he : e.η t=e.η s) : t=s := by
    rcases ht.lt_or_eq with h|h
    · exact False.elim (hunique t h he)
    · exact h
  obtain ⟨ε,hε,_,hclear⟩ := exists_single_visit_disk hg le_rfl hδ hne hsingle
  rw [hpos s le_rfl]
  intro hclos
  obtain ⟨w,hw,⟨t,ht,rfl⟩⟩ := mem_closure_iff.1 hclos
    (ball (e.η s+z) ε) isOpen_ball (mem_ball_self hε)
  have htδ : t∉Ioo (s-δ) (s+δ) := by
    intro h
    apply ht.2
    apply hball
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  apply hclear t ht.1.2 htδ
  apply ball_subset_closedBall
  rw [hpos t ht.1.2,mem_ball,dist_add_right] at hw
  exact hw

/-- The endpoint of the confined mapped wall trial is a fresh
actual ordinary helper visit. Its entire incoming history is
disjoint from the receiver's stopped history, so this is the
literal firstAt contact used by the original two-opening rule. -/
theorem mapped_wall_first_contact {V : Window} {z : ℂ} {β : ℝ} {b : Ray}
    (p : Seed) {a : Passage} {s T t : ℝ} {A : Set ℂ}
    (hE : Exhausts (around V z) (exhauster (around V z)))
    (hb : Ray.consistent (exhauster (around V z)) b)
    (hgb : ∀ n,(b n).geometricTo (Ray.endTime (around V z) b n))
    (hlb : ∀ n,(b n).simpleLiftTo (Ray.endTime (around V z) b n))
    {j : ℕ} (ht : t<Ray.endTime (around V z) b j)
    (hA0 : 0∈A) (hEnd : (b j).η t∉A)
    (hPrefix : ∀ u<t,(b j).η u∈A)
    (hArc : (Passage.fromRay V z b p β 0).localArc t)
    (hT : T∈a.I) (hsT : s<T) (hs : a.isolatedIn (a.I∩Iic T) s)
    (hMeet : a.pos s=(b j).η t+z)
    (hAvoid : Disjoint ((fun w=>w+z) '' A) (a.pos '' (a.I∩Iic T))) :
    a.firstAt (Passage.fromRay V z b p β 0) T s t := by
  let c := Passage.fromRay V z b p β 0
  have hMon (n : ℕ) : points (exhauster (around V z) n)⊆points (exhauster (around V z) (n+1)) :=
    subset_closure.trans (hE.1 n).2.2
  have hPos (u : ℝ) (hu : u≤t) : c.pos u=(b j).η u+z := by
    have hLive : Ray.live (around V z) b u := ⟨j,hu.trans ht.le⟩
    rw [passage_pos_live 0 hgb hlb hLive,Ray.atPoint,
      selected_absolute_exit hMon hb (hu.trans ht.le)]
    simp [PlaneRay.absolute]
  have hGeo := N30_1PastGeometry.geometricTo_mono (hgb j) ht.le
  have hFresh := fresh_of_translated_unique_past_visit hGeo
    (fun he=>hEnd (he.symm ▸ hA0)) hArc hPos
    (fun u hu hEq=>hEnd (hEq ▸ hPrefix u hu))
  refine ⟨hT,hsT,hs,hFresh,hMeet.trans (hPos t le_rfl).symm,?_⟩
  apply disjoint_left.2
  rintro w ⟨u,hu,rfl⟩ hHit
  exact disjoint_left.1 hAvoid ⟨(b j).η u,hPrefix u hu.2,(hPos u hu.2.le).symm⟩ hHit

end IGBlueprint.Lib.N28_2
