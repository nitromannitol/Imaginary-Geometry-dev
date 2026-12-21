import IGBlueprint.Lib.N22_1Clip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

theorem exitTime_absolute_of_first {e : PlaneRay} {V : Window} {s t : ℝ}
    (hst : t ≤ s) (hhit : e.η t∉points V) (hprev : ∀ u < t,e.η u∈points V) :
    (e.absolute s).exitTime V=t := by
  have ht : t∈{u | (e.absolute s).η u∉points V} := by simpa [PlaneRay.absolute,min_eq_right hst] using hhit
  have hb : ∀ u∈{u | (e.absolute s).η u∉points V}, t ≤ u := by
    intro u hu
    by_contra! hlt
    exact hu (by simpa [PlaneRay.absolute,min_eq_right (hlt.le.trans hst)] using hprev u hlt)
  exact le_antisymm (csInf_le ⟨t,hb⟩ ht) (le_csInf ⟨t,ht⟩ hb)

theorem exitRay_nested {e : PlaneRay} {V O W : Window}
    (hV : 0∈points V) (hO : 0∈points O) (hVO : points V⊆points O) (hOW : points O⊆points W)
    (he : e.stoppedAt W) (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) :
    (e.exitRay O).exitRay V=e.exitRay V := by
  obtain ⟨htV,hTV,hVstop⟩ := stoppedAt_restrict hV (hVO.trans hOW) he hc h0
  obtain ⟨htO,hTO,hOstop⟩ := stoppedAt_restrict hO hOW he hc h0
  have hhitV : e.η (e.exitTime V)∉points V := by
    have hh := hVstop.1
    change (e.exitRay V).η ((e.exitRay V).exitTime V)∉points V at hh
    rw [hTV] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have hprevV (s : ℝ) (hs : s<e.exitTime V) : e.η s∈points V := by
    have hh := hVstop.2.1 s (by rwa [hTV])
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hs.le] using hh
  have hhitO : e.η (e.exitTime O)∉points O := by
    have hh := hOstop.1
    change (e.exitRay O).η ((e.exitRay O).exitTime O)∉points O at hh
    rw [hTO] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have ht : e.exitTime V≤e.exitTime O := by
    by_contra! hn
    exact hhitO (hVO (hprevV _ hn))
  have htime : (e.exitRay O).exitTime V=e.exitTime V := exitTime_absolute_of_first ht hhitV hprevV
  change (e.exitRay O).absolute ((e.exitRay O).exitTime V)=e.exitRay V
  rw [htime]
  simp only [PlaneRay.exitRay,absolute_absolute,min_eq_right ht]

end IGBlueprint.Lib.N22_1
