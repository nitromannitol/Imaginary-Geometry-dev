import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N30_1SurveyGeometry

/-! The actual level selected by a live ray cursor retains its generated
geometry, the simple logarithmic past, and enclosing loops. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1SelectedCut

/-- A live cut selects a level containing that time. -/
theorem selected_level_live {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T) :
    T ≤ Ray.endTime U γ (sInf {n | T ≤ Ray.endTime U γ n}) := by
  exact Nat.sInf_mem (s := {n | T ≤ Ray.endTime U γ n}) h

/-- Generation passes from every compact-exit level to the actual
frozen representative of each live cut. -/
theorem atClock_geometricTo {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T)
    (hgeo : ∀ n, (γ n).geometricTo (Ray.endTime U γ n)) : (Ray.atClock U γ T).geometricTo T :=
  N30_1PastGeometry.geometricTo_absolute (hgeo _) (selected_level_live h)

/-- The compact selected past has a simple continuous logarithmic lift
if the compact-exit levels have the ordinary geometry of Section 23. -/
theorem atClock_simpleLiftTo {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T)
    (hlog : ∀ n, (γ n).simpleLiftTo (Ray.endTime U γ n)) : (Ray.atClock U γ T).simpleLiftTo T := by
  let n := sInf {n | T ≤ Ray.endTime U γ n}
  have hn : T ≤ Ray.endTime U γ n := selected_level_live h
  obtain ⟨w,hwc,hwi,hw⟩ := hlog n
  refine ⟨w,hwc.mono (Iic_subset_Iic.2 hn),hwi.mono (Iic_subset_Iic.2 hn),?_⟩
  intro t ht
  change Complex.exp (w t) = (γ n).η (min T t)
  rw [min_eq_right ht]
  exact hw t (ht.trans hn)

/-- A selected compact prefix of an ordinary simple traversal is
injective and misses the seed at all positive times. -/
theorem atClock_simple_past {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T)
    (hsimple : ∀ n, InjOn (γ n).η (Iic (Ray.endTime U γ n)))
    (hseed : ∀ n t, t ≤ Ray.endTime U γ n → (γ n).η t ≠ 0) :
    InjOn (Ray.atClock U γ T).η (Iic T) ∧ ∀ t ≤ T, (Ray.atClock U γ T).η t ≠ 0 := by
  let n := sInf {n | T ≤ Ray.endTime U γ n}
  have hn : T ≤ Ray.endTime U γ n := selected_level_live h
  constructor
  · intro u hu v hv he
    change (γ n).η (min T u) = (γ n).η (min T v) at he
    rw [min_eq_right hu,min_eq_right hv] at he
    exact hsimple n (hu.trans hn) (hv.trans hn) he
  · intro t ht
    change (γ n).η (min T t) ≠ 0
    rw [min_eq_right ht]
    exact hseed n t (ht.trans hn)

/-- A loop closing in the past is preserved exactly by absolute
stopping at a later time. -/
theorem closes_absolute {e : PlaneRay} {u v T : ℝ} (hv : v ≤ T) (hc : e.closes u v) :
    (e.absolute T).closes u v := by
  have he : EqOn (e.absolute T).η e.η (Iic v) := by
    intro t ht
    change e.η (min T t) = e.η t
    rw [min_eq_right (ht.trans hv)]
  have hIcc : EqOn (e.absolute T).η e.η (Icc u v) := he.mono Icc_subset_Iic_self
  have hIco : EqOn (e.absolute T).η e.η (Ico u v) := he.mono (Ico_subset_Icc_self.trans Icc_subset_Iic_self)
  have hTrace : (e.absolute T).trace v = e.trace v := by
    unfold PlaneRay.trace
    rw [he.image_eq]
  obtain ⟨huv,heq,hi,hzero,hbound,hdom⟩ := hc
  refine ⟨huv,by rw [he huv.le,he (mem_Iic.2 le_rfl)]; exact heq,?_ ,?_ ,?_ ,?_⟩
  · intro x hx y hy hxy
    rw [hIco hx,hIco hy] at hxy
    exact hi hx hy hxy
  · simpa only [hIcc.image_eq] using hzero
  · simpa only [hIcc.image_eq] using hbound
  · change unboundedComp ((e.absolute T).trace v) = _
    rw [hTrace,hIcc.image_eq]
    exact hdom

/-- Arbitrarily early loop closures survive the actual selected cut. -/
theorem atClock_early_loops {U : Window} {γ : Ray} {T : ℝ} (h : Ray.live U γ T)
    (hloop : ∀ n S, ∃ u v : ℝ, u < v ∧ v ≤ S ∧ (γ n).closes u v) :
    ∀ S, ∃ u v : ℝ, u < v ∧ v ≤ S ∧ (Ray.atClock U γ T).closes u v := by
  intro S
  obtain ⟨u,v,huv,hv,hc⟩ := hloop (sInf {n | T ≤ Ray.endTime U γ n}) (min S T)
  exact ⟨u,v,huv,hv.trans (min_le_left _ _),closes_absolute (hv.trans (min_le_right _ _)) hc⟩

/-- The coordinate translation defining the centered window is exact,
including the full-plane case. -/
theorem mem_around_iff {U : Window} {z w : ℂ} : w ∈ points (around U z) ↔ w+z ∈ points U := by
  by_cases hU : U = ⊤
  · subst U
    simp [around,points]
  · have ho : IsOpen ((· + z) ⁻¹' points U) := U.2.preimage (continuous_id.add continuous_const)
    unfold around
    rw [if_neg hU]
    change w ∈ interior ((· + z) ⁻¹' points U) ↔ w + z ∈ points U
    rw [ho.interior_eq]
    rfl

/-- The physical record is in the ambient domain whenever the selected
centered compact-exit trace is in its centered window. -/
theorem front_inside {U : Window} {z : ℂ} {γ : Ray} {T : ℝ} (h : Ray.live (around U z) γ T)
    (hgeo : ∀ n, (γ n).geometricTo (Ray.endTime (around U z) γ n))
    (htrace : ∀ n, (γ n).trace (Ray.endTime (around U z) γ n) ⊆ points (around U z)) :
    (Ray.front U z γ T).finiteTrace ⊆ points U := by
  let n := sInf {n | T ≤ Ray.endTime (around U z) γ n}
  have hn : T ≤ Ray.endTime (around U z) γ n := selected_level_live h
  unfold Ray.front
  rw [N30_1RayPrefix.finiteTrace_prefixTo_map (atClock_geometricTo h hgeo)]
  intro w hw
  rcases hw with rfl | ⟨t,ht,rfl⟩
  · simpa only [zero_add] using mem_around_iff.1 (htrace n (mem_insert _ _))
  · change (γ n).η (min T t)+z ∈ points U
    rw [min_eq_right ht]
    exact mem_around_iff.1 (htrace n (Or.inr ⟨t,ht.trans hn,rfl⟩))

end IGBlueprint.Lib.N30_1SelectedCut
