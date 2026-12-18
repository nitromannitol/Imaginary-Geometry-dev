import IGBlueprint.Lib.N14_1MatchingTransition
import IGBlueprint.Lib.N14_1PocketFieldTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- The actual two normalized pocket launches at four can be compared on a
single nested cap in the first pocket's coordinates. The two input fields
may be arbitrary full fields agreeing in the common physical neighborhood.
The pocket words are the actual ordered legal readings of their holders. -/
theorem exists_actual_pocket_launch_at_four {c d : Curve} {p q : Pocket}
    (hc : N4_5I.Good c) (hd : N4_5I.Good d) (hp : p.ofChord c) (hq : q.ofChord d)
    (hs : p.side = q.side) (havc : Disjoint c.realTrace p.side.ray) (havd : Disjoint d.realTrace q.side.ray)
    {w v u u' : Word} (hu : u.legal) (hu' : u'.legal)
    (hread : p.readsWord w u 0) (hread' : q.readsWord v u' 0)
    (hwv : ∀ s, w.cum s 0 = v.cum s 0)
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (htrace : c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r) :
    let F := InverseOn q.chart (closure half) ∘ p.chart
    ∃ η > 0, ∃ a : ℂ → ℝ, let N := N6_3Nest.semiNest η
      N.valid ∧ (N37_3.idLaunch u).valid N ∧ (⟨u',F,a⟩ : Launch).valid N ∧
      (N37_3.idLaunch u).matchesOn N 4 ⟨u',F,a⟩ ∧
      ∀ h h' : HField, restrictField (hCap β) h = restrictField (hCap β) h' →
        (N37_3.idLaunch u).localField N 4 (p.inPocket 4 h) =
          (⟨u',F,a⟩ : Launch).localField N 4 (q.inPocket 4 h') := by
  intro F
  have hpf := first_last hc.1 hc.2.1 hc.2.2.1 hp havc
  have hqf := first_last hd.1 hd.2.1 hd.2.2.1 hq havd
  have hp0 : p.entry = pt 0 := by unfold Pocket.entry; rw [hp.2.2.2.2.1.1.2.1,hpf.1,hc.2.1]
  have hq0 : q.entry = pt 0 := by unfold Pocket.entry; rw [hq.2.2.2.2.1.1.2.1,hqf.1,hd.2.1]
  have hp1 : p.exit = pole := by unfold Pocket.exit; rw [hp.2.2.2.2.1.1.2.2,hpf.2,hc.2.2.1]
  have hq1 : q.exit = pole := by unfold Pocket.exit; rw [hq.2.2.2.2.1.1.2.2,hqf.2,hd.2.2.1]
  have hbase : p.base = q.base := by rw [base_eq hc havc hp rfl,base_eq hd havd hq rfl,hs]
  have hOpen : IsOpen (pt '' ball (0 : ℂ) β) := N6_3Nest.isOpen_pt_image isOpen_ball
  obtain ⟨r₀,hr₀,hB⟩ := Metric.isOpen_iff.1 hOpen (pt 0) ⟨0,mem_ball_self hβ,rfl⟩
  let r' := min r r₀
  have hr' : 0 < r' := lt_min hr hr₀
  have htr' : c.trace ∩ ball (pt 0) r' = d.trace ∩ ball (pt 0) r' := by
    have hsmall := ball_subset_ball (x := pt 0) (min_le_left r r₀)
    exact Subset.antisymm (fun z hz => ⟨(htrace ▸ (show z ∈ c.trace ∩ ball (pt 0) r from ⟨hz.1,hsmall hz.2⟩)).1,hz.2⟩)
      (fun z hz => ⟨(htrace.symm ▸ (show z ∈ d.trace ∩ ball (pt 0) r from ⟨hz.1,hsmall hz.2⟩)).1,hz.2⟩)
  obtain ⟨ρ₀,hρ₀,hcap₀⟩ := exists_common_pocket_cap hp hq hp0 hbase hr' htr'
  obtain ⟨σ,hσ,hsmall₀⟩ := exists_small_pocket_chart_cap hp hp0 hr'
  let ρ := min ρ₀ σ
  have hρ : 0 < ρ := lt_min hρ₀ hσ
  have hmono (a b : ℝ) (h : a ≤ b) : halfDisk a ⊆ halfDisk b := fun z hz => ⟨hz.1,ball_subset_ball h hz.2⟩
  have hcap : localCoord p.chart '' halfDisk ρ ⊆ points q.dom :=
    (image_mono (hmono ρ ρ₀ (min_le_left _ _))).trans hcap₀
  have hsmall : MapsTo p.chart (closure (pt '' halfDisk ρ)) (ball (pt 0) r') :=
    hsmall₀.mono_left (closure_mono (image_mono (hmono ρ σ (min_le_right _ _))))
  obtain ⟨hFcont,hFinj,hFmaps,hFS,hF0,hFpole,hFdiff,hFrestore⟩ :=
    pocket_transition_of_cap hp hq hρ hcap (hp0.trans hq0.symm) (hp1.trans hq1.symm)
  obtain ⟨δ,hδ,hδρ,a,ha,halim⟩ := exists_calibrated_pocket_transition hc hd hp hq hs havc havd hρ htr' hcap hsmall
  have hray (side : Side) (x : ℝ) (hx : x ∈ Icc (-ρ) ρ) (hxr : x ∈ side.ray) :
      ∃ y ∈ side.ray, F (realPt x) = realPt y :=
    pocket_transition_preserves_ray hc hd hp hq hs havc havd hρ htr' hcap hsmall hx hxr
  have hwords := pocket_initial_cums_match hp hq hp0 hq0 hs hread hread' hwv
  obtain ⟨η,hη,hηδ,hN,hA,hC,hmatch⟩ := exists_matching_transition_launch hu hu' hwords 4
    hρ hδ hδρ.le hFcont hFinj hFS hF0 hFpole hFdiff hray ha halim
  let N := N6_3Nest.semiNest η
  let V := N.middle.inside
  have hV : points V = halfDisk (2*η) := by
    change interior (halfDisk (2*η)) = _
    exact (N26_2.isOpen_halfDisk _).interior_eq
  have hVH : points V ⊆ H := by rw [hV]; exact fun z hz => hz.1
  have hVρ : points V ⊆ halfDisk ρ := by
    rw [hV]
    exact hmono _ _ (by linarith [hηδ,hδρ])
  have hVK : pt '' points V ⊆ closure (pt '' halfDisk ρ) := (image_mono hVρ).trans subset_closure
  have hM : hCap β ≤ hWin := N37_3.inside_le_hWin (N6_3Nest.semiCap_valid hβ)
  have himage : MapsTo (localCoord p.chart) (points V) (points (hCap β)) := by
    intro z hz
    have hzB := hsmall (hVK (show pt z ∈ pt '' points V from ⟨z,hz,rfl⟩))
    obtain ⟨u,hu,he⟩ := hB (ball_subset_ball (min_le_right r r₀) hzB)
    have hloc : localCoord p.chart z = u := by change value (p.chart (pt z)) = u; rw [← he]; rfl
    change localCoord p.chart z ∈ interior (halfDisk β)
    rw [(N26_2.isOpen_halfDisk β).interior_eq]
    exact ⟨(N4_5J.pocket_facts hp).2.1 (hVH hz),by rw [hloc]; exact hu⟩
  refine ⟨η,hη,a,hN,hA,hC,hmatch,?_⟩
  intro h h' hfield
  exact pocket_field_agreement_at_four hp hq hM hVH himage (hFdiff.mono hVρ)
    (hFinj.mono hVK) (hFS.mono_left (image_mono hVρ)) (hFrestore.mono hVK) a hfield

end IGBlueprint.Lib.N14_1
