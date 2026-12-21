import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Adjacent compact exit times are strictly increasing. All three marks
of the absolute record agree before the earlier exit. The strictness is
from compact nesting and continuity at the first exit. -/
theorem adjacent_strict_record {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n)) (i : ℕ) :
    Ray.endTime U γ i<Ray.endTime U γ (i+1) ∧
      ∀ t≤Ray.endTime U γ i,(γ i).absolute t=(γ (i+1)).absolute t := by
  let V := exhauster U i
  let O := exhauster U (i+1)
  let e := γ (i+1)
  let T := Ray.endTime U γ i
  let T' := Ray.endTime U γ (i+1)
  have hc := N22_1.continuous_stopped_plane (hC (i+1)).1 (hAd (i+1))
  have hclip := N22_1.stoppedAt_restrict (hEx.1 i).1.1
    (subset_closure.trans (hEx.1 i).2.2) (hC (i+1)).1 hc.1.2 (hAd (i+1)).1.1
  have htime : T=e.exitTime V := by
    change (γ i).exitTime V=e.exitTime V
    rw [←(hC i).2]
    exact hclip.2.1
  have hle : T≤T' := htime.symm ▸ hclip.1
  have hrec (t : ℝ) (ht : t≤T) : (γ i).absolute t=e.absolute t := by
    rw [←(hC i).2]
    change (e.absolute (e.exitTime V)).absolute t=e.absolute t
    rw [N22_1.absolute_absolute,min_eq_right (htime ▸ ht)]
  refine ⟨lt_of_le_of_ne hle ?_,hrec⟩
  intro hEq
  change T=T' at hEq
  have hcont := N22_1.continuous_stopped_plane (hC i).1 (hAd i)
  have hFront : (γ i).η T∈closure (points V) := by
    apply mem_closure_of_tendsto (f:= (γ i).η) (b:=𝓝[<] T)
    · exact hcont.1.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hC i).1.2.1 s hs
  have hinside : (γ i).η T∈points O := (hEx.1 i).2.2 hFront
  have hpoint : (γ i).η T=e.η T := by
    have he := congrArg (fun a : PlaneRay=>a.η T) (hrec T le_rfl)
    simpa [PlaneRay.absolute] using he
  have hOut : e.η T'∉points O := (hC (i+1)).1.1
  exact hOut (by rw [←hEq,←hpoint]; exact hinside)

/-- Agreement of the full absolute stopped record through the earlier
exit propagates along the countable exhaustion. -/
theorem ordered_absolute_record {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n)) {i j : ℕ} (hij : i≤j) :
    Ray.endTime U γ i≤Ray.endTime U γ j ∧
      ∀ t≤Ray.endTime U γ i,(γ i).absolute t=(γ j).absolute t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ⟨le_rfl,fun _ _=>rfl⟩
  | succ d ih =>
    obtain ⟨hE,hRead⟩ := adjacent_strict_record hEx hC hAd (i+d)
    have hprev := ih (by omega)
    refine ⟨hprev.1.trans hE.le,fun t ht=>?_⟩
    exact (hprev.2 t ht).trans (hRead t (ht.trans hprev.1))

/-- The whole stopped record, not just the tip, at an earlier live
cursor is the cut of the later selected representative. -/
theorem atClock_absolute_eq {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    {s T : ℝ} (hsT : s≤T) (hT : Ray.live U γ T) :
    (Ray.atClock U γ T).absolute s=Ray.atClock U γ s := by
  let j := sInf {n | T≤Ray.endTime U γ n}
  let i := sInf {n | s≤Ray.endTime U γ n}
  have hj : T≤Ray.endTime U γ j := Nat.sInf_mem hT
  have hs : Ray.live U γ s := ⟨j,hsT.trans hj⟩
  have hi : s≤Ray.endTime U γ i := Nat.sInf_mem hs
  have hij : i≤j := Nat.sInf_le (s:={n | s≤Ray.endTime U γ n}) (hsT.trans hj)
  change ((γ j).absolute T).absolute s=(γ i).absolute s
  rw [N22_1.absolute_absolute,min_eq_right hsT]
  exact ((ordered_absolute_record hEx hC hAd hij).2 s hi).symm

/-- Every point on the live clock is actually inside the open domain.
Use the next compact exit to avoid treating the selected level's
boundary point as a terminal original-boundary contact. -/
theorem live_point_mem {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    {t : ℝ} (ht : Ray.live U γ t) :
    (Ray.atClock U γ t).η t∈points U := by
  let i := sInf {n | t≤Ray.endTime U γ n}
  have hi : t≤Ray.endTime U γ i := Nat.sInf_mem ht
  obtain ⟨hE,hRead⟩ := adjacent_strict_record hEx hC hAd i
  have hinside := (hC (i+1)).1.2.1 t (hi.trans_lt hE)
  have hpoint := congrArg (fun a : PlaneRay=>a.η t) (hRead t hi)
  simp only [PlaneRay.absolute,Function.comp_apply,min_self] at hpoint
  change ((γ i).absolute t).η t∈points U
  change (γ i).η (min t t)∈points U
  rw [min_self,hpoint]
  exact (subset_closure.trans (hEx.1 (i+1)).1.2.2.2) hinside

/-- Every selected representative has the genuine geometric equations
through its selected live clock. -/
theorem atClock_geometric {U : Window} {γ : Ray}
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    {t : ℝ} (ht : Ray.live U γ t) : (Ray.atClock U γ t).geometricTo t :=
  N30_1PastGeometry.geometricTo_absolute (hAd _).1 (Nat.sInf_mem ht)

end IGBlueprint.Lib.N25_6
