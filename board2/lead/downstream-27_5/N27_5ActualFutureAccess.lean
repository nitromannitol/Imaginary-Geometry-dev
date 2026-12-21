import IGBlueprint.Lib.N27_5DistinctAccess
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N20_2Acc

/-! A genuine fresh postcut compact interval has its actual inward
radial restart in the punctured disk. Its disk coordinates approach
the real driver access, and their exterior-chart image is exactly
the original physical continuation. This uses finite generatedness,
so it applies to the same compact exit selected by the survey. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Classical

namespace IGBlueprint.Lib.N27_5ActualFutureAccess
open N21_3 N22_1 N27_5LiveHistory N27_5SampleLiveLog N27_5FreshDisks

/-- The inward restart tip lies strictly inside the punctured disk
whenever its physical image avoids the actual compact past. -/
theorem inward_tip_punctured {e : PlaneRay} {q T : ℝ} (h : e.geometricTo T)
    (hq : q≤T) {u : ℝ≥0} (hu : q+(u:ℝ)≤T) (hK : IsCompact (e.trace q))
    (hNew : e.η (q+u)∉e.trace q) : (e.inward q).tip u∈D \ {0} := by
  have hqG := h.2.2.2 q hq
  have hStep := hqG.2.2.2 u hu
  have hf := hqG.2.1.1
  have hCl : (e.inward q).tip u∈closure D :=
    closure_mono (fun _ hz=>RadSew.radialDomain_subset_D hz) (N20_2.radialTip_mem_closure hStep.1)
  have hD : (e.inward q).tip u∈D := by
    by_contra hn
    have hNorm : ‖(e.inward q).tip u‖=1 := by
      have hLe := mem_closedBall_zero_iff.1 (by rwa [closure_ball _ one_ne_zero] at hCl)
      have hGe : 1≤‖(e.inward q).tip u‖ := le_of_not_gt (fun hh=>hn (mem_ball_zero_iff.2 hh))
      exact le_antisymm hLe hGe
    have hCircle : pt ((e.inward q).tip u)∈unitCircle := ⟨_,mem_sphere_zero_iff_norm.2 hNorm,rfl⟩
    have hComp : IsComp (pt '' e.trace q)ᶜ (unboundedComp (e.trace q)) :=
      ⟨pole,fun ⟨w,_,hw⟩=>OnePoint.coe_ne_infty w hw,rfl⟩
    obtain ⟨y,hy,hyEq⟩ := ArcNonconstancy.mapsTo_of_isComp
      (hK.image OnePoint.continuous_coe).isClosed hComp hf.1 hCircle
    rw [hStep.2.1] at hyEq
    exact hNew (OnePoint.coe_injective hyEq ▸ hy)
  refine ⟨hD,?_⟩
  intro hZero
  have hEq := hStep.2.1
  change (e.inward q).tip u=0 at hZero
  rw [hZero,hf.2.1] at hEq
  exact OnePoint.coe_ne_infty _ hEq.symm

/-- On a finite genuine continuation, the original inward parameter
has its full limit at the actual starting driver access. -/
theorem inward_tendsto {e : PlaneRay} {q T : ℝ} (h : e.geometricTo T) (hq : q<T) :
    Tendsto (fun t : ℝ=>(e.inward q).tip t.toNNReal) (𝓝[>] (0:ℝ)) (𝓝 (cis (e.w q))) := by
  have hqG := h.2.2.2 q hq.le
  have hGen0 := (hqG.2.2.2 0 (by simpa using hq.le)).1
  have hZero : (e.inward q).tip 0=cis (e.w q) := by
    change radialTip (e.inward q).W 0=cis (e.w q)
    rw [N20_2.radialTip_time_zero hGen0]
    simp [PlaneRay.inward]
  let d (t : ℝ) := (e.inward q).tip t.toNNReal
  have hC : ContinuousOn d (Icc 0 (T-q)) := by
    apply hqG.2.2.1.comp continuous_real_toNNReal.continuousOn
    intro u hu
    change q+(u.toNNReal:ℝ)≤T
    rw [Real.coe_toNNReal _ hu.1]
    linarith [hu.2]
  have hT : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 (d 0)) :=
    (hC 0 ⟨le_rfl,sub_nonneg.2 hq.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT (sub_pos.2 hq)) (fun _ hu=>⟨hu.1.le,hu.2⟩))
  simpa [d,hZero] using hT

/-- The actual future disk access and all of its physical positions
are read from the same proper maximal sample and same rational cut.
The cut's own external inverse is that of the original clipped
record, rather than a different whole-plane sample. -/
theorem actual_future_access {W : Window} {z : ℂ} {γ : Ray} (k θ : ℝ)
    (hL : LiveLogGood (around W z) γ) (hH : LiveHistoryGood (around W z) γ)
    (hGeo : ∀ n,(γ n).geometricTo (Ray.endTime (around W z) γ n))
    {q v : ℝ} (hFr : (Passage.ray W z γ k θ).freshInterval q v) :
    let e := Ray.atClock (around W z) γ q
    ∃ d : ℝ→ℂ,
      Tendsto d (𝓝[>] (0:ℝ)) (𝓝 (cis (e.w q))) ∧
      (∀ u∈Ioc 0 (v-q),d u∈D \ {0} ∧
        chart (e.inv q) (d u)+z=(Passage.ray W z γ k θ).pos (q+u)) ∧
      e.inv q (pt (cis (e.w q)))=pt ((Passage.ray W z γ k θ).pos q-z) := by
  intro e
  let A := Passage.ray W z γ k θ
  let E := Ray.atClock (around W z) γ v
  have hV := hFr.2.1 ⟨hFr.1.le,le_rfl⟩
  have hQ := hFr.2.1 ⟨le_rfl,hFr.1.le⟩
  have hVlevel : v≤Ray.endTime (around W z) γ (sInf {n | v≤Ray.endTime (around W z) γ n}) :=
    Nat.sInf_mem (s:={n | v≤Ray.endTime (around W z) γ n}) hV
  have hG : E.geometricTo v := N30_1PastGeometry.geometricTo_absolute (hGeo _) hVlevel
  obtain ⟨hc,h0,hC⟩ := hH v hV
  have hE : e=E.absolute q := (hC q hFr.1.le).2
  have hTrace : e.trace q=E.trace q := by rw [hE,trace_absolute,min_self]
  have hInv : e.inv q=E.inv q := by unfold PlaneRay.inv;rw [hTrace]
  have hW : e.w q=E.w q := by rw [hE];simp [PlaneRay.w,PlaneRay.absolute,Function.comp_apply]
  have hPos (s : ℝ) (hs : s≤v) : A.pos s=E.η s+z := by
    change (Passage.fromRay W z γ (.flow k 0 0) θ 0).pos s=_
    rw [pos_eq_atPoint hL (.flow k 0 0) θ 0 (hC s hs).1]
    unfold Ray.atPoint
    rw [(hC s hs).2]
    change E.η (min s s)+z=E.η s+z
    rw [min_self]
  have hPast : A.earlier q=(fun w : ℂ=>w+z) '' E.trace q := by
    rw [show A=Passage.fromRay W z γ (.flow k 0 0) θ 0 from rfl,
      earlier_eq_marked_trace hL hH (.flow k 0 0) θ 0 hQ]
    rw [show Ray.atClock (around W z) γ q=e from rfl,hTrace]
  have hK : IsCompact (E.trace q) := by
    have hClosed := N21_3.isClosed_trace E q h0 hc.continuousOn
    have hK := N21_3.isCompact_closure_trace (e:=E) ⟨hc,h0⟩ q
    rwa [hClosed.closure_eq] at hK
  let d (u : ℝ) := (E.inward q).tip u.toNNReal
  refine ⟨d,?_,?_,?_⟩
  · rw [hW]
    exact inward_tendsto hG hFr.1
  · intro u hu
    have hU : q+(u.toNNReal:ℝ)≤v := by rw [Real.coe_toNNReal _ hu.1.le];linarith [hu.2]
    have hU' : q+u∈Ioc q v := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hNew : E.η (q+(u.toNNReal:ℝ))∉E.trace q := by
      rw [Real.coe_toNNReal _ hu.1.le]
      intro hHit
      have hOld : A.pos (q+u)∈A.earlier q := by
        rw [hPos _ hU'.2,hPast]
        exact mem_image_of_mem _ hHit
      exact notMem_earlier (hFr.2.2 (q+u) ⟨hU'.1.le,hU'.2⟩) hU'.1 hOld
    refine ⟨inward_tip_punctured hG hFr.1.le hU hK hNew,?_⟩
    have hStep := (hG.2.2.2 q hFr.1.le).2.2.2 u.toNNReal hU
    rw [hInv,chart,show d u=(E.inward q).tip u.toNNReal from rfl,hStep.2.1,N21_3.value_pt,
      Real.coe_toNNReal _ hu.1.le,hPos _ hU'.2]
  · rw [hInv,hW,hPos q hFr.1.le,add_sub_cancel_right]
    exact (hG.2.2.2 q hFr.1.le).2.1.2

end IGBlueprint.Lib.N27_5ActualFutureAccess

#print axioms IGBlueprint.Lib.N27_5ActualFutureAccess.inward_tip_punctured
#print axioms IGBlueprint.Lib.N27_5ActualFutureAccess.inward_tendsto
#print axioms IGBlueprint.Lib.N27_5ActualFutureAccess.actual_future_access
