import IGBlueprint.Lib.N25_6TailArc
import IGBlueprint.Lib.N25_6ReciprocalObstacle
import IGBlueprint.Lib.N23_1WholePlaneLift
import IGBlueprint.Lib.N23_1AccessAtCut

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- The reciprocal-coordinate read at a later exterior point is the
actual inward disk tip of the earlier absolute record. The equality
uses the stored generating equations through the later compact cut. -/
theorem reciprocal_tip_of_geometricTo {e : PlaneRay} {s T : ℝ}
    (hgeo : e.geometricTo T) (hU : Continuous e.U) (hs : s≤T)
    {r : ℝ≥0} (hr : s+(r:ℝ)≤T)
    (hExt : e.η (s+r)∈e.exterior s) :
    (e.inward s).tip r=e.jCoord s (e.η (s+r)) := by
  have hAt := (hgeo.2.2.2 s hs).2.1
  have hStep := (hgeo.2.2.2 s hs).2.2.2 r hr
  have hW : Continuous (e.inward s).W :=
    continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hcl := RadSew.tip_mem_closure hW hStep.1
  have hd : (e.inward s).tip r∈D := by
    by_contra hn
    have hcircle : (e.inward s).tip r∈circle := by
      rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
      exact mem_sphere_zero_iff_norm.2 (le_antisymm hcl (le_of_not_gt
        (fun he=>hn (mem_ball_zero_iff.2 he))))
    have hb := ArcNonconstancy.mapsTo_frontier hAt.1.1
      (show pt ((e.inward s).tip r)∈unitCircle from ⟨_,hcircle,rfl⟩)
    rw [hStep.2.1] at hb
    have ho : IsOpen (e.domain s):=hAt.1.1.1.2.1.1
    have ho' : IsOpen (unboundedComp (e.trace s)) := ho
    rw [frontier,ho'.interior_eq] at hb
    exact hb.2 hExt
  have hne : (e.inward s).tip r≠0 := by
    intro he
    have hRead:=hStep.2.1
    rw [he,hAt.1.2.1] at hRead
    exact pt_ne_pole _ hRead.symm
  have hRead : chart (e.inv s) ((e.inward s).tip r)=e.η (s+r) :=
    pt_injective ((chart_spec hAt.1 ⟨hd,hne⟩).symm.trans hStep.2.1)
  rw [←hRead,jCoord_chart hAt.1 ⟨hd,hne⟩]

/-- The reciprocal-coordinate exterior tail approaches the actual
marked access of the old front at the launch time. This limit is
determined by the inward tip continuity, including the time-zero tip. -/
theorem reciprocal_tip_launch_limit {e : PlaneRay} {s T : ℝ}
    (hgeo : e.geometricTo T) (hU : Continuous e.U) (hs : s<T)
    (hExt : ∀ t∈Ioo s T,e.η t∈e.exterior s) :
    Tendsto (e.jCoord s∘e.η) (𝓝[>] s) (𝓝 (cis (e.w s))) := by
  let τ (t:ℝ):=(t-s).toNNReal
  have hτ : Continuous τ:=continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  have hτ₀ : τ s=0:=by simp [τ]
  have hAt:=hgeo.2.2.2 s hs.le
  have hTip : (e.inward s).tip 0=cis (e.w s) := by
    have hstep:=hAt.2.2.2 0 (by simpa using hs.le)
    rw [show (e.inward s).tip 0=radialTip (e.inward s).W 0 from rfl,N23_1.radialTip_at_zero hstep.1]
    simp [PlaneRay.inward]
  have hNear : ∀ᶠ t in 𝓝[>] s, t∈Ioo s T := Ioo_mem_nhdsGT hs
  have hClock : Tendsto τ (𝓝[>] s) (𝓝[{r:ℝ≥0|s+(r:ℝ)≤T}] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hτ₀ ▸ hτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hNear] with t ht
    change s+((t-s).toNNReal:ℝ)≤T
    rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le)]
    linarith [ht.2]
  have hTipT := hTip ▸ (hAt.2.2.1 0 (by simpa using hs.le)).tendsto.comp hClock
  apply hTipT.congr'
  filter_upwards [hNear] with t ht
  have he : s+(τ t:ℝ)=t := by
    dsimp [τ];rw [max_eq_left (sub_nonneg.2 ht.1.le)];ring
  have hRead:=reciprocal_tip_of_geometricTo hgeo hU hs.le (r:=τ t)
    (by rw [he];exact ht.2.le) (by rw [he];exact hExt t ht)
  simpa [Function.comp_def,he] using hRead

end IGBlueprint.Lib.N25_6
