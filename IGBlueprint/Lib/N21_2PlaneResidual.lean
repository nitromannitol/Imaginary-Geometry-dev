import IGBlueprint.Lib.N21_2AssemblyStep
import IGBlueprint.Lib.N21_3CmpRad
import IGBlueprint.Lib.N21_2RadialBank

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair

theorem inward_continuous_W {e : PlaneRay} (he : e.generated) (s : ℝ) : Continuous (e.inward s).W :=
  continuous_const.sub (((N20_0.continuous_of_generated he).1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)

/-- The radial domain in the original disk and the later exterior
are the same surviving set under the original plane chart. -/
theorem exterior_iff_inward_dom {e : PlaneRay} (he : e.generated) (s : ℝ) (T : ℝ≥0)
    {z : ℂ} (hz : z∈e.exterior s) : z∈e.exterior (s+T) ↔ e.jCoord s z∈(e.inward s).dom T := by
  let r := e.inward s
  have hs := ((he s).2.2.2 s le_rfl).2.1
  have ht := ((he (s+T)).2.2.2 (s+T) le_rfl).2.1
  have hstep := ((he (s+T)).2.2.2 s (by linarith [T.2])).2.2.2 T le_rfl
  have hw := jCoord_mem hs.1 hz
  have hW := RadSew.contW (inward_continuous_W he s) T
  constructor
  · intro hz'
    let v := e.jCoord (s+T) z
    have hv := jCoord_mem ht.1 hz'
    have hv' := (RadGen.bijOn_radialInv hW).mapsTo hv.1
    have hv0 : r.inv T v∈(puncDisc:Set ℂ) := ⟨(recipChart_radialMap hstep hv').1,radialInv_ne_zero hW hv.1 hv.2⟩
    have heq := hstep.2.2 v (subset_closure hv.1)
    rw [chart_spec ht.1 hv,chart_spec hs.1 hv0,chart_jCoord ht.1 hz'] at heq
    have h := pt_injective heq
    rw [h,jCoord_chart hs.1 hv0]
    exact hv'
  · intro h
    have hD := (recipChart_radialMap hstep h).2.1
    have hg : r.g T (e.jCoord s z)∈(puncDisc:Set ℂ) := ⟨hD,fun h0=>by
      have hInv := (RadGen.invOn_radial hW).2 h
      change r.g T (e.jCoord s z)=0 at h0
      change r.inv T (r.g T (e.jCoord s z))=e.jCoord s z at hInv
      rw [h0,show r.inv T 0=0 from radialInv_zero hW] at hInv
      exact hw.2 hInv.symm⟩
    have hInv := (RadGen.invOn_radial hW).2 h
    have heq := hstep.2.2 (r.g T (e.jCoord s z)) (subset_closure hD)
    rw [show (e.inward s).inv T (r.g T (e.jCoord s z))=e.jCoord s z from hInv] at heq
    rw [chart_spec ht.1 hg,chart_spec hs.1 hw,chart_jCoord hs.1 hz] at heq
    have h := pt_injective heq
    rw [← h]
    exact chart_mem_exterior ht.1 hg

/-- Residual points of the original reciprocal disk are exactly the
physical points off the actual trace that were exterior at the cut. -/
theorem exterior_outside_iff_residual {e : PlaneRay} (he : e.generated) (s : ℝ) (T : ℝ≥0)
    {z : ℂ} (hz : z∈e.exterior s) : z∈e.outside (s+T) ↔ e.jCoord s z∈(e.inward s).residual T := by
  let r := e.inward s
  have hs := ((he s).2.2.2 s le_rfl).2.1.1
  have hw := jCoord_mem hs hz
  have hz0 : z∉e.trace s := fun h=> (connectedComponentIn_subset _ _ hz) ⟨z,h,rfl⟩
  have hTip (u : ℝ≥0) : e.inv s (pt (r.tip u))=pt (e.η (s+u)) :=
    ((he (s+u)).2.2.2 s (by linarith [u.2])).2.2.2 u le_rfl |>.2.1
  constructor
  · intro h
    refine ⟨hw.1,?_⟩
    rintro ⟨u,hu,heq⟩
    have hp := hTip u
    rw [heq,chart_spec hs hw,chart_jCoord hs hz] at hp
    exact h (mem_insert_of_mem _ ⟨s+u,by exact mem_Iic.2 (add_le_add (le_refl s) (NNReal.coe_le_coe.2 hu.2)),pt_injective hp.symm⟩)
  · intro h ht
    rcases mem_insert_iff.1 ht with hzero|⟨t,ht,heq⟩
    · exact hz0 (mem_insert_iff.2 (Or.inl hzero))
    have hst : s<t := by
      by_contra! hle
      exact hz0 (mem_insert_of_mem _ ⟨t,hle,heq⟩)
    let u := (t-s).toNNReal
    have hu : (u:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
    have huT : u ≤ T := by exact_mod_cast (show (u:ℝ) ≤ (T:ℝ) by rw [hu]; exact sub_le_iff_le_add'.mpr ht)
    have htip : e.η (s+u)=z := by rw [show s+(u:ℝ)=t by rw [hu];ring,heq]
    have hp := hTip u
    rw [htip,← chart_jCoord hs hz,← chart_spec hs hw] at hp
    have htipD : r.tip u∈D := by
      have hstep := ((he (s+u)).2.2.2 s (by linarith [u.2])).2.2.2 u le_rfl
      have hcl := RadSew.tip_mem_closure (W:=r.W) (inward_continuous_W he s) hstep.1
      by_contra hn
      have hcircle : r.tip u ∈ circle := by
        change radialTip r.W u∈circle
        rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
        exact mem_sphere_zero_iff_norm.2 (le_antisymm hcl (le_of_not_gt (fun hh=>hn (mem_ball_zero_iff.2 hh))))
      have hb := ArcNonconstancy.mapsTo_frontier hs.1 (show pt (r.tip u)∈unitCircle from ⟨_,hcircle,rfl⟩)
      rw [hTip u,htip,frontier,hs.1.1.2.1.1.interior_eq] at hb
      exact hb.2 hz
    have hEq : r.tip u=e.jCoord s z := by
      have hInj := hs.1.1.2.2.1.injOn
      exact pt_injective (hInj (mem_image_of_mem pt htipD) (mem_image_of_mem pt hw.1) hp)
    exact h.2 ⟨u,⟨bot_le,huT⟩,hEq⟩

end IGBlueprint.Lib.N21_2
