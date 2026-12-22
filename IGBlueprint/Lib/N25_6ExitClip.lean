import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N21_2LaterPast
import IGBlueprint.Lib.N22_1PlaneExit

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Up to the absolute compact exit the normalized radial driver, and
therefore its actual tip, agree exactly with the full-ray restart. -/
theorem exit_inward_tip_eq {e : PlaneRay} {V : Window} {s : ℝ} {t : ℝ≥0}
    (ht : s+(t:ℝ)≤e.exitTime V) :
    ((e.exitRay V).inward s).tip t=(e.inward s).tip t := by
  apply N21_2.radialTip_congr_prefix
  intro u hu
  have hs : s≤e.exitTime V := by linarith [t.2]
  have hu' : s+(u:ℝ)≤e.exitTime V := by
    have h := NNReal.coe_le_coe.2 (mem_Iic.1 hu)
    linarith
  simp [PlaneRay.inward,PlaneRay.w,PlaneRay.exitRay,PlaneRay.absolute,
    min_eq_right hs,min_eq_right hu']

/-- The full ray's first inner-edge hit, provided it lies before the
absolute exit, is unchanged by compact stopping. This uses the exact
frozen infimum definition (including the possibility of later hits). -/
theorem exitClock_clip {e : PlaneRay} {V : Window} {s : ℝ}
    (o : Opening) (N : Nest) {T : ℝ≥0} (hT : s+(T:ℝ)≤e.exitTime V)
    (hhit : pt (o.inv ((e.inward s).tip T))∈N.inner.edge.trace)
    (hprev : ∀ t<T,pt (o.inv ((e.inward s).tip t))∉N.inner.edge.trace) :
    o.exitClock N ((e.exitRay V).inward s)=T ∧
    o.exitClock N (e.inward s)=T ∧
    o.toEdge N ((e.exitRay V).inward s)=o.toEdge N (e.inward s) := by
  have hEq (u : ℝ≥0) (hu : u≤T) :
      ((e.exitRay V).inward s).tip u=(e.inward s).tip u :=
    exit_inward_tip_eq (le_trans (add_le_add_right (NNReal.coe_le_coe.2 hu) s) hT)
  have hfull : o.exitClock N (e.inward s)=T := by
    unfold Opening.exitClock
    exact le_antisymm (csInf_le ⟨0,fun _ _=>zero_le⟩ hhit)
      (le_csInf ⟨T,hhit⟩ (fun u hu=>le_of_not_gt (fun h=>hprev u h hu)))
  have hclip : o.exitClock N ((e.exitRay V).inward s)=T := by
    unfold Opening.exitClock
    have hhit' : pt (o.inv (((e.exitRay V).inward s).tip T))∈N.inner.edge.trace := by
      rwa [hEq T le_rfl]
    refine le_antisymm (csInf_le ⟨0,fun _ _=>zero_le⟩ hhit')
      (le_csInf ⟨T,hhit'⟩ ?_)
    intro u hu
    exact le_of_not_gt (fun h=>hprev u h (by rw [←hEq u h.le];exact hu))
  refine ⟨hclip,hfull,?_⟩
  unfold Opening.toEdge
  rw [hclip,hfull]
  apply N1_2.ofFun_congr
  intro t ht
  have ht' : (((T:ℝ)*t).toNNReal : ℝ≥0)≤T := by
    apply NNReal.coe_le_coe.1
    rw [Real.coe_toNNReal ((T:ℝ)*t) (mul_nonneg T.coe_nonneg ht.1)]
    exact mul_le_of_le_one_right T.2 ht.2
  rw [hEq _ ht']

/-- A full-ray tube observation confined to the compact window cannot
extend past the window's own first exit. The geometric containment of
the tube must hold at every time of the full observation. -/
theorem tube_before_exit {e : PlaneRay} {V : Window} {s : ℝ} {T : ℝ≥0}
    (hs : s≤e.exitTime V) (hhit : e.η (e.exitTime V)∉points V)
    (hTube : ∀ u : ℝ≥0,u≤T → e.η (s+u)∈points V) :
    s+(T:ℝ)<e.exitTime V := by
  by_contra! h
  let u := (e.exitTime V-s).toNNReal
  have hu : (u:ℝ)=e.exitTime V-s := Real.coe_toNNReal _ (sub_nonneg.mpr hs)
  have huT : u≤T := NNReal.coe_le_coe.1 (by rw [hu];linarith)
  have he : s+(u:ℝ)=e.exitTime V := by rw [hu];ring
  exact hhit (he ▸ hTube u huT)

end IGBlueprint.Lib.N25_6
