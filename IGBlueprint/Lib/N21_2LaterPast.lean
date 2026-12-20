import IGBlueprint.Lib.N21_2PastPull
import IGBlueprint.Lib.N21_1DiskPoissonRead

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N21_1Pair

theorem radialTip_congr_prefix {r R : Radial} {t : ℝ≥0}
    (h : EqOn r.W R.W (Iic t)) : r.tip t=R.tip t := by
  have hd (z : ℂ) : DiskSol r.W t z=DiskSol R.W t z := funext fun y=>propext (diskSol_congr_driver h)
  have hdom : radialDomain r.W t=radialDomain R.W t := by ext z;simp only [radialDomain,mem_setOf_eq,hd]
  have hmap : radialMap r.W t=radialMap R.W t := by funext z;simp only [radialMap,hd]
  unfold Radial.tip radialTip radialInv
  rw [hdom,hmap,h (mem_Iic.2 le_rfl)]

/-- A later finite physical history is determined by the earlier
physical history and the radial history through the intervening time. -/
theorem plane_past_eq_of_inward_prefix {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (s : ℝ) (T : ℝ≥0) (hp : e.past s=f.past s)
    (hr : (e.inward s).past T=(f.inward s).past T) :
    e.past (s+T)=f.past (s+T) := by
  have hpast (u : ℝ) (hu : u ≤ s) : (cis (e.U u),e.X u,e.η u)=(cis (f.U u),f.X u,f.η u) := by
    simpa [PlaneRay.past,min_eq_left hu] using congrFun hp u
  have hinv : e.inv s=f.inv s := by unfold PlaneRay.inv;rw [trace_eq_of_past hp]
  have hcis0 (u : ℝ) (hu : u ≤ s) : cis (e.U u)=cis (f.U u) := congrArg Prod.fst (hpast u hu)
  have hw : e.w s=f.w s := by unfold PlaneRay.w fracTurn;rw [hcis0 s le_rfl]
  have hW (t : ℝ≥0) (ht : t ≤ T) : (e.inward s).W t=(f.inward s).W t := by
    simpa [Radial.past,min_eq_right ht] using congrFun (congrArg Prod.fst hr) t
  have hV (t : ℝ≥0) (ht : t ≤ T) : (e.inward s).V 0 t=(f.inward s).V 0 t := by
    simpa [Radial.past,min_eq_right ht] using congrFun (congrFun (congrArg (fun p=>p.2.1) hr) 0) t
  funext u
  let v := min u (s+(T:ℝ))
  change (cis (e.U v),e.X v,e.η v)=(cis (f.U v),f.X v,f.η v)
  by_cases hv : v ≤ s
  · exact hpast v hv
  · let t := (v-s).toNNReal
    have ht : s+(t:ℝ)=v := by change s+((v-s).toNNReal:ℝ)=v;rw [Real.coe_toNNReal _ (sub_nonneg.mpr (le_of_not_ge hv))];ring
    have htT : t ≤ T := by
      apply NNReal.coe_le_coe.1
      linarith [show v ≤ s+(T:ℝ) from min_le_right _ _]
    have hW' := hW t htT
    have hV' := hV t htT
    change e.w s-(e.U (s+t)-e.U s)=f.w s-(f.U (s+t)-f.U s) at hW'
    rw [hw,ht] at hW'
    have hU : e.U v=e.U s+(f.U v-f.U s) := by linarith
    have hcis : cis (e.U v)=cis (f.U v) := by
      rw [hU,cis_add,hcis0 s le_rfl,← cis_add]
      congr 1
      ring
    have hXX : e.X v=f.X v := by
      simp only [PlaneRay.inward,ite_true,ht] at hV'
      rw [hw] at hV'
      linarith
    have htip := radialTip_congr_prefix (r:=e.inward s) (R:=f.inward s) (t:=t) (fun x hx=>hW x (le_trans (mem_Iic.1 hx) htT))
    have hte := (((he (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).2.1
    have htf := (((hf (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).2.1
    rw [htip,hinv,ht] at hte
    rw [ht] at htf
    exact Prod.ext hcis (Prod.ext hXX (pt_injective (hte.symm.trans htf)))

end IGBlueprint.Lib.N21_2
