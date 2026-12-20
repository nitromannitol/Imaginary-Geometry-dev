import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2Lift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

/-- A normalized generated plane ray is determined by its past at a
single cut together with the entire inward radial future. -/
theorem plane_eq_of_past_inward {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (hne : e.normalized) (hnf : f.normalized) (s : ℝ)
    (hp : e.past s=f.past s) (hr : e.inward s=f.inward s) : e=f := by
  have hpast (u : ℝ) (hu : u ≤ s) : cis (e.U u)=cis (f.U u) ∧ e.X u=f.X u ∧ e.η u=f.η u := by
    have h := congrFun hp u
    simpa [PlaneRay.past,min_eq_left hu] using h
  have hinv : e.inv s=f.inv s := by
    have htrace : e.trace s=f.trace s := by
      ext z
      simp only [PlaneRay.trace,mem_insert_iff,mem_image,mem_Iic]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,(hpast u hu).2.2.symm⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,(hpast u hu).2.2⟩
    unfold PlaneRay.inv
    rw [htrace]
  have hw : e.w s=f.w s := by unfold PlaneRay.w fracTurn;rw [(hpast s le_rfl).1]
  have hfuture (u : ℝ) (hu : s ≤ u) :
      cis (e.U u)=cis (f.U u) ∧ e.X u=f.X u ∧ e.η u=f.η u := by
    let t := (u-s).toNNReal
    have ht : s+(t:ℝ)=u := by change s+((u-s).toNNReal:ℝ)=u;rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu)];ring
    have hW := congrArg (fun r : Radial=>r.W t) hr
    have hV := congrArg (fun r : Radial=>r.V 0 t) hr
    change e.w s-(e.U (s+t)-e.U s)=f.w s-(f.U (s+t)-f.U s) at hW
    rw [hw,ht] at hW
    have hU : e.U u=e.U s+(f.U u-f.U s) := by linarith
    have hcis : cis (e.U u)=cis (f.U u) := by
      rw [hU,cis_add,(hpast s le_rfl).1,← cis_add]
      congr 1
      ring
    have hXX : e.X u=f.X u := by
      simp only [PlaneRay.inward,ite_true,ht] at hV
      rw [hw] at hV
      linarith
    have hte := (((he (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).2.1
    have htf := (((hf (s+t)).2.2.2 s (by linarith [t.2])).2.2.2 t le_rfl).2.1
    rw [hr,hinv,ht] at hte
    rw [ht] at htf
    exact ⟨hcis,hXX,pt_injective (hte.symm.trans htf)⟩
  have hall (u : ℝ) : cis (e.U u)=cis (f.U u) ∧ e.X u=f.X u ∧ e.η u=f.η u :=
    (le_total u s).elim (hpast u) (hfuture u)
  have hU0 : e.U 0=f.U 0 := by
    rw [show e.U 0=fracTurn (e.U 0) from hne,show f.U 0=fracTurn (f.U 0) from hnf]
    unfold fracTurn
    rw [(hall 0).1]
  have hcE := (N20_0.continuous_of_generated he).1
  have hcF := (N20_0.continuous_of_generated hf).1
  let U (x : ℝ) := (e.U x:ℂ)*Complex.I
  let V (x : ℝ) := (f.U x:ℂ)*Complex.I
  have hUc : Continuous U := (Complex.continuous_ofReal.comp hcE).mul continuous_const
  have hVc : Continuous V := (Complex.continuous_ofReal.comp hcF).mul continuous_const
  have hExp : (fun x=>Complex.exp (U x))=(fun x=>Complex.exp (V x)) := funext fun x=>(hall x).1
  have hUV := Complex.isCoveringMap_exp.eq_of_comp_eq hUc hVc
    (funext fun x=>Subtype.ext (congrFun hExp x)) 0 (by simp [U,V,hU0])
  have hU : e.U=f.U := by
    funext x
    have h := congrArg Complex.im (congrFun hUV x)
    simpa [U,V,Complex.mul_im] using h
  have hX : e.X=f.X := funext fun x=>(hall x).2.1
  have hη : e.η=f.η := funext fun x=>(hall x).2.2
  cases e
  cases f
  simp_all only [PlaneRay.mk.injEq]

end IGBlueprint.Lib.N21_2
