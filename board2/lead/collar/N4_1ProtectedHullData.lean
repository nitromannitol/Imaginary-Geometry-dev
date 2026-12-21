import IGBlueprint.Lib.N4_1LaunchInverse
import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1ActualTargetRate

/-! Protected hull geometry depends only on the continuous stopped
driver and its compact containing cap, including inverse reference
records which need no probability law in the original coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem launch_target_outer_hull {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r) :
    IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) := by
  let a := A.wall x
  have ha : 0<a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let D := localCoord A.embed '' points N.outer.inside
  have hD : D⊆H := by rintro _ ⟨z,hz,rfl⟩; exact (embed_pt hA hz).2
  have he : Sec7.targetChange a '' D=e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    exact EqOn.image_eq fun z hz => targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hxmid : x∈N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  change IsHPHull (QuantumZipper.H \ Sec7.targetChange a '' D)
  rw [he]
  change IsHPHull (QuantumZipper.H \ affHomeo a ha (-1) '' (anchorMap a '' D))
  rw [← image_affHomeo_diff_H ha]
  exact (launch_retarget_hull hN hA (cap_real_mem_closure hN.2.1 hxmid)).image_affHomeo ha

theorem protected_launch_hull_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {P : Set ℂ} (hP : P⊆localCoord A.embed '' closure (points N.inner.inside)) :
    let a := A.wall x
    let l := A.wall L
    let r := A.wall R
    let E := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    (a:ℂ)∉closure P ∧ (l:ℂ)∉closure P ∧ (r:ℂ)∉closure P ∧ IsHPHull E ∧
      Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) ∧
      (Sec7.targetChangeReal a l:ℂ)∉closure (Sec7.targetChange a '' P) ∧
      (Sec7.targetChangeReal a r:ℂ)∉closure (Sec7.targetChange a '' P) := by
  intro a l r E
  let C := localCoord A.embed '' closure (points N.inner.inside)
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hPcl : closure P⊆C := closure_minimal hP hC.isClosed
  have hna : (a:ℂ)∉C := fun h => (hCU h).1 rfl
  have hnl : (l:ℂ)∉C := by
    intro h
    exact (lt_irrefl l) (show l<l from (hCU h).2.2.resolve_left (by simp) |>.1)
  have hnr : (r:ℂ)∉C := by
    intro h
    exact (lt_irrefl r) (show r<r from (hCU h).2.2.resolve_left (by simp) |>.2)
  have hm : ContinuousOn (Sec7.targetChange a) C := fun z hz =>
    (targetChange_differentiableAt (hCU hz).1).continuousAt.continuousWithinAt
  have hMC : IsCompact (Sec7.targetChange a '' C) := hC.image_of_continuousOn hm
  have hCl : closure (Sec7.targetChange a '' P)⊆Sec7.targetChange a '' C :=
    closure_minimal (image_mono hP) hMC.isClosed
  have hdis : Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) := by
    apply disjoint_left.2
    intro z hz hzP
    have hmem : z∈Sec7.targetChange a '' C := by
      rcases hzP with h|h
      · exact ⟨0,hzero,by simp [Sec7.targetChange,h]⟩
      · exact hCl h
    obtain ⟨w,hw,rfl⟩ := hmem
    exact (hCU hw).2.1 hz
  have he (p : ℝ) (hp : (p:ℂ)∉C) (hpa : p<a) :
      (Sec7.targetChangeReal a p:ℂ)∉closure (Sec7.targetChange a '' P) := by
    intro h
    obtain ⟨w,hw,he⟩ := hCl h
    rw [← Sec7.targetChange_ofReal] at he
    have h' := congrArg (Sec7.targetChangeInv a) he
    rw [Sec7.targetChangeInv_targetChange ha.ne' (hCU hw).1,Sec7.targetChangeInv_targetChange ha.ne'
      (Complex.ofReal_injective.ne hpa.ne)] at h'
    exact hp (h' ▸ hw)
  exact ⟨fun h => hna (hPcl h),fun h => hnl (hPcl h),fun h => hnr (hPcl h),
    launch_target_outer_hull hN hA hx,hdis,he l hnl (hlr.trans_lt hra),he r hnr hra⟩

/-- Passive retargeting through a finite protected hull, using the
same pull-data construction as a first-edge launch. -/
theorem passive_target_rate_of_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {a : ℝ} (ha : 0<a) {T : ℝ≥0} (hT : 0<T)
    (hclear : (a:ℂ)∉closure (fwdHull W T)) :
    ∃ (S : ℝ≥0) (vk : ℝ≥0 → ℝ) (V : ℝ → ℝ), T<S ∧
      Zhan.Retarget.PullData (fun t => W t) vk a (S:ℝ≥0∞) ∧ Continuous V ∧ V 0=0 ∧
      (∀ r∈Icc 0 (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T),
        V r=Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal) ∧
      fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
        Sec7.targetChange a '' fwdHull W T := by
  obtain ⟨S,hTS,vk,hP⟩ := exists_passive_pullData_beyond hW hW0 ha hT hclear
  obtain ⟨R,hTR,hRS⟩ := exists_between hTS
  have hRS' : (R : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hRS
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  obtain ⟨U,V,hUc,hVc,hU0,hV0,hUeq,hVeq,-⟩ := hP.local_hull hRS'
  have hRate := (hP.sep.isSep_of_lt hRS').isRate ha
  have htR : (T : ℝ) < R := by exact_mod_cast hTR
  have hclock : Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T <
      Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) R :=
    hRate.clk_lt ⟨T.coe_nonneg,htR.le⟩ ⟨R.coe_nonneg,le_rfl⟩ htR
  have hreal : fwdHull (fun s : ℝ => W s.toNNReal) T=fwdHull W T :=
    InteractingSLE.fwdHull_eq_of_eqOn T.coe_nonneg htR fun r hr => by rw [Real.coe_toNNReal _ hr.1]
  have hret := hP.fwdHull_newDrv_eq hTS'
  have heq : fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
      fwdHull (fun r : ℝ => Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal)
        (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T) :=
    InteractingSLE.fwdHull_eq_of_eqOn (hRate.clk_nonneg ⟨T.coe_nonneg,htR.le⟩) hclock hVeq
  exact ⟨S,vk,V,hTS,hP,hVc,hV0,fun r hr => hVeq _ ⟨hr.1,hr.2.trans hclock.le⟩,
    heq.trans (hret.trans (congrArg (fun K => Sec7.targetChange a '' K) hreal))⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_launch_hull_data
