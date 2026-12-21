import IGBlueprint.Lib.N4_1ProtectedChartGeometry
import IGBlueprint.Lib.N4_1CanonicalChartRead
import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1CompositePointClearance

/-! The geometric witnesses on a full protected record give the exact
canonical chart, and a real interval of protected evaluation points,
at each prefix capacity including the endpoint. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1500000 in
theorem ProtectedChartGeometry.reads_at {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {T : ℝ≥0} {a l r : ℝ} (hlr : l<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ProtectedChartGeometry (fun u : ℝ => w u.toNNReal) T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) :
    let W := fun u : ℝ => w u.toNNReal
    let C := clk (rate a w p.vk)
    (∀ u∈Icc 0 (C t), p.V u=newDrv a w p.vk u.toNNReal) ∧
    fwdHull p.V (C t)=Sec7.targetChange a '' fwdHull W t ∧
    Disjoint (closure K) (closure (fwdHull p.V (C t))) ∧
    canonicalChart a K w t=reflectMapOut (mapOut (obstacle p.V K (C t))) ∘ mobC a w p.vk t ∧
    ∀ q∈Icc (gmap W t l).re (gmap W t r).re,
      q≠p.vk t ∧ ∃ ε>0, Disjoint (ball (mobC a w p.vk t (q:ℂ)) ε) (obstacle p.V K (C t)) := by
  intro W C
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  have hp : PullData w p.vk a (p.S:ℝ≥0∞) := by simpa only [W,Real.toNNReal_coe] using p.pull
  have hRate := (hp.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate hp.pos
  have htI : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hCT : C t∈Icc 0 (C T) := ⟨hRate.clk_nonneg htI,(hRate.clk_le_clk htI ⟨T.coe_nonneg,le_rfl⟩).2 htI.2⟩
  have heq : ∀ u∈Icc 0 (C T), p.V u=newDrv a w p.vk u.toNNReal := by
    simpa only [W,Real.toNNReal_coe] using p.Veq
  have hH : fwdHull p.V (C T)=Sec7.targetChange a '' fwdHull W T := by
    simpa only [W,Real.toNNReal_coe] using p.Vhull
  obtain ⟨hHull,_,hConj⟩ := actual_passive_conjugation p.hTS p.pull p.Veq p.Vhull ht
  have hHull' : fwdHull p.V (C t)=Sec7.targetChange a '' fwdHull W t := by
    simpa only [W,C,Real.toNNReal_coe] using hHull
  have hd : Disjoint (closure K) (closure (fwdHull p.V (C t))) := by
    apply (show Disjoint (closure K) (closure (fwdHull p.V (C T))) from by simpa only [W,C,Real.toNNReal_coe] using p.disjoint).mono_right
    exact closure_mono ((QuantumZipper.fwdHull_mono (W := p.V)).1 hCT.2)
  have heqt := fun u (hu : u∈Icc 0 (C t)) => heq u ⟨hu.1,hu.2.trans hCT.2⟩
  refine ⟨heqt,hHull',hd,canonicalChart_eq hw (ht.trans_lt p.hTS) hp heqt hHull' hK hd,?_⟩
  have hspos : ∀ u∈Icc 0 (C T), 0≤p.s u := fun u hu => by
    rw [←p.szero]
    exact p.smono.monotoneOn ⟨le_rfl,hCT.1.trans hCT.2⟩ hu hu.1
  have hC0 : 0≤C T := hCT.1.trans hCT.2
  have hR := passive_interval_actual hW p.Vcont hp.pos hlr hra p.pull
    (ENNReal.coe_lt_coe.2 (ht.trans_lt p.hTS)) hCT.1
    (isForwardSol_restrict p.leftFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.rightFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.anchorFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.targetLeft hCT.1 hCT.2)
    (isForwardSol_restrict p.targetRight hCT.1 hCT.2) hConj
  obtain ⟨ε,hε,η,hη,hO,hconv,hint,hhol,hFc,hFd,hFdd,hcl⟩ :=
    actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont hlr hra p.hTS p.pull p.Veq p.Vhull
      p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont
      (by simpa only [W,C,Real.toNNReal_coe] using hspos) p.imageHull p.conjugation p.δpos p.clearance ht
  intro q hq
  have hqn : q≠p.vk t := (hq.2.trans_lt hR.2.1).ne
  refine ⟨hqn,?_⟩
  have hh := mobC_clear_ball hp.pos hO (hcl t ⟨htI,mem_closedBall_self hε.le⟩)
    (hint ⟨q,hq,rfl⟩) (show (q:ℂ)≠(p.vk (t:ℝ).toNNReal:ℂ) from by rw [Real.toNNReal_coe]; exact fun e => hqn (ofReal_injective e))
  simpa only [W,C,Real.toNNReal_coe] using hh

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.reads_at
