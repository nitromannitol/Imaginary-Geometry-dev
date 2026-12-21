import IGBlueprint.Lib.N4_1ProtectedChartGeometry
import IGBlueprint.Lib.N4_1CanonicalChartRead
import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1CompositePointClearance

/-! Each prefix of the protected record has its exact retargeted hull
and a protected real interval for evaluating the canonical chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

def ProtectedChartGeometry.C (p : ProtectedChartGeometry W T a l r K φ) : ℝ → ℝ :=
  clk (rate a (fun t => W t) p.vk)

theorem ProtectedChartGeometry.clock_mem (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ} (ht : t∈Icc 0 (T:ℝ)) : p.C t∈Icc 0 (p.C T) := by
  have hR := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  exact ⟨hR.clk_nonneg ht,(hR.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2⟩

theorem ProtectedChartGeometry.prefix (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) :
    (∀ u∈Icc 0 (p.C t), p.V u=newDrv a (fun s => W s) p.vk u.toNNReal) ∧
    fwdHull p.V (p.C t)=Sec7.targetChange a '' fwdHull W t ∧
    Disjoint (closure K) (closure (fwdHull p.V (p.C t))) ∧
    (∀ z∈H\fwdHull W t, gmap p.V (p.C t) (Sec7.targetChange a z)=
      mobC a (fun s => W s) p.vk t (gmap W t z)) := by
  have hc := p.clock_mem ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  obtain ⟨hh,_,he⟩ := actual_passive_conjugation p.hTS p.pull p.Veq p.Vhull ht
  exact ⟨fun u hu => p.Veq u ⟨hu.1,hu.2.trans hc.2⟩,hh,
    p.disjoint.mono_right (closure_mono ((QuantumZipper.fwdHull_mono (W:=p.V)).1 hc.2)),he⟩

theorem ProtectedChartGeometry.canonical_eq (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hK : IsHPHull K)
    {t : ℝ≥0} (ht : t≤T) :
    canonicalChart a K (fun s => W s) t =
      reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun s => W s) p.vk t := by
  obtain ⟨he,hh,hd,_⟩ := p.prefix ht
  have hh' : fwdHull (fun s : ℝ => W s.toNNReal) t=fwdHull W t :=
    InteractingSLE.fwdHull_eq_of_eqOn t.coe_nonneg (lt_add_one (t:ℝ))
      (fun s hs => by rw [Real.coe_toNNReal _ hs.1])
  exact canonicalChart_eq (hW.comp NNReal.continuous_coe) (ht.trans_lt p.hTS) p.pull
    he (hh.trans (congrArg (fun H => Sec7.targetChange a '' H) hh'.symm)) hK hd

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.point_clear (hW : Continuous W) (p : ProtectedChartGeometry W T a l r K φ)
    (hlr : l<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {t : ℝ≥0} (ht : t≤T) {q : ℝ} (hq : q∈Icc (gmap W t l).re (gmap W t r).re) :
    q≠p.vk t ∧ ∃ ε>0, Disjoint (ball (mobC a (fun s => W s) p.vk t (q:ℂ)) ε)
      (obstacle p.V K (p.C t)) := by
  have htI : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hc := p.clock_mem htI
  have hR := passive_interval_actual hW p.Vcont p.pull.pos hlr hra p.pull
    (ENNReal.coe_lt_coe.2 (ht.trans_lt p.hTS)) hc.1
    (isForwardSol_restrict p.leftFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.rightFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.anchorFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.targetLeft hc.1 hc.2)
    (isForwardSol_restrict p.targetRight hc.1 hc.2) (p.prefix ht).2.2.2
  have hqn : q≠p.vk t := (hq.2.trans_lt hR.2.1).ne
  have hspos : ∀ u∈Icc 0 (p.C T), 0≤p.s u := fun u hu => by
    rw [←p.szero]
    exact p.smono.monotoneOn ⟨le_rfl,hc.1.trans hc.2⟩ hu hu.1
  obtain ⟨ε,hε,η,hη,hO,_,hint,_,_,_,_,hcl⟩ :=
    actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont hlr hra p.hTS p.pull p.Veq p.Vhull
      p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont
      hspos p.imageHull p.conjugation p.δpos p.clearance ht
  refine ⟨hqn,mobC_clear_ball p.pull.pos hO (hcl t ⟨htI,mem_closedBall_self hε.le⟩)
      (hint ⟨q,hq,rfl⟩) ?_⟩
  rw [Real.toNNReal_coe]
  exact fun e => hqn (ofReal_injective e)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.prefix
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.canonical_eq
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.point_clear
