import IGBlueprint.Lib.N4_1ProtectedCompensator
import IGBlueprint.Lib.N4_1CompositeRealOrder

/-! The canonical image record has the actual integrated driver and
force equations and preserves the ordered retained real force banks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.real_order (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hlr : l<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {t : ℝ≥0} (ht : t≤T) :
    StrictMonoOn (fun x : ℝ => (canonicalChart a K (fun u => W u) t (x:ℂ)).re)
      (Icc (gmap W t l).re (gmap W t r).re) := by
  have hti : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  obtain ⟨ε,hε,η,hη,hO,_,hint,hhol,_,_,_,hcl⟩ := actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont
    hlr hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight
    hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance ht
  rw [p.canonical_eq hW hK ht]
  refine composite_real_strictMonoOn p.pull.pos (p.obstacleHull _ (p.clock_mem hti)) hO
    (hcl t ⟨hti,mem_closedBall_self hε.le⟩) (fun x hx => hint ⟨x,hx,rfl⟩) ?_
    (hhol t ⟨hti,mem_closedBall_self hε.le⟩).1
  intro x hx
  rw [Real.toNNReal_coe]
  exact (p.point_clear hW hlr hra hK hφ ht hx).1

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.image_equation {ι : Type} [Fintype ι]
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (hforce : ∀ i, ClosedForce W (X · i) T)
    {q : ℝ} (hq : 0<q) (b : ι → ℝ) {B : ℝ≥0 → ℝ}
    (hB : ∀ t : ℝ≥0, t≤T → B (p.s (p.C t)).toNNReal =
      ((canonicalChart a K (fun u => W u) t (W t)).re-(canonicalChart a K (fun u => W u) 0 (W 0)).re)/Real.sqrt q -
        chartCompensator q b (fun u => canonicalChart a K (fun v => W v) u.toNNReal) X t) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let s := p.s ∘ p.C
    let V := chartImageForces T s F X
    (∀ u∈Icc 0 (s T), p.U u=p.U 0+Real.sqrt q*B u.toNNReal +
      ∫ v in (0:ℝ)..u,∑ i,b i/(p.U v-V v i)) ∧
    ∀ i, IntervalIntegrable (fun u => 2/(V u i-p.U u)) volume 0 (s T) ∧
      (∀ u∈Icc 0 (s T), V u i=V 0 i+∫ y in (0:ℝ)..u,2/(V y i-p.U y)) ∧
      ∀ᵐ u : ℝ, u∈Icc 0 (s T) → p.U u≠V u i := by
  intro F s V
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hs : ContinuousOn s (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun _ ht => p.clock_mem ht)
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hd := (p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1
  have hU (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : (F t (W t)).re=p.U (s t) :=
    congrArg Complex.re (hd t ht).1
  have hJ (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) := (p.compensator hW hW0 hl hr hra hK hφ hXc hX hforce hq b (fun _ => 0)).1 t ht
  have hmark (i : ι) :=
    (p.transport_mark hW hW0 hl hr hra hK hφ (hXc i) (hX i) (hforce i)).2
  refine ⟨?_,fun i => hmark i⟩
  intro u hu
  have hu' : u∈Icc (s 0) (s T) := by rwa [hs0]
  obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc T.coe_nonneg hs hu'
  let t : ℝ≥0 := ⟨v,hv.1⟩
  have ht : t≤T := NNReal.coe_le_coe.1 hv.2
  have ht' : v.toNNReal=t := by apply NNReal.eq; exact Real.coe_toNNReal _ hv.1
  have htv : (t:ℝ)=v := rfl
  have hb : B (s v).toNNReal = ((F v (W v)).re-(F 0 (W 0)).re)/Real.sqrt q-chartCompensator q b F X v := by
    simpa only [F,ht',Real.toNNReal_zero,s,Function.comp_apply,htv] using hB t ht
  rw [hU v hv,hU 0 ⟨le_rfl,T.coe_nonneg⟩,hs0,hJ v hv] at hb
  rw [hb,intervalIntegral.integral_div]
  have hq' := (Real.sqrt_pos.2 hq).ne'
  field_simp
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.real_order
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.image_equation
