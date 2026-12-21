import IGBlueprint.Lib.N4_1ProtectedForceTransport
import IGBlueprint.Lib.N4_1LocalChartRead

/-! The image compensator at a prefix is read directly from the
canonical transformed marks. Its old-clock drift is exactly the
finite-variation term required by the local Itô trades. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.hol_at (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hlr : l<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {t : ℝ≥0} (ht : t≤T) {x : ℝ}
    (hx : x∈Icc (gmap W t l).re (gmap W t r).re) :
    ∃ ε>0, DifferentiableOn ℂ (canonicalChart a K (fun u => W u) t) (ball (x:ℂ) ε) := by
  obtain ⟨ε,hε,η,hη,hO,_,hint,hhol,_,_,_,_⟩ := actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont
    hlr hra p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight
    hK hφ p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance ht
  have hxO := hint ⟨x,hx,rfl⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 hO _ hxO
  refine ⟨δ,hδ,?_⟩
  rw [p.canonical_eq hW hK ht]
  exact (hhol t ⟨⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩,mem_closedBall_self hε.le⟩).1.mono hb

def chartCompensator {ι : Type} [Fintype ι] (q : ℝ) (b : ι → ℝ)
    (F : ℝ → ℂ → ℂ) (X : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i,(-b i/2)*((F t (X t i)).re-(F 0 (X 0 i)).re))/Real.sqrt q

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.compensator {ι : Type} [Fintype ι]
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (hforce : ∀ i, ClosedForce W (X · i) T)
    {q : ℝ} (hq : 0<q) (b : ι → ℝ) (R : ℝ → ℝ) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let s := p.s ∘ p.C
    let V := chartImageForces T s F X
    let D := fun t => (deriv (F t) (W t)).re
    (∀ t∈Icc 0 (T:ℝ), chartCompensator q b F X t =
      ∫ u in (0:ℝ)..s t,(∑ i,b i/(p.U u-V u i))/Real.sqrt q) ∧
    ∀ t∈Icc 0 (T:ℝ), chartCompensator q b F X t =
      ∫ u in (0:ℝ)..t, (chartVelocity (F u) (W u) (W u)).re/Real.sqrt q +
      D u*(((∑ i,b i/(W u-X u i))+R u)/Real.sqrt q -
        chartDrift q b (F u) (W u) (fun i => (X u i:ℂ)) (R u)) +
      Real.sqrt q*(deriv (deriv (F u)) (W u)).re/2 := by
  intro F s V D
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hs : ContinuousOn s (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun _ ht => p.clock_mem ht)
  have hs0 : s 0=0 := by change p.s (p.C 0)=0; rw [show p.C 0=0 from clk_zero _,p.szero]
  have hsm : StrictMonoOn s (Icc 0 (T:ℝ)) :=
    fun t ht u hu htu => p.smono (p.clock_mem ht) (p.clock_mem hu) (hRate.strictMonoOn_clk ht hu htu)
  have hsd (t : ℝ) (ht : t∈Ioo 0 (T:ℝ)) : HasDerivAt s (D t^2) t := by
    have he := p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2.le)
    have he' : F t=reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t := by
      simpa only [F,Real.coe_toNNReal _ ht.1.le] using he
    change HasDerivAt s ((deriv (F t) (W t)).re^2) t
    rw [he']
    exact p.clock t ht
  obtain ⟨_,_,_,hdriver,_⟩ := p.clock_read hW hW0 hl hr hra hK hφ
  have hmark (i : ι) :
      (∀ t∈Icc 0 (T:ℝ), F t (X t i)=(V (s t) i:ℂ)) ∧
      IntervalIntegrable (fun u => 2/(V u i-p.U u)) volume 0 (s T) ∧
      (∀ u∈Icc 0 (s T), V u i=V 0 i+∫ y in (0:ℝ)..u,2/(V y i-p.U y)) ∧
      ∀ᵐ u : ℝ, u∈Icc 0 (s T) → p.U u≠V u i := by
    exact p.transport_mark hW hW0 hl hr hra hK hφ (hXc i) (hX i) (hforce i)
  have hread (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      chartCompensator q b F X t = ∫ u in (0:ℝ)..s t,(∑ i,b i/(p.U u-V u i))/Real.sqrt q := by
    have hsI : s t∈Icc 0 (s T) := by
      refine ⟨?_,hsm.monotoneOn ht ⟨T.coe_nonneg,le_rfl⟩ ht.2⟩
      rw [←hs0]
      exact hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ht ht.1
    have hi : ∀ i, IntervalIntegrable (fun u => 2/(V u i-p.U u)) volume 0 (s t) :=
      fun i => (hmark i).2.1.mono_set (by rw [uIcc_of_le hsI.1,uIcc_of_le (hsI.1.trans hsI.2)]; exact Icc_subset_Icc_right hsI.2)
    rw [local_compensator_read q b hsI.1 hi (fun i => (hmark i).2.2.1 _ hsI)]
    unfold chartCompensator
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hmark i).1 t ht,(hmark i).1 0 ⟨le_rfl,T.coe_nonneg⟩,hs0,ofReal_re,ofReal_re]
  refine ⟨hread,fun t ht => (hread t ht).trans ?_⟩
  symm
  refine integral_comp_image hq b F W p.U X V R D s hs hs0 hsd
    (fun u hu => (hdriver u (Ioo_subset_Icc_self hu)).2.2)
    (fun u hu => (hdriver u (Ioo_subset_Icc_self hu)).2.1)
    (fun u hu => (hdriver u (Ioo_subset_Icc_self hu)).1)
    (fun u hu i => (hmark i).1 u (Ioo_subset_Icc_self hu)) ?_ ?_ ?_ ht
  · filter_upwards [ae_all_iff.mpr fun i => (hforce i).ode] with u hu hu' i using (hu i hu').1
  · intro u hu i hn
    exact (p.contact hW hW0 hl hr hra hK hφ (hXc i) (hX i)).2.1 u (Ioo_subset_Icc_self hu) hn
  · intro u hu
    have hwb := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
    have hmem := Ioo_subset_Icc_self (hwb u (Ioo_subset_Icc_self hu))
    have hmem' : W u∈Icc (gmap W (u.toNNReal:ℝ) l).re (gmap W (u.toNNReal:ℝ) r).re := by
      rw [Real.coe_toNNReal _ hu.1.le]
      exact hmem
    exact p.hol_at hW (hl.trans hr) hra hK hφ (Real.toNNReal_le_iff_le_coe.2 hu.2.le) hmem'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.hol_at
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.compensator
