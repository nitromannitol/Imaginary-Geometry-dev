import IGBlueprint.Lib.N4_1ProtectedChartRead

/-! At a valid prefix time the geometric witnesses are only used
to certify a canonical function of the adapted driver. No choice of
the retargeted or image driver needs to be measurable. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem adapted_protected_chart {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → ℝ}
    (hW : Adapted 𝓕 (fun t : ℝ≥0 => W t))
    (hWc : ∀ ω, Continuous (W · ω))
    {T : Ω → ℝ≥0} {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G)
    {a l r : ℝ} (ha : 0<a) (hlr : l<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω∈G, ProtectedChartGeometry (W · ω) (T ω) a l r K φ)
    (ht : ∀ ω∈G, t≤T ω)
    {q : Ω → ℝ} (hq : Measurable[𝓕 t] (G.indicator fun ω => (q ω:ℂ)))
    (hqI : ∀ ω∈G, q ω∈Icc (gmap (W · ω) t l).re (gmap (W · ω) t r).re) :
    let F := fun ω => canonicalChart a K (fun u => W u ω) t
    Measurable[𝓕 t] (G.indicator fun ω => F ω (q ω:ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (F ω) (q ω:ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (deriv (F ω)) (q ω:ℂ)) := by
  classical
  let vk := fun ω => if h : ω∈G then (p ω h).vk else fun _ => 0
  let V := fun ω => if h : ω∈G then (p ω h).V else fun _ => 0
  let S := fun ω => if h : ω∈G then (p ω h).S else 0
  have hWc' (ω : Ω) : Continuous (fun u : ℝ≥0 => W u ω) := (hWc ω).comp NNReal.continuous_coe
  have hTS (ω : Ω) (hω : ω∈G) : t<S ω := by
    simpa only [S,dif_pos hω] using (ht ω hω).trans_lt (p ω hω).hTS
  have hP (ω : Ω) (hω : ω∈G) : PullData (fun u => W u ω) (vk ω) a (S ω:ℝ≥0∞) := by
    simpa only [vk,S,dif_pos hω] using (p ω hω).pull
  have hVc (ω : Ω) (hω : ω∈G) : Continuous (V ω) := by simpa only [V,dif_pos hω] using (p ω hω).Vcont
  have hV0 (ω : Ω) (hω : ω∈G) : V ω 0=0 := by simpa only [V,dif_pos hω] using (p ω hω).Vzero
  have hVeq (ω : Ω) (hω : ω∈G) :
      ∀ u∈Icc 0 (clk (rate a (fun r => W r ω) (vk ω)) t),
        V ω u=newDrv a (fun r => W r ω) (vk ω) u.toNNReal := by
    simpa only [V,vk,dif_pos hω,ProtectedChartGeometry.C] using ((p ω hω).prefix (ht ω hω)).1
  have hhull (ω : Ω) (hω : ω∈G) :
      fwdHull (V ω) (clk (rate a (fun r => W r ω) (vk ω)) t)=
        Sec7.targetChange a '' fwdHull (fun r : ℝ => W r.toNNReal ω) t := by
    have h : fwdHull (fun r : ℝ => W r.toNNReal ω) t=fwdHull (W · ω) t :=
      InteractingSLE.fwdHull_eq_of_eqOn t.coe_nonneg (lt_add_one (t:ℝ))
        (fun r hr => by rw [Real.coe_toNNReal _ hr.1])
    rw [h]
    simpa only [V,vk,dif_pos hω,ProtectedChartGeometry.C] using ((p ω hω).prefix (ht ω hω)).2.1
  have hd (ω : Ω) (hω : ω∈G) :
      Disjoint (closure K) (closure (fwdHull (V ω) (clk (rate a (fun r => W r ω) (vk ω)) t))) := by
    simpa only [V,vk,dif_pos hω,ProtectedChartGeometry.C] using ((p ω hω).prefix (ht ω hω)).2.2.1
  have hclear (ω : Ω) (hω : ω∈G) := (p ω hω).point_clear (hWc ω) hlr hra hK hφ (ht ω hω) (hqI ω hω)
  exact adapted_canonicalChart_reads hW hWc' hG ha hK hTS hP hVc hV0 hVeq hhull hd hq
    (fun ω hω => by simpa only [vk,dif_pos hω] using (hclear ω hω).1)
    (fun ω hω => by simpa only [V,vk,dif_pos hω,ProtectedChartGeometry.C] using (hclear ω hω).2)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_protected_chart
