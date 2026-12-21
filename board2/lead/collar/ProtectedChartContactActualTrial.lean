import IGBlueprint.Lib.N4_1ProtectedChartRegion

/-! The same canonical chart reads the retained force even through
collisions; the divided-difference correction extends continuously. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.contact (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ℝ} (hXc : Continuous X)
    (hX : ∀ t∈Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    ContinuousOn (fun t => driverCorrection (F t) (W t) (X t)) (Icc 0 (T:ℝ)) ∧
    (∀ t∈Icc 0 (T:ℝ), W t≠X t → F t (W t)≠F t (X t)) ∧
    (∀ t∈Icc 0 (T:ℝ), (F t (X t)).im=0) ∧
    ContinuousOn (fun t => (F t (X t)).re) (Icc 0 (T:ℝ)) := by
  intro F
  have hlr := hl.trans hr
  have hw : ∀ t∈Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re :=
    fun t ht => Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr
      p.leftFlow p.rightFlow).1 t ht)
  have hXp : ∀ t∈Icc 0 (T:ℝ), X t≠p.vk t.toNNReal := by
    intro t ht
    have hx : X t∈Icc (gmap W (t.toNNReal:ℝ) l).re (gmap W (t.toNNReal:ℝ) r).re := by
      rw [Real.coe_toNNReal _ ht.1]
      exact hX t ht
    exact (p.point_clear hW hlr hra hK hφ (Real.toNNReal_le_iff_le_coe.2 ht.2) hx).1
  let A := fun t : ℝ => reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t
  have ha : ∀ t∈Icc 0 (T:ℝ), deriv (A t) (W t)≠0 := by
    intro t ht he
    have h := (p.driver t ht).2.1
    change 0<(deriv (A t) (W t)).re at h
    rw [he,zero_re] at h
    exact lt_irrefl _ h
  obtain ⟨hc,hn,hreal,hv⟩ := actual_local_contact_data hW p.Vcont p.Vzero p.Ucont hlr hra
    p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ
    p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance hw hXc hX hXp p.obstacleHull ha
  have hEq : ∀ t∈Icc 0 (T:ℝ), F t=A t := by
    intro t ht
    have he := p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simpa only [F,A,Real.coe_toNNReal _ ht.1] using he
  refine ⟨hc.congr (fun t ht => by rw [hEq t ht]; rfl),
    fun t ht he => by rw [hEq t ht]; exact hn t ht he,
    fun t ht => by rw [hEq t ht]; exact hreal t ht,
    hv.congr (fun t ht => by rw [hEq t ht]; rfl)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.contact
