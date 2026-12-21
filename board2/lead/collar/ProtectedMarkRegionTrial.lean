import IGBlueprint.Lib.N4_1ProtectedChartRegion

/-! The real space-time region follows any retained mark, even if its
trajectory requires different local spatial neighborhoods from the
driving path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.mark_region (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {X : ℝ → ℝ}
    (hX : ∀ t∈Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    ∃ O, RealChartRegion T
      (fun t x => (F (min t T:ℝ≥0) (x:ℂ)).re)
      (fun t x => (deriv (F (min t T:ℝ≥0)) (x:ℂ)).re)
      (fun t x => (deriv (deriv (F (min t T:ℝ≥0))) (x:ℂ)).re/2)
      (fun t x => (deriv (deriv (deriv (F (min t T:ℝ≥0)))) (x:ℂ)).re/2)
      (fun p => (chartVelocity (F (min p.1 T:ℝ≥0)) (W (min p.1 T:ℝ≥0)) (p.2:ℂ)).re) O ∧
      ∀ t∈Icc 0 T, (t,X t)∈O := by
  intro F
  have hlr := hl.trans hr
  have hwb := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
  have hw : ∀ t∈Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re :=
    fun t ht => Ioo_subset_Icc_self (hwb t ht)
  obtain ⟨O,hO,hgraph⟩ := actual_scaled_open_region hW p.Vcont p.Vzero p.Ucont hlr hra
    p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight
    hK hφ p.disjoint p.scont p.szero p.smono p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance
    hw hX (k:=1) one_pos 0 p.driver p.clock
  let A := fun t : ℝ≥0 => reflectMapOut (mapOut (obstacle p.V K (p.C (min t T : ℝ≥0)))) ∘
    mobC a (fun u => W u) p.vk (min t T : ℝ≥0)
  have hA : A=(fun t : ℝ≥0 => F (min t T:ℝ≥0)) := by
    funext t
    simpa only [F,Real.toNNReal_coe] using (p.canonical_eq hW hK (min_le_right t T)).symm
  change RealChartRegion T
    (fun t x => ((A t ((1*x:ℝ):ℂ)).re-0)/1)
    (fun t x => (deriv (A t) (1*x:ℝ)).re)
    (fun t x => 1*(deriv (deriv (A t)) (1*x:ℝ)).re/2)
    (fun t x => 1^2*(deriv (deriv (deriv (A t))) (1*x:ℝ)).re/2)
    (fun p : ℝ≥0 × ℝ => (chartVelocity (A p.1) (W (min p.1 T : ℝ≥0)) (1*p.2:ℝ)).re/1) O at hO
  rw [hA] at hO
  refine ⟨O,by simpa only [one_mul,sub_zero,div_one,one_pow] using hO,?_⟩
  intro t ht
  simpa only [min_eq_left ht.2,div_one] using hgraph t ht

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.mark_region
