import IGBlueprint.Lib.N4_1ProtectedChartRead
import IGBlueprint.Lib.N4_1ActualLocalRegion
import IGBlueprint.Lib.N4_1ActualContactData

/-! The canonical moving chart admits the actual open space-time
region and continuous evaluations through the closed record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.s_nonneg (p : ProtectedChartGeometry W T a l r K φ) :
    ∀ u∈Icc 0 (p.C T), 0≤p.s u := by
  intro u hu
  rw [←p.szero]
  exact p.smono.monotoneOn ⟨le_rfl,hu.1.trans hu.2⟩ hu hu.1

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.scaled_region (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {k : ℝ} (hk : 0<k) (y : ℝ) :
    let F := fun t : ℝ≥0 => canonicalChart a K (fun u => W u) (min t T)
    let f := fun t x => ((F t ((k*x:ℝ):ℂ)).re-y)/k
    let d := fun t x => (deriv (F t) (k*x:ℝ)).re
    let h := fun t x => k*(deriv (deriv (F t)) (k*x:ℝ)).re/2
    let j := fun t x => k^2*(deriv (deriv (deriv (F t))) (k*x:ℝ)).re/2
    let v := fun p : ℝ≥0 × ℝ => (chartVelocity (F p.1) (W (min p.1 T : ℝ≥0)) (k*p.2:ℝ)).re/k
    ∃ O, RealChartRegion T f d h j v O ∧ ∀ t∈Icc 0 T, (t,W t/k)∈O := by
  intro F f d h j v
  have hlr := hl.trans hr
  have hwb := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
  have hw : ∀ t∈Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re :=
    fun t ht => Ioo_subset_Icc_self (hwb t ht)
  obtain ⟨O,hO,hgraph⟩ := actual_scaled_open_region hW p.Vcont p.Vzero p.Ucont hlr hra
    p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight
    hK hφ p.disjoint p.scont p.szero p.smono p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance
    hw hw hk y p.driver p.clock
  let A := fun t : ℝ≥0 => reflectMapOut (mapOut (obstacle p.V K (p.C (min t T : ℝ≥0)))) ∘
    mobC a (fun u => W u) p.vk (min t T : ℝ≥0)
  have hA : A=F := funext fun t => (p.canonical_eq hW hK (min_le_right t T)).symm
  change RealChartRegion T
    (fun t x => ((A t ((k*x:ℝ):ℂ)).re-y)/k)
    (fun t x => (deriv (A t) (k*x:ℝ)).re)
    (fun t x => k*(deriv (deriv (A t)) (k*x:ℝ)).re/2)
    (fun t x => k^2*(deriv (deriv (deriv (A t))) (k*x:ℝ)).re/2)
    (fun p : ℝ≥0 × ℝ => (chartVelocity (A p.1) (W (min p.1 T : ℝ≥0)) (k*p.2:ℝ)).re/k) O at hO
  rw [hA] at hO
  exact ⟨O,hO,fun t ht => by simpa only [min_eq_left ht.2] using hgraph t ht⟩

end IGBlueprint.Lib.N4_1
