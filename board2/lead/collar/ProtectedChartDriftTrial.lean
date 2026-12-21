import IGBlueprint.Lib.N4_1ChartDrift
import IGBlueprint.Lib.N4_1ProtectedChartClock
import IGBlueprint.Lib.N4_1ProtectedChartContact

/-! The canonical drift correction is continuous across every retained
collision. Only separated omitted forces contribute to the remote drift. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem chartDrift_real_read {ι : Type} [Fintype ι]
    (q : ℝ) (b : ι → ℝ) {f : ℂ → ℂ} {w D : ℝ} (X : ι → ℝ) (R : ℝ)
    (hD : deriv f w=(D:ℂ)) :
    chartDrift q b f w (fun i => (X i:ℂ)) R =
      (((q/2-3)*(deriv (deriv f) w).re/D)-
        ∑ i,b i*(driverCorrection f w (X i)).re) / Real.sqrt q + R/Real.sqrt q := by
  rw [chartDrift,hD]
  simp only [Complex.add_re,Complex.sub_re,Complex.div_ofReal_re,Complex.re_ofReal_mul,Complex.re_sum,Complex.ofReal_re]
  ring

variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.drift_continuous {ι : Type} [Fintype ι]
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ι → ℝ} (hXc : ∀ i, Continuous (X · i))
    (hX : ∀ i t, t∈Icc 0 (T:ℝ) → X t i∈Icc (gmap W t l).re (gmap W t r).re)
    (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 (T:ℝ))) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    ContinuousOn (fun t => chartDrift q b (F t) (W t) (fun i => (X t i:ℂ)) (R t)) (Icc 0 (T:ℝ)) := by
  intro F
  obtain ⟨hD,hE,_,hdriver,_⟩ := p.clock_read hW hW0 hl hr hra hK hφ
  let D := fun t => (deriv (F t) (W t)).re
  let E := fun t => (deriv (deriv (F t)) (W t)).re
  let J := Icc (0:ℝ) T
  have hC (i : ι) : ContinuousOn (fun t => (driverCorrection (F t) (W t) (X t i)).re) J :=
    Complex.continuous_re.comp_continuousOn (p.contact hW hW0 hl hr hra hK hφ (hXc i) (hX i)).1
  have hsum : ContinuousOn (fun t => ∑ i,b i*(driverCorrection (F t) (W t) (X t i)).re) J :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hC i)
  have h1 : ContinuousOn (fun t => (q/2-3)*E t/D t) J :=
    (continuousOn_const.mul hE).div hD (fun t ht => ((hdriver t ht).2.1).ne')
  exact (((h1.sub hsum).div_const _).add (hR.div_const _)).congr (fun t ht =>
    chartDrift_real_read q b (X t) (R t) (hdriver t ht).2.2)

theorem continuous_remote_drift {ι : Type} [Fintype ι] {W : ℝ → ℝ} {T : ℝ}
    (hW : ContinuousOn W (Icc 0 T)) {Y : ℝ → ι → ℝ}
    (hY : ∀ i, ContinuousOn (Y · i) (Icc 0 T))
    (hne : ∀ i t, t∈Icc 0 T → W t≠Y t i) (b : ι → ℝ) :
    ContinuousOn (fun t => ∑ i,b i/(W t-Y t i)) (Icc 0 T) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.div (hW.sub (hY i)) (fun t ht => sub_ne_zero.2 (hne i t ht))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chartDrift_real_read
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.drift_continuous
#print axioms IGBlueprint.Lib.N4_1.continuous_remote_drift
