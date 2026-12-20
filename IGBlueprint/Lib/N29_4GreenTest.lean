import IGBlueprint.Lib.N29_4GreenInfinity
import IGBlueprint.Lib.N21_3Cross

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex Metric TopologicalSpace
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec6
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA (cayley cayleyInv)

/-- The regular Green decrement through the actual forward map, including its diagonal. -/
def actualGreenDiff (a : HalfPath) (t : ℝ≥0) (x y : ℂ) : ℝ :=
  greenDiff (cayley ∘ a.g t) x y

theorem actual_cayley_chart {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    IsConformalBijection (cayley ∘ a.g t) (a.exterior t) (ball 0 1) := by
  rw [exterior_eq_fill ha]
  refine isConformalBijection_comp ?_ (actual_mapOut ha t).1
  exact ⟨fun z hz => (QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))).differentiableWithinAt,
    QuantumZipper.CA.bijOn_cayley_H⟩

theorem actualGreenDiff_eq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {x y : ℂ}
    (hx : x ∈ a.exterior t) (hy : y ∈ a.exterior t) (hne : x ≠ y) :
    actualGreenDiff a t x y = QuantumZipper.greenH x y-
      QuantumZipper.greenH (a.g t x) (a.g t y) := by
  have hψ := actual_cayley_chart ha t
  have hh := greenH_sub_greenH_cayleyInv_eq_greenDiff hψ.2.injOn hψ.2.mapsTo hx hy hne
  have hx' := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : x ∈ H \ fillH (a.track t))
  have hy' := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : y ∈ H \ fillH (a.track t))
  simpa [actualGreenDiff,Function.comp_def,QuantumZipper.CA.cayleyInv_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (show 0 ≤ (a.g t x).im from hx'.le)),
    QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg
      (show 0 ≤ (a.g t y).im from hy'.le))] using hh.symm

theorem actualGreenDiff_harmonic {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {y : ℂ}
    (hy : y ∈ a.exterior t) :
    InnerProductSpace.HarmonicOnNhd (fun x => actualGreenDiff a t x y) (a.exterior t) := by
  have hψ := actual_cayley_chart ha t
  exact harmonicOnNhd_greenDiff (exterior_open ha t) diff_subset hψ.1 hψ.2.injOn hψ.2.mapsTo hy

/-- The exact tested Green decrement on two surviving radial bumps is the
regular Green decrement of their centers, including equal centers. -/
theorem actualGreen_bumps {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {x y : ℂ}
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hx : closedBall x δ ⊆ a.exterior t) (hy : closedBall y ε ⊆ a.exterior t) :
    greenCov H (GFF.bumpFun x δ) (GFF.bumpFun y ε) -
      greenCov (a.exterior t) (GFF.bumpFun x δ) (GFF.bumpFun y ε) =
      (δ^2*GFF.bumpMass)*(ε^2*GFF.bumpMass)*actualGreenDiff a t x y := by
  let U : Opens ℂ := ⟨a.exterior t,exterior_open ha t⟩
  let f := GFF.bumpTest (D := U) x hδ hx
  let b := GFF.bumpTest (D := U) y hε hy
  have hrad (c : Circle) (w : ℂ) : b (y+c*w) = b (y+w) := by
    change GFF.bumpFun y ε (y+c*w) = GFF.bumpFun y ε (y+w)
    unfold GFF.bumpFun
    rw [add_sub_cancel_left,add_sub_cancel_left,mul_div_assoc]
    exact LQGMetric.GM.radProf_rot 1 c _
  have hcov := (N21_3.zeroGFFTestCov_cross_sub (U := U) diff_subset (actual_cayley_chart ha t)
    hε.le hy f b (fun z => GFF.bumpFun_nonneg _ _ _) (fun z hz => GFF.bumpFun_eq_zero hε (by rw [dist_eq_norm]; exact hz.le)) hrad).1
  change greenCov H (GFF.bumpFun x δ) (GFF.bumpFun y ε) -
    greenCov (a.exterior t) (GFF.bumpFun x δ) (GFF.bumpFun y ε) = _
  change greenCov H (GFF.bumpFun x δ) (GFF.bumpFun y ε) -
    greenCov (a.exterior t) (GFF.bumpFun x δ) (GFF.bumpFun y ε) =
    (∫ z, GFF.bumpFun y ε z)*(∫ z, GFF.bumpFun x δ z*greenDiff (cayley ∘ a.g t) y z) at hcov
  rw [hcov,GFF.integral_bumpFun hε]
  have hy0 := hy (mem_closedBall_self hε.le)
  have he : (fun z => GFF.bumpFun x δ z*greenDiff (cayley ∘ a.g t) y z) =
      fun z => actualGreenDiff a t z y*GFF.bumpFun x δ z := by
    funext z
    unfold actualGreenDiff
    rw [greenDiff_comm,mul_comm]
  rw [he,GFF.integral_mul_bumpFun_of_harmonic (exterior_open ha t) (actualGreenDiff_harmonic ha t hy0) hδ hx]
  ring

end IGBlueprint.Lib.N29_4
