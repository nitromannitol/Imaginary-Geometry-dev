import IGBlueprint.Lib.N47_4FinIns
import IGBlueprint.Lib.N40_4FinPsh
import IGBlueprint.Lib.N48_3FinPrj
import IGBlueprint.Lib.N48_2FinPrjDns

/-!
# Node 47.4: the remainder of a pulled field

`Uni.back`: a unit test in the image of a univalent map `F` is carried back to a unit test `v ∘ F`. `Rm_pull`: the remainder of the pulled field
after the projection on `v ∘ F` is the pull of the remainder after the projection on `v`, up to a deterministic multiple of `v ∘ F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_2Fin (IsPush)

variable {F : ℂ → ℂ}

/-- The Dirichlet pairing as an integral. -/
theorem pair_int (v v' : HTest) : dirPair (points hWin) v v' = ∫ z, v z * dirTest v' z := by
  rw [← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H (V := QuantumZipper.H) subset_rfl v.tsupport_subset v'.tsupport_subset]
  exact N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H (V := QuantumZipper.H) subset_rfl v.tsupport_subset (dirTest v')

/-- The mean of step data. -/
theorem mean_harm {b : Steps} (hb : b.valid) : LocallyIntegrableOn b.mean (points hWin) ∧
    InteractingSLE.IsHarmonicDistOn (regular hWin b.mean) IGBlueprint.H := by
  have hharm : Harmonic IGBlueprint.H b.mean := (N25_6Fin.mean_spec hb).1
  have hm : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hharm z hz).1.continuousAt.continuousWithinAt) QuantumZipper.isOpen_H.measurableSet
  exact ⟨hm, b.mean, hharm, fun φ _ => N25_2.regular_apply hm φ⟩

/-- `v₀` is the test `v ∘ F`. -/
structure Back (F : ℂ → ℂ) (v v₀ : HTest) : Prop where
  sub : tsupport (v : ℂ → ℝ) ⊆ F '' H
  eq : ∀ z ∈ H, v₀ z = v (F z)
  push : IsPush F hWin (dirTest v₀) (dirTest v)

/-- **A test in the image is carried back.** -/
theorem Uni.back (h : Uni F) {v : HTest} (hv : tsupport (v : ℂ → ℝ) ⊆ F '' H) : ∃ v₀ : HTest, Back F v v₀ := by
  let U : LQGMetric.MarkovZB.zsSub ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) := ⟨v, v.contDiff, v.hasCompactSupport, fun _ _ => trivial⟩
  obtain ⟨g, hg⟩ := N40_4Fin.pull_fun (V := hWin) h.hol h.inj U hv
  let v₀ : HTest := ⟨g.1, g.2.1, g.2.2.1, g.2.2.2⟩
  have hP : N40_4Fin.Pulled F hWin g U := ⟨hg, hv⟩
  refine ⟨v₀, hv, hg, fun y hy => ?_, fun z hz => ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun hh => hy (hv (N48_2Fin.Prj.dir_supp v hh))
  · rw [N48_3Fin.dirTest_val, N48_3Fin.dirTest_val, mul_comm]
    exact (hP.lap h.hol hz).symm

theorem Back.int (h : Uni F) {v v₀ : HTest} (hb : Back F v v₀) {ψ φ : HTest} (hp : IsPush F hWin ψ φ) : ∫ y, v y * φ y = ∫ z, v₀ z * ψ z :=
  h.integral hp fun z hz => (hb.eq z hz).symm

theorem Back.unit (h : Uni F) {v v₀ : HTest} (hb : Back F v v₀) (hv : OrthonormalTests (one v)) : OrthonormalTests (one v₀) := fun i j => by
  rw [← hv i j]
  show dirPair (points hWin) v₀ v₀ = dirPair (points hWin) v v
  rw [pair_int, pair_int, hb.int h hb.push]

/-- **The remainder of the pulled field.** -/
theorem Rm_pull (h : Uni F) {v v₀ : HTest} (hb : Back F v v₀) {β : ℂ → ℝ} (hβ : ContinuousOn β H) {m m' : ℂ → ℝ}
    (hm : InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H) (hm' : InteractingSLE.IsHarmonicDistOn (regular hWin m') IGBlueprint.H) :
    ∃ a : ℝ, ∀ T : HField, remainder (one v₀) m' (pullAdd hWin F β T) = pullAdd hWin F β (remainder (one v) m T) - a • regular hWin v₀ := by
  refine ⟨∫ z, β z * dirTest v₀ z, fun T => N25_2.fld_ext fun ψ => ?_⟩
  obtain ⟨φ, hp, -⟩ := h.push ψ
  have e1 : ∀ (v : HTest) (m : ℂ → ℝ), InteractingSLE.IsHarmonicDistOn (regular hWin m) IGBlueprint.H → ∀ (T : HField) (φ : HTest),
      remainder (one v) m T φ = T φ - T (dirTest v) * ∫ z, v z * φ z := fun v m hm T φ => by
    have e2 : remainder (one v) m T = T - ∑ i : Fin 1, coefficients (one v) m T i • regular hWin (one v i) := rfl
    rw [e2, Fin.sum_univ_one, N2_2Integrand.coefficients_eq (one v) m hm T 0]
    show T φ - T (dirTest v) * regular hWin v φ = _
    rw [N2_2Integrand.regular_test]
  show remainder (one v₀) m' (pullAdd hWin F β T) ψ = pullAdd hWin F β (remainder (one v) m T) ψ - (∫ z, β z * dirTest v₀ z) * regular hWin v₀ ψ
  rw [e1 v₀ m' hm', h.apply hp hβ, h.apply hp hβ, h.apply hb.push hβ, e1 v m hm, hb.int h hp, N2_2Integrand.regular_test]
  ring

end IGBlueprint.Lib.N47_4Fin
