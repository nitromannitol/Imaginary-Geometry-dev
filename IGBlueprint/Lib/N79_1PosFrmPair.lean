import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N22_1MarkovCore
import LQGMetric.Papers.GM.S2.SpatialIndepZB

/-!
# `RemainderStep` of 79.1: the zero boundary field of a disjoint union

`pair_law`: the field of `A ∪ B`, `A` and `B` disjoint, is a pair of independent zero boundary fields of `A` and `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper InteractingSLE.GFF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem comp_gff {A B O : Window} (hO : (O : Set ℂ) = (A : Set ℂ) ∪ B) (hd : Disjoint (A : Set ℂ) B) {y : Ω → Fld O} (hy : IsZeroBoundaryGFF O y P) :
    IsZeroBoundaryGFF A (fun ω => restrictDist A (y ω)) P := by
  have hAO : A ≤ O := fun z hz => by rw [← SetLike.mem_coe, hO]; exact Or.inl hz
  have h0 : ∀ φ : Test A, ∀ x ∈ (B : Set ℂ), (testIncl A O φ : ℂ → ℝ) x = 0 := fun φ x hx => by
    rw [coe_testIncl hAO]
    exact image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hd (φ.tsupport_subset h) hx
  refine ⟨(measurable_restrictDist A).comp hy.measurable, ?_⟩
  exact {
    measurable := fun φ => hy.process.measurable (testIncl A O φ)
    gaussian := hy.process.gaussian.comp_right (testIncl A O)
    centered := fun φ => hy.process.centered (testIncl A O φ)
    covariance_eq := fun φ ψ => by
      refine (hy.process.covariance_eq (testIncl A O φ) (testIncl A O ψ)).trans ?_
      rw [GM.zeroGFFTestCov_union_eq_left hO A.isOpen B.isOpen hd (h0 φ) (h0 ψ), coe_testIncl hAO, coe_testIncl hAO] }

omit [IsProbabilityMeasure P] in
theorem pair_indep {A B O : Window} (hadm : ZBAdmissible O) (hO : (O : Set ℂ) = (A : Set ℂ) ∪ B) (hd : Disjoint (A : Set ℂ) B) {y : Ω → Fld O}
    (hy : IsZeroBoundaryGFF O y P) : IndepFun (fun ω => restrictDist A (y ω)) (fun ω => restrictDist B (y ω)) P := by
  have hAO : A ≤ O := fun z hz => by rw [← SetLike.mem_coe, hO]; exact Or.inl hz
  have hBO : B ≤ O := fun z hz => by rw [← SetLike.mem_coe, hO]; exact Or.inr hz
  set D : Bool → Window := fun b => bif b then B else A with hD
  set X : (b : Bool) → Test (D b) → Ω → ℝ := fun b φ ω => y ω (testIncl (D b) O φ) with hXd
  have hX : IsGaussianProcess (fun (p : (b : Bool) × Test (D b)) ω => X p.1 p.2 ω) P :=
    hy.process.gaussian.comp_right fun p : (b : Bool) × Test (D b) => testIncl (D p.1) O p.2
  have mX : ∀ b φ, AEMeasurable (X b φ) P := fun b φ => (hy.process.measurable _).aemeasurable
  have hc : ∀ (φ : Test A) (ψ : Test B), zeroGFFTestCov (O : Set ℂ) (testIncl A O φ) (testIncl B O ψ) = 0 := fun φ ψ => by
    refine GM.zeroGFFTestCov_eq_zero_of_split hO A.isOpen B.isOpen hd (fun x hx => ?_) (fun x hx => ?_) ((hadm _).1.2.2) ((hadm _).2.2.2)
      ((hadm _).1.2.2) ((hadm _).2.2.2)
    · rw [coe_testIncl hAO]
      exact image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hd (φ.tsupport_subset h) hx
    · rw [coe_testIncl hBO]
      exact image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hd hx (ψ.tsupport_subset h)
  have hcov : ∀ i j, i ≠ j → ∀ (φ : Test (D i)) (ψ : Test (D j)), cov[X i φ, X j ψ; P] = 0 := by
    intro i j hij φ ψ
    cases i <;> cases j
    · exact absurd rfl hij
    · exact (hy.process.covariance_eq _ _).trans (hc φ ψ)
    · rw [covariance_comm]
      exact (hy.process.covariance_eq _ _).trans (hc ψ φ)
    · exact absurd rfl hij
  have hind := hX.iIndepFun_of_covariance_eq_zero mX hcov
  have h1 := hind.indepFun (i := false) (j := true) Bool.false_ne_true
  rw [IndepFun_iff_Indep] at h1 ⊢
  have e : ∀ C : Window, MeasurableSpace.comap (fun ω => restrictDist C (y ω)) inferInstance =
      MeasurableSpace.comap (fun ω (φ : Test C) => y ω (testIncl C O φ)) MeasurableSpace.pi := fun C => by
    show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : Fld C) (φ : Test C) => T φ) MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp]; rfl
  rw [e, e]
  exact h1

/-- **The field of a disjoint union.** -/
theorem pair_law {A B O : Window} (hadm : ZBAdmissible O) (hO : (O : Set ℂ) = (A : Set ℂ) ∪ B) (hd : Disjoint (A : Set ℂ) B) {y : Ω → Fld O}
    (hy : IsZeroBoundaryGFF O y P) :
    P.map (fun ω => (restrictField A (y ω), restrictField B (y ω))) = (gffLaw A fun _ => 0).prod (gffLaw B fun _ => 0) := by
  have hAO : A ≤ O := fun z hz => by rw [← SetLike.mem_coe, hO]; exact Or.inl hz
  have hBO : B ≤ O := fun z hz => by rw [← SetLike.mem_coe, hO]; exact Or.inr hz
  have hA := comp_gff hO hd hy
  have hB := comp_gff (hO.trans (union_comm _ _)) hd.symm hy
  simp only [N25_2.restrictField_eq hAO, N25_2.restrictField_eq hBO]
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.measurable.aemeasurable hB.measurable.aemeasurable).1 (pair_indep hadm hO hd hy),
    N25_2.map_eq_gffLaw_zero (zbAdmissible_mono hAO hadm) hA, N25_2.map_eq_gffLaw_zero (zbAdmissible_mono hBO hadm) hB]

end IGBlueprint.Lib.N79_1Pos.Frm
