import IGBlueprint.Lib.N11_1FinCapCon
import IGBlueprint.Lib.N4_1CorrH

/-! # Node 11.1, `CapDensity`: the laws of the gates from fields in the gates only

`Th` reads a field in the observed parts in the coordinates of the gates. The law of the reading of a zero
boundary field in the gates with a mean depends only on the mean in the coordinates (`ref_char`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open LQGMetric
open InteractingSLE.GFF (restrictDist restrictDist_apply testIncl coe_testIncl)
open IGBlueprint.Lib.N25_2 (measurable_fld_iff measurable_eval regular_apply restrictField_eq gff_gffLaw isProbabilityMeasure_gffLaw measurable_restrictField)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- Laws are determined by the characteristic functions. -/
theorem one_ext {Y I₂ : Type} [mY : MeasurableSpace Y] {b : I₂ → Y → ℝ} (hb : Reads b) {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ j, ∫ y, Complex.exp (Complex.I * ((b j y : ℝ) : ℂ)) ∂μ =
      ∫ y, Complex.exp (Complex.I * ((b j y : ℝ) : ℂ)) ∂ν) : μ = ν := by
  have hm : Measurable fun y : Y => ((0 : ℝ), y) := measurable_const.prodMk measurable_id
  have p1 : IsProbabilityMeasure (μ.map fun y => ((0 : ℝ), y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map fun y => ((0 : ℝ), y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have key : μ.map (fun y => ((0 : ℝ), y)) = ν.map fun y => ((0 : ℝ), y) := by
    refine pair_ext reads_id hb fun a j => ?_
    have hc : Measurable fun p : ℝ × Y => Complex.exp (Complex.I * ((a * p.1 + b j p.2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))).measurable.comp
        ((measurable_fst.const_mul a).add ((hb.meas j).comp measurable_snd))
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable, integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simpa using h j
  have h1 := congrArg (Measure.map Prod.snd) key
  rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd hm] at h1
  have e : (Prod.snd ∘ fun y : Y => ((0 : ℝ), y)) = id := rfl
  rwa [e, Measure.map_id, Measure.map_id] at h1

variable {n : ℕ} {C : Comparison n} {N : ℕ} {B δ k : ℝ}

/-- All gates in the plane. -/
def Ga (C : Comparison n) : Set ℂ := ⋃ i, gf (C.A false) i '' box J 0 1

theorem Mv.restr {f : ℂ → ℂ} {S S' : Set ℂ} {φ ψ : HTest} (h : Mv f S φ ψ) (hS : S' ⊆ S)
    (hd : DifferentiableOn ℂ f S) (h0 : ∀ z ∈ S, deriv f z ≠ 0) (hφ : tsupport φ ⊆ S') : Mv f S' φ ψ :=
  ⟨hφ, (h.tight hd h0).trans (image_mono hφ), fun z hz => h.eq z (hS hz)⟩

section Row

variable (hC : C.valid N B δ)
include hC

omit hC in
theorem sum_testU {U : Window} {ι : Type*} (J : Finset ι) (ψ : ι → Test U) (z : ℂ) :
    (∑ i ∈ J, ψ i) z = ∑ i ∈ J, ψ i z := by
  classical
  induction J using Finset.induction_on with
  | empty => rfl
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

end Row

end IGBlueprint.Lib.N11_1FinCap
