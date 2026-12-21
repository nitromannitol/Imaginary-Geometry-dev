import IGBlueprint.Lib.N22_1GaussianEnergy
import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N4_6FieldCode

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper QuantumZipper.CameronMartin MarkovZB MarkovHarm

/-- Finite-energy coordinates supported away from all of a given
family of bank caps are independent of the Gaussian field tests in
all the caps together. This uses the genuine covariance pairing of
the Dirichlet field, rather than independence of overlapping trials. -/
theorem bank_energy_indep_tests {W : Window} (hW : ZBAdmissible W)
    (hne : (points W).Nonempty) {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→Fld W}
    (hh : IsZeroBoundaryGFF W h P) (f : I→zsSub (W:Set ℂ)) (φ : J→Test W)
    (hdis : ∀ i j z,(f i).1 z*φ j z=0) :
    IndepFun (fun x i=>h x (cmTestOn (f i))) (fun x j=>h x (φ j)) P := by
  let X : Test W→Ω→ℝ := fun φ ω=>h ω φ
  have hX : IsZBGFFProcess W X P := hh.process
  let L : I→Test W := fun i=>cmTestOn (f i)
  have hg : IsGaussianProcess (Sum.elim (X ∘ L) (X ∘ φ)) P := by
    convert hX.gaussian.comp_right (Sum.elim L φ) using 1
    funext a
    cases a <;> rfl
  apply hg.indepFun_of_covariance_eq_zero
    (fun i=> (hX.gaussian.hasGaussianLaw_eval (L i)).aemeasurable)
    (fun j=> (hX.gaussian.hasGaussianLaw_eval (φ j)).aemeasurable)
  intro i j
  have he := MQ.covShift_cmSigma hW hne hX (f i) (φ j)
  have hInt : (∫ z,(f i).1 z*φ j z)=0 := by simp [hdis]
  rw [hInt] at he
  have he' : covShift X P (MQ.cmSigma (f i)) (φ j)=cov[X (φ j),X (L i);P] := by
    simp [covShift,MQ.cmSigma,covK,Finsupp.support_single_ne_zero,L]
  rw [he'] at he
  exact (covariance_comm _ _).trans he

/-- Independence from all late cap fields, as actual distributions
and simultaneously for an entire family of compact energy tests. -/
theorem bank_energy_indep_windows {W : Window} (hW : ZBAdmissible W)
    (hne : (points W).Nonempty) {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→Fld W}
    (hh : IsZeroBoundaryGFF W h P) (f : I→zsSub (W:Set ℂ)) (V : J→Window)
    (hV : ∀ j,V j≤W) (hdis : ∀ i j,Disjoint (tsupport (f i).1) (points (V j))) :
    IndepFun (fun x i=>h x (cmTestOn (f i))) (fun x j=>restrictDist (V j) (h x)) P := by
  let φ (j : J×(ℕ×ℕ)) := testIncl (V j.1) W (LQGMetric.distGen (V j.1) j.2)
  have hφ (i : I) (j : J×(ℕ×ℕ)) (z : ℂ) : (f i).1 z*φ j z=0 := by
    by_cases hz : z∈points (V j.1)
    · rw [image_eq_zero_of_notMem_tsupport (fun ht=>disjoint_left.1 (hdis i j.1) ht hz),zero_mul]
    · have he : φ j z=0 := by
        dsimp [φ]
        rw [coe_testIncl (hV j.1)]
        exact (LQGMetric.distGen (V j.1) j.2).zero_on_compl hz
      rw [he,mul_zero]
  have hind := bank_energy_indep_tests hW hne hh f φ hφ
  let code (a : (J×(ℕ×ℕ))→ℝ) (j : J) (k : ℕ×ℕ) := a (j,k)
  have hcode (j : J) (k : ℕ×ℕ) : Measurable (fun a=>code a j k) := measurable_pi_apply (j,k)
  choose decode hm hRead using fun j : J=>N4_6FieldCode.exists_distribution_code (U:=V j) (hcode j)
  let D (a : (J×(ℕ×ℕ))→ℝ) (j : J) := decode j a
  have hD : Measurable D := measurable_pi_iff.2 hm
  have H := hind.comp measurable_id hD
  have he : D ∘ (fun x j=>h x (φ j)) = fun x j=>restrictDist (V j) (h x) := by
    funext x j
    apply hRead j
    intro k
    exact (restrictDist_apply (hV j) (h x) (LQGMetric.distGen (V j) k)).symm
  rwa [id_comp,he] at H

end IGBlueprint.Lib.N28_2
