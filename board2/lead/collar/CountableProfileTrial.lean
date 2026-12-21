import IGBlueprint.Lib.N4_1PairFieldActiveLimit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
namespace IGBlueprint.Lib.N4_1

/-- Simultaneous identities on the countable distribution coordinates
give the corresponding integrability and mean for every finite
real linear combination of them. -/
theorem observation_profile_mean {U : Window} (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ j : CoordJ, Integrable (fun z => d z*comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j)-M (comb U j)=∫ z,d z*comb U j z)
    (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Integrable (fun z => d z*observationTest U J u z) ∧
      N (observationTest U J u)-M (observationTest U J u)=∫ z,d z*observationTest U J u z := by
  have he (z : ℂ) : d z*observationTest U J u z=∑ j ∈ J,u j*(d z*comb U j z) := by
    unfold observationTest
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j J hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,TestFunction.coe_add,Pi.add_apply,
        TestFunction.coe_smul,Pi.smul_apply,smul_eq_mul,mul_add,ih]
      ring
  have he' : (fun z => d z*observationTest U J u z)=
      (fun z => ∑ j ∈ J, u j*(d z*comb U j z)) := funext he
  refine ⟨he'.symm ▸ integrable_finset_sum _ (fun j _ => (hInt j).const_mul _),?_⟩
  rw [he',integral_finset_sum _ (fun j _ => (hInt j).const_mul _)]
  simp_rw [integral_const_mul,←hmean]
  simp only [observationTest,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.observation_profile_mean
