import IGBlueprint.Lib.N4_1LaunchLawAssembly
import IGBlueprint.Lib.N4_1LaunchPathPair

/-! The common reference path comparison supplies the two actual experiment
marginals. Conditional field equivalence then gives the full frozen law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem experiment_path_equiv {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    Equivalent (A.experiment N q).fst (B.experiment N q).fst := by
  obtain ⟨eA,XA,fA,hCCA,hLawA⟩ := exists_paired_launch_coupling hq hA.1.1
  obtain ⟨eB,XB,fB,hCCB,hLawB⟩ := exists_paired_launch_coupling hq hB.1.1
  rw [experiment_fst_of_coupling hq hN hA hLawA,experiment_fst_of_coupling hq hN hB hLawB]
  exact launch_path_pair_ac hq hN hA hB hAB hCCA hCCB

theorem experiment_equiv_of_field_fibers {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    [IsFiniteMeasure (A.experiment N q)] [IsFiniteMeasure (B.experiment N q)]
    (hF : ∀ᵐ c ∂(A.experiment N q).fst,
      Equivalent ((A.experiment N q).condKernel c) ((B.experiment N q).condKernel c)) :
    Equivalent (A.experiment N q) (B.experiment N q) := by
  have hP := experiment_path_equiv hq hN hA hB hAB
  exact ⟨ac_of_conditional_fields hP.1 (hF.mono fun _ h => h.1),
    ac_of_conditional_fields hP.2 (hP.2.ae_le (hF.mono fun _ h => h.2))⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.experiment_path_equiv
#print axioms IGBlueprint.Lib.N4_1.experiment_equiv_of_field_fibers
