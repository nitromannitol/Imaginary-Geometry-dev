import IGBlueprint.Lib.N24_4Ground
import QuantumZipper.Proofs.GFF.K3.GreenH

/-! Bilinearity on the full gradient space even if tests meet the grounded set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4

def groundedVector (U : Set ℂ) (f : ℂ → ℝ) : GradSpace univ :=
  rieszVec univ (zeroSpace U) (testMeasPos f) - rieszVec univ (zeroSpace U) (testMeasNeg f)

def Grounded (U : Set ℂ) (f : ℂ → ℝ) : Prop :=
  IsAdmissibleDual univ (zeroSpace U) (testMeasPos f) ∧
  IsAdmissibleDual univ (zeroSpace U) (testMeasNeg f)

theorem grounded_mem (U : Set ℂ) (f : ℂ → ℝ) :
    groundedVector U f ∈ gradClosure univ (zeroSpace U) :=
  Submodule.sub_mem _ rieszVec_mem rieszVec_mem

theorem signed_pair {U : Set ℂ} {f g : ℂ → ℝ} (hf : Grounded U f) (hg : Grounded U g) :
    zeroGFFTestCov U f g = ⟪groundedVector U f,groundedVector U g⟫ := by
  unfold zeroGFFTestCov groundedVector
  rw [ground_cov hf.1 hg.1,ground_cov hf.1 hg.2,ground_cov hf.2 hg.1,ground_cov hf.2 hg.2,
    inner_sub_left,inner_sub_right,inner_sub_right]
  ring

theorem signed_test {U : Set ℂ} (hp : ∃ u ∈ zeroSpace U, 0 < dirichletEnergyOn univ u)
    {f : ℂ → ℝ} (hf : Grounded U f) (hc : Continuous f) {u : ℂ → ℝ} (hu : u ∈ zeroSpace U) :
    ⟪groundedVector U f,gradFeat univ u⟫ = ∫ z, f z * u z := by
  have hi (w : ℂ → ℝ) (hw : Continuous w) : Integrable (fun z => w z * u z) :=
    (hw.mul hu.1.continuous).integrable_of_hasCompactSupport hu.2.1.mul_left
  rw [groundedVector,inner_sub_left,pair_rieszVec (ground_space U) hf.1 hp u hu,
    pair_rieszVec (ground_space U) hf.2 hp u hu,integral_testMeasPos_K3 hc.measurable,
    integral_testMeasNeg_K3 hc.measurable,
    ← integral_sub (hi (fun z => max (f z) 0) (hc.max continuous_const)) (hi (fun z => max (-f z) 0) (hc.neg.max continuous_const))]
  simp_rw [← sub_mul,max_sub_max_neg_K3]

theorem signed_add {U : Set ℂ} {f g : ℂ → ℝ} (hf : Grounded U f) (hg : Grounded U g)
    (hs : Grounded U (f+g)) (hfc : Continuous f) (hgc : Continuous g) :
    groundedVector U (f+g) = groundedVector U f + groundedVector U g := by
  let d := groundedVector U (f+g) - (groundedVector U f + groundedVector U g)
  have hd : d ∈ gradClosure univ (zeroSpace U) := Submodule.sub_mem _ (grounded_mem _ _)
    (Submodule.add_mem _ (grounded_mem _ _) (grounded_mem _ _))
  apply sub_eq_zero.mp
  by_cases hp : ∃ u ∈ zeroSpace U, 0 < dirichletEnergyOn univ u
  · have hclosed : IsClosed {w | ⟪d,w⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    suffices ∀ w ∈ gradFeat univ '' zeroSpace U, ⟪d,w⟫ = 0 from
      inner_self_eq_zero.mp (closure_minimal this hclosed (ground_dense hd) : ⟪d,d⟫ = 0)
    rintro _ ⟨u,hu,rfl⟩
    unfold d
    rw [inner_sub_left,inner_add_left,signed_test hp hs (hfc.add hgc) hu,
      signed_test hp hf hfc hu,signed_test hp hg hgc hu]
    simp only [Pi.add_apply,add_mul]
    apply sub_eq_zero.mpr
    exact integral_add (f := fun z => f z * u z) (g := fun z => g z * u z)
      ((hfc.mul hu.1.continuous).integrable_of_hasCompactSupport hu.2.1.mul_left)
      ((hgc.mul hu.1.continuous).integrable_of_hasCompactSupport hu.2.1.mul_left)
  · exact eq_zero_of_mem_gradClosure_of_nopos (ground_space U) hp hd

end IGBlueprint.Lib.N24_4
