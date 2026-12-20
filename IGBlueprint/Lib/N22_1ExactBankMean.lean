import IGBlueprint.Lib.N21_2PlaneKernelMean
import IGBlueprint.Lib.N22_1LiftTransport

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_2 N21_3 LQGMetric

theorem kernel_mean_represents_exact_index {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω→CutRec} {K : Kernel CutRec PlaneField} [IsMarkovKernel K]
    {p : Seed} {e : Ω→PlaneRay} {t : Ω→ℝ}
    (hGen : ∀ᵐ x∂P,(e x).generated)
    (hG : ∀ φ : PlaneTest,∀ᵐ x∂P,∃ a : ℝ,(K (H x)).map (fun g=>g φ)=gaussianReal a (greenCov ((e x).outside (t x)) φ φ).toNNReal)
    (hWindow : ∀ᵐ x∂P,∀ n : ℕ,∃ M : Fld (entranceWindow n),
      (∀ φ : Test (entranceWindow n),(K (H x)).map (fun g=>g (asTest ⊤ φ))=
        gaussianReal (M φ) (greenCov ((e x).outside (t x)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
      ∀ k : ℤ,(e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) →
        Represents M ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-k:ℤ)*p.r)) :
    ∀ᵐ x∂P,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r) := by
  filter_upwards [hGen,hWindow,ae_all_iff.2 (fun n : ℕ=>ae_all_iff.2 (fun c : CoordJ=>plane_kernel_mean_test hG (asTest ⊤ (comb (entranceWindow n) c))))] with x he hw hg
  let M := kernelMean ⊤ K (H x)
  let k := (e x).index (t x)
  have hk' : (e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) := by
    rw [index_spec]
    unfold k fullTurn
    ring
  intro φ hφ
  have h0 : (0:ℂ)∉tsupport φ := fun hz=>hφ hz (mem_insert 0 _)
  obtain ⟨n,ψ,hψ⟩ := away_test_window φ h0
  obtain ⟨N,hN,hrep⟩ := hw n
  have heq : restrictField (entranceWindow n) M=N := by
    apply injective_pairJ (entranceWindow n)
    funext c
    change (restrictField (entranceWindow n) M) (comb (entranceWindow n) c)=N (comb (entranceWindow n) c)
    rw [N2_3R.restrictField_apply le_top]
    have hh := congrArg (fun μ : Measure ℝ=>∫ y,y∂μ) ((hg n c).symm.trans (hN (comb (entranceWindow n) c)))
    simpa only [integral_id_gaussianReal] using hh
  have hψ' : (ψ:ℂ→ℝ)=φ := funext fun z=>by rw [← hψ,asTest_apply_of_le le_top]
  have hSupp : tsupport ψ⊆(e x).outside (t x) := by rw [hψ']; exact hφ
  have hEval := hrep k hk' ψ hSupp
  rw [← heq,N2_3R.restrictField_apply le_top,hψ] at hEval
  simpa only [hψ'] using hEval

end IGBlueprint.Lib.N22_1
