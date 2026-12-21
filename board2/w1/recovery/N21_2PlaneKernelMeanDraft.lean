import IGBlueprint.Lib.N21_2PlaneAllTests
import IGBlueprint.Lib.N21_2KernelMean

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

theorem plane_kernel_mean_test {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω→CutRec} {K : Kernel CutRec PlaneField} [IsMarkovKernel K] {e : Ω→PlaneRay} {t : Ω→ℝ}
    (hG : ∀ φ : PlaneTest,∀ᵐ x∂P,∃ a : ℝ,(K (H x)).map (fun g=>g φ)=gaussianReal a (greenCov ((e x).outside (t x)) φ φ).toNNReal)
    (φ : PlaneTest) :
    ∀ᵐ x∂P,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ) (greenCov ((e x).outside (t x)) φ φ).toNNReal := by
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  filter_upwards [ae_all_iff.2 (fun c : CoordJ=>hG (comb ⊤ c)),
    ae_all_iff.2 (fun n=>hG (comb ⊤ (c n)-φ)),hG φ] with x hx hd ⟨a,ha⟩
  have hC : ∀ c : CoordJ,∃ a v,(K (H x)).map (fun g=>g (comb ⊤ c))=gaussianReal a v := by
    intro j
    obtain ⟨b,hb⟩ := hx j
    exact ⟨b,_,hb⟩
  have hD : ∀ n,∃ b w,(K (H x)).map (fun g=>g (comb ⊤ (c n)-φ))=gaussianReal b w := by
    intro n
    obtain ⟨b,hb⟩ := hd n
    exact ⟨b,_,hb⟩
  rw [kernelMean_test hC φ ha c hc hD]
  exact ha

theorem kernel_mean_represents_plane {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω→CutRec} {K : Kernel CutRec PlaneField} [IsMarkovKernel K]
    {p : Seed} {e : Ω→PlaneRay} {t : Ω→ℝ}
    (hGen : ∀ᵐ x∂P,(e x).generated)
    (hG : ∀ φ : PlaneTest,∀ᵐ x∂P,∃ a : ℝ,(K (H x)).map (fun g=>g φ)=gaussianReal a (greenCov ((e x).outside (t x)) φ φ).toNNReal)
    (hWindow : ∀ᵐ x∂P,∀ n : ℕ,∃ M : Fld (entranceWindow n),
      (∀ φ : Test (entranceWindow n),(K (H x)).map (fun g=>g (asTest ⊤ φ))=
        gaussianReal (M φ) (greenCov ((e x).outside (t x)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal) ∧
      ∀ k : ℤ,(e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) →
        Represents M ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-k:ℤ)*p.r)) :
    ∀ᵐ x∂P,∃ j : ℤ,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+j*p.r) := by
  filter_upwards [hGen,hWindow,ae_all_iff.2 (fun n : ℕ=>ae_all_iff.2 (fun c : CoordJ=>plane_kernel_mean_test hG (asTest ⊤ (comb (entranceWindow n) c))))] with x he hw hg
  let M := kernelMean ⊤ K (H x)
  obtain ⟨k,hk⟩ := normalTurn_int (-((e x).U (t x)))
  have hk' : (e x).U (t x)-fracTurn ((e x).U (t x))=2*π*(k:ℝ) := by
    rw [normalTurn,neg_neg] at hk
    linarith
  refine ⟨-k,?_⟩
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

end IGBlueprint.Lib.N21_2
