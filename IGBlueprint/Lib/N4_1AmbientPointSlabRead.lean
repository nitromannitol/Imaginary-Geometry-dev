import IGBlueprint.Lib.N4_1AmbientEvolutionMeanRead
import IGBlueprint.Lib.N4_1AmbientCommonTransport

/-! The genuine positive protected Poisson coefficient has all the
boundedness, cutoff and joint-read hypotheses of image integral transport. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper InteractingSLE.Ito InteractingSLE.Coupling
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand N2_2Ito N2_2Green
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {q : ℝ} {w : Word} {W B : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ} {z : ℂ}

theorem ambient_positive_point_coeff_data (hz : z∈H) (hδ : 0<δ)
    (hW : AdaptedBefore F ζ W) (hGm : MeasurableSet[F 0] G)
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hgood : ∀ ω∈G, IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B ζ
      (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) σ δ R N ω) :
    let p := fun ω u => -ambientProtectedCoeff W ζ σ G z ω u
    IsIntegrand F p ((2/δ)^2*(N.toNNReal:ℝ)) ∧
    (∀ ω u, |p ω u|≤2/δ) ∧
    (∀ ω u, (σ ω:ℝ)<u → p ω u=0) ∧
    (∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun q => p q.2 (min q.1 (t:ℝ)))) ∧
    (∀ ω u, ContinuousWithinAt (p ω) (Ici u) u) ∧
    (∀ ω u, u≤0 → p ω u=p ω 0) := by
  intro p
  let φ := ({z}:Set ℂ).indicator (fun _ => (1:ℝ))
  have hφ : tsupport φ⊆H := by rw [singleton_point_tsupport]; exact singleton_subset_iff.2 hz
  have hzφ : z∈tsupport φ := by rw [singleton_point_tsupport]; exact mem_singleton z
  have hGc : ∀ ω∈G, ContinuousOn (W · ω) {t | (t:ℝ≥0∞)<ζ ω} := fun ω hω => (hgood ω hω).1.2.2.2.1
  obtain ⟨hg,_,_⟩ := ambient_protected_coeff_data hz hδ hW hGm hσ hgood
  refine ⟨ambient_isIntegrand_neg hg,fun ω u => ?_,fun ω u hu => ?_,
    fun t => (ambient_protected_coeff_slab hW hGc hGm hσ z t).neg,
    fun ω u => (ambient_protected_coeff_rightCont (σ:=σ) hGc z ω u).neg,
    fun ω u hu => congrArg Neg.neg (ambient_protected_coeff_nonpos (W:=W) (ζ:=ζ) (σ:=σ) (G:=G) z ω u hu)⟩
  · by_cases h : ω∈G ∧ ENNReal.ofReal u<(σ ω:ℝ≥0∞)
    · have hh := hgood ω h.1
      have hlife := h.2.trans hh.2.2.1
      have he : ambientProtectedCoeff W ζ σ G z ω u=kCoef (rpath (W · ω)) (max u 0) z := by
        simp only [ambientProtectedCoeff,pkW,h.1,h.2,hlife,hz,and_self,ite_true]
        exact N2_2Act.pk_eq_kCoef hφ hh hzφ (le_max_right u 0) (max_lt_of_ofReal_lt h.2)
      rw [show p ω u= -ambientProtectedCoeff W ζ σ G z ω u from rfl,abs_neg,he]
      exact N2_2Act.abs_kCoef_le hφ hh hδ hzφ (le_max_right u 0) (max_lt_of_ofReal_lt h.2).le
    · simp [p,ambientProtectedCoeff,h,div_nonneg zero_le_two hδ.le]
  · have hcut : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
      exact not_lt_of_ge (NNReal.le_toNNReal_of_coe_le hu.le)
    simp [p,ambientProtectedCoeff,hcut]

end IGBlueprint.Lib.N4_1
