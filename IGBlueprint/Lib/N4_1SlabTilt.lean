import IGBlueprint.Lib.N4_1SlabBounds
import IGBlueprint.Lib.ChartGirs

/-! Bounded Girsanov on a reflected collar. The stopped correction is
continuous through force contacts. Its Brownian integral is needed only
before the cut, even though the new noise is defined for all time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {P : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)} {β : ℝ≥0 → Ω → ℝ}

theorem tilt (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    (hm : ∀ t, Measurable[𝓕 t] fun ω => (p ω).correction q b (R ω) (cut (σ ω) t))
    (hc : ∀ ω, ContinuousOn ((p ω).correction q b (R ω)) (Icc 0 (σ ω : ℝ)))
    {L A : ℝ} (hl : 0 ≤ L) (he : ∀ ω, ∀ u ∈ Icc 0 (σ ω : ℝ), |(p ω).correction q b (R ω) u| ≤ L)
    (hb : ∀ t ω, |β (min t (σ ω)) ω| ≤ A) (hK : ∀ ω, A + L*(σ ω : ℝ) ≤ K) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ M : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓕 M Q ∧ (∀ ω, Continuous (M · ω)) ∧
      (∀ t ω, |M (min t (σ ω)) ω| ≤ K) ∧
      ∀ ω, ∀ t ≤ σ ω, M t ω = β t ω +
        ∫ u in (0 : ℝ)..t, (p ω).correction q b (R ω) u := by
  have := hβ.isProbabilityMeasure'
  let Y := fun t ω => (p ω).correction q b (R ω) (cut (σ ω) t)
  let F := fun x : ℝ => (projIcc (-L) L (neg_le_self hl) x : ℝ)
  have hf (x) : |F x| ≤ L := abs_le.mpr (projIcc _ _ (neg_le_self hl) x).property
  have hy (ω : Ω) : Continuous (Y · ω) :=
    (hc ω).comp_continuous (cut_cont _) (cut_mem _)
  obtain ⟨Q,hQ,M,hM,hMc,hchange⟩ := ChartGirs.exists_girsanov hβ hβc (Y := Y)
    hm hy (F := F) (by unfold F; fun_prop) hf K.toNNReal
  have heq (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) : M t ω = β t ω +
      ∫ u in (0 : ℝ)..t, (p ω).correction q b (R ω) u := by
    have ht' : t ≤ K.toNNReal := NNReal.coe_le_coe.mp
      (((NNReal.coe_le_coe.mpr ht).trans (h ω).time).trans (Real.le_coe_toNNReal K))
    rw [hchange ω t ht']
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hi := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) hu
    dsimp only [Y]
    rw [cut_real ht hu]
    exact congrArg Subtype.val (projIcc_of_mem (neg_le_self hl) (abs_le.mp (he ω u hi)))
  refine ⟨Q,hQ,M,hM,hMc,?_,heq⟩
  intro t ω
  rw [heq ω _ (min_le_right _ _)]
  refine (abs_add_le _ _).trans ((add_le_add (hb t ω) ?_).trans (hK ω))
  have ht := cut_mem (σ ω) t
  have hu : ∀ u ∈ uIoc 0 (cut (σ ω) t), ‖(p ω).correction q b (R ω) u‖ ≤ L := by
    intro u hu
    rw [uIoc_of_le ht.1] at hu
    rw [Real.norm_eq_abs]
    exact he ω u ⟨hu.1.le,hu.2.trans ht.2⟩
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left ht.2 hl)

end IGBlueprint.Lib.N4_1.SharedSlab
