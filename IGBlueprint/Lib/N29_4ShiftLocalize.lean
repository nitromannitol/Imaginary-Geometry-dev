import IGBlueprint.Lib.N29_4ShiftMeasurable
import IGBlueprint.Lib.N29_4GreenFamily

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Conditioning a martingale on a positive-probability initial event
preserves its martingale property in the original filtration. -/
theorem martingale_initial_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y F P) {D : Set Ω} (hD : MeasurableSet[F 0] D) (h0 : P D ≠ 0) :
    Martingale Y F ((P D)⁻¹ • P.restrict D) := by
  let Q := (P D)⁻¹ • P.restrict D
  have hDm : MeasurableSet D := F.le 0 D hD
  have hQ : IsProbabilityMeasure Q := ⟨by
    simp only [Q,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top P D)⟩
  have hi (t : ℝ≥0) : Integrable (Y t) Q := (hY.integrable t).restrict.smul_measure
    (ENNReal.inv_ne_top.2 h0)
  refine ⟨hY.1,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t) (fun A _ _ => (hi s).integrableOn)
    (fun A hA _ => ?_) (hY.1 s).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := F.le s A hA
  have hAD : MeasurableSet[F s] (A ∩ D) := hA.inter (F.mono zero_le D hD)
  simp only [Q,Measure.restrict_smul,integral_smul_measure,Measure.restrict_restrict hAm]
  rw [hY.setIntegral_eq hst hAD]

/-- A strict-localized Green martingale remains such under conditioning
on an initial event. -/
theorem greenLocal_initial_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {ζ : Ω → WithTop ℝ≥0} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsContLocalMartingaleBefore F P ζ Y) {D : Set Ω} (hD : MeasurableSet[F 0] D) (h0 : P D ≠ 0) :
    IsContLocalMartingaleBefore F ((P D)⁻¹ • P.restrict D) ζ Y := by
  obtain ⟨hc,σ,hσ,hσζ,hσlim,hσm⟩ := hY
  exact ⟨Measure.ae_smul_measure (ae_restrict_of_ae hc) _,σ,hσ,hσζ,
    Measure.ae_smul_measure (ae_restrict_of_ae hσlim) _,fun n => martingale_initial_cond (hσm n) hD h0⟩

theorem greenBrackets_initial_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} {M : ChordMeans Ω}
    (h : GreenBrackets P F X M) {D : Set Ω} (hD : MeasurableSet[F 0] D) (h0 : P D ≠ 0) :
    GreenBrackets ((P D)⁻¹ • P.restrict D) F X M :=
  ⟨fun φ => greenLocal_initial_cond (h.1 φ) hD h0,fun φ ψ => greenLocal_initial_cond (h.2 φ ψ) hD h0⟩

/-- The nonzero-period branch admits an initial measurable scalar shift,
equal to the integer mass at every positive dense cut, and the full
dense formula with this constant shift. -/
theorem shifted_initial_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (hF : F.IsRightContinuous) {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {M : ChordMeans Ω} (hm : IsMeanProcess P F X h M) (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ} {p : ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t*p) (M x t))
    (hp : AllowedShifts P F X w S W n p) (hp0 : 0 < p) :
    ∃ V : Ω → ℝ≥0 → ℝ, ∃ e : Ω → ℝ, Measurable[F 0] e ∧
      (∀ᵐ x ∂P, (X x).capContinuous (V x) ∧ EqOn (V x) (W x) (S x)) ∧
      (∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
        Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ V x s ∈ B}) ∧
      ∀ᵐ x ∂P, Dense (S x) ∧ (∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t) ∧
        (0 < (X x).cap t → n x t*p = e x)) := by
  obtain ⟨V,N,hV,hK,hC⟩ := ae_constant_shift_formula hX hq hw b hs hp hp0 hc
  let m := fun x => (N x : ℝ)*p
  have hS : ∀ᵐ x ∂P, Dense (S x) ∧ (X x).capContinuous (V x) ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (m x) (M x t) := by
    filter_upwards [hs,hV,hC] with x hx hv hc'
    exact ⟨hx.1,hv.1,fun t ht => (hc' t ht).1⟩
  obtain ⟨e,he,heq⟩ := measurable_initial_of_positive_versions hF (fun t ht =>
    shift_measurable_positive hX hA hq hw b hm hc hS hK ht)
  refine ⟨V,e,he,hV,hK,?_⟩
  filter_upwards [hs,hC,heq] with x hx hy hz
  refine ⟨hx.1,fun t ht => ?_⟩
  rw [←hz]
  exact ⟨(hy t ht).1,fun ht' => by rw [(hy t ht).2 ht']⟩

end IGBlueprint.Lib.N29_4
