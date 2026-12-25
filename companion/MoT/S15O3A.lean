import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.S03F2D

/-!
# 15.O3, part A: functions in `L²_loc`; almost sure properties of an image law

* `neg_l2`: a function which is square integrable on the compact subsets of `U` is in `H^{-s}_loc(U)`, `s ≥ 0`.
* `add_cont`: clause 5 of 15.O3.
* `ae_map_law`: an almost sure property of `X` holds for almost every point of the image law, for s-finite measures and without
  measurability of the property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O3

variable {U : Window}

/-- Square integrable on the compact subsets of `U`. -/
def L2On (U : Window) (u : ℂ → ℝ) : Prop := ∀ K ⊆ points U, IsCompact K → MemLp u 2 (volume.restrict K)

theorem L2On.loc {u : ℂ → ℝ} (hu : L2On U u) : LocallyIntegrableOn u (points U) := by
  refine (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).2 fun K hK hKc => ?_
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact (hu K hK hKc).integrable (by norm_num)

theorem l2_cont {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : L2On U u := by
  intro K hK hKc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hc := hu.mono hK
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hc.aestronglyMeasurable hKc.measurableSet) C
    ((ae_restrict_iff' hKc.measurableSet).2 (Eventually.of_forall hC))

theorem neg_l2 {u : ℂ → ℝ} (hu : L2On U u) {s : ℝ} (hs : 0 ≤ s) : NegSobolev s (regular U u) := by
  intro K hK hKc
  have hL := hu K hK hKc
  have hi := hL.integrable_sq
  set A := ∫ z in K, u z ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  refine ⟨A + 1, by positivity, fun φ hφ => ?_⟩
  have h0 : ∀ z ∉ K, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
  have hφ2 : MemLp (φ : ℂ → ℝ) 2 (volume.restrict K) := (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict K
  have h1 : ∫ z, u z * φ z = ∫ z in K, u z * φ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h0 z hz, mul_zero]).symm
  have h2 : ∫ z in K, φ z ^ 2 = ∫ z, φ z ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h0 z hz]; norm_num
  have h3 := LQGMetric.MarkovVer2.sq_integral_mul_le hi hφ2.integrable_sq (hL.integrable_mul hφ2)
  have h4 := Lib.N9_5Fin.l2_le hs φ
  have h5 : 0 ≤ ∫ z, φ z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Lib.N25_2.regular_apply hu.loc, h1]
  rw [h2] at h3
  calc (∫ z in K, u z * φ z) ^ 2 ≤ A * ∫ z, φ z ^ 2 := h3
    _ ≤ (A + 1) * ∫ z, φ z ^ 2 := by nlinarith
    _ ≤ (A + 1) * IGBlueprint.sobolevSq s φ := by gcongr

/-- **15.O3, clause 5.** -/
theorem add_cont {u : ℂ → ℝ} {h : Fld U} (hu : ContinuousOn u (points U)) {s : ℝ} (hs : 0 ≤ s) (hh : NegSobolev s h) :
    NegSobolev s (h + regular U u) := Lib.N9_5Fin.neg_add hh (neg_l2 (l2_cont hu) hs)

/-- An almost sure property of `X` holds for almost every point of its image law. -/
theorem ae_map_law {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E] [StandardBorelSpace E]
    {μ : Measure Ω} [SFinite μ] {X : Ω → E} (hX : AEMeasurable X μ) {p : E → Prop} (h : ∀ᵐ ω ∂μ, p (X ω)) :
    ∀ᵐ x ∂(μ.map X), p x := by
  by_cases h0 : μ = 0
  · subst h0; simp
  have : NeZero μ := ⟨h0⟩
  have h1 : ∀ᵐ ω ∂μ.toFinite, p (hX.mk X ω) := by
    rw [ae_toFinite]
    filter_upwards [h, hX.ae_eq_mk] with ω h1 h2
    rw [← h2]; exact h1
  have h2 := S03F2.ae_law hX.measurable_mk h1
  rw [Measure.map_congr hX.ae_eq_mk]
  exact ((absolutelyContinuous_toFinite μ).map hX.measurable_mk).ae_le h2

end MoT.S15O3
