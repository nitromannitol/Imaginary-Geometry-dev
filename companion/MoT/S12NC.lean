import IGBlueprint.Lib.N35_4FinCho
import MoT.S12NA
import MoT.S03A8B
import MoT.SrfFan

/-!
# 12.N, part C: an independent chord has no area and its contacts have no length

Nothing is asked of the field: `qArea γ h` and `qLenOn γ J h` are finite on compacts for every `h` (vague limit, or `0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S12N

open MoT.Anc

theorem loc_area (γ : ℝ) {U : Window} (h : Fld U) : Loc (points U) (qArea γ h) := by
  refine ⟨?_, fun K hK hKU => S03A8.area_fin γ h hK hKU⟩
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H; exact (qArea_eq hμ).1
  · unfold qArea; rw [dite_eq_right H]; simp

theorem loc_len (γ : ℝ) (J : Set ℝ) (h : HField) : Loc J (qLenOn γ J h) := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (lenSeq γ h) ν
  · have e : QuantumZipper.IsVagueLimitOnR J (lenSeq γ h) (qLenOn γ J h) := by
      unfold qLenOn; rw [dite_eq_left H]; exact H.choose_spec
    exact ⟨e.1, e.2.1⟩
  · unfold qLenOn; rw [dite_eq_right H]; exact ⟨by simp, fun K _ _ => by simp⟩

theorem flat_punct : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem meas_len (γ : ℝ) : Measurable (qLen γ : HField → Measure ℝ) := by
  have h := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ flat_punct).1
  have e : (qLen γ : HField → Measure ℝ) = edgeLen γ {0}ᶜ := funext fun h => (edgeLen_half γ {0}ᶜ h).symm
  rw [e]; exact h

theorem meas_real : MeasurableSet {p : ℝ × Curve | p.1 ∈ p.2.realTrace} := by
  have : MeasurableSet {p : ℂ × Curve | p.1 ∈ p.2.finiteTrace} := Lib.N35_4FinCho.measurableSet_finite
  exact ((Complex.measurable_ofReal.comp measurable_fst).prodMk measurable_snd) this

variable {k l r : ℝ}

/-- **Clause 1.** -/
theorem miss (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    (∀ z ∈ H, ∀ᵐ c ∂adjLaw k l r, z ∉ c.finiteTrace) ∧ ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂adjLaw k l r, x ∉ c.realTrace := by
  have hw := Lib.N7_1.legal_adj hl hr
  refine ⟨fun z hz => ?_, fun x hx => Lib.N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ hw hx⟩
  exact Lib.N35_4FinCho.ae_notMem_chordal hk.1 (by linarith [hk.2]) hw.1 (ne_of_gt (show 0 < z.im from hz))

theorem prob_adj (hk : flowing k) (hl : -2 < l) (hr : -2 < r) : IsProbabilityMeasure (adjLaw k l r) :=
  Lib.StageLaw.isProbabilityMeasure_chordal hk.1 (Lib.N7_1.legal_adj hl hr).1

theorem prob_one {μ : Measure Curve} [IsProbabilityMeasure μ] : IsProbabilityMeasure (oneCurve μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance

/-- The pairs (field, curve) for which the curve has no area and its contacts have no length. -/
def Null (γ : ℝ) : Set (HField × Curve) := {p | qArea γ p.1 p.2.finiteTrace = 0 ∧ qLen γ p.1 p.2.realTrace = 0}

theorem meas_Null (γ : ℝ) : MeasurableSet (Null γ) :=
  (measurableSet_null hWin.isOpen ((S03A2M.choice_borel γ).1 hWin).1 (loc_area γ) Lib.N35_4FinCho.measurableSet_finite).inter
    (measurableSet_null isOpen_compl_singleton (meas_len γ) (loc_len γ {0}ᶜ) meas_real)

/-- One bead: a fixed field, a random chord. -/
theorem one_bead (γ : ℝ) (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : HField) : ∀ᵐ c ∂adjLaw k l r, (h, c) ∈ Null γ := by
  have := prob_adj hk hl hr
  obtain ⟨h1, h2⟩ := miss hk hl hr
  filter_upwards [null_of_points hWin.isOpen (loc_area γ h) Lib.N35_4FinCho.measurableSet_finite h1,
    null_of_points isOpen_compl_singleton (loc_len γ {0}ᶜ h) meas_real h2] with c h3 h4 using ⟨h3, h4⟩

end MoT.S12N
