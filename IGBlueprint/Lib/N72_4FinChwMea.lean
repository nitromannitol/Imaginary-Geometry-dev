import IGBlueprint.Lib.N72_4FinMrgExt
import IGBlueprint.Lib.N39_2FinMeas

/-!
# Node 72.4, part 3 (the chord world): events which are measurable in the start of the line, and Fubini

`meas_hits`, `meas_nea`: the events `Hits ξ F c d` and `Nea ξ F c d` are measurable in `(ξ, c, d)` jointly. `ae_ae_of`: when a measurable event `N` holds, for each `ξ`, almost surely
on a set `A` (not measurable), then almost surely on `A` it holds for almost every `ξ`. `coset_pos`: a set of reals which meets almost every coset of `ℚ` is not null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Hits FirstOff measurableSet_firstOff)
open IGBlueprint.Lib.N62_6Fin.Qk (Nea Til isClosed_til)

local notation "I" => unitInterval

/-- The time set of the contacts. -/
def tK : Set ((ℝ × RawCurve × RawCurve) × I) := {z | translate (z.1.1 : ℂ) (z.1.2.2 z.2) ∈ range z.1.2.1}

theorem cont_mv : Continuous fun z : (ℝ × RawCurve × RawCurve) × I => translate (z.1.1 : ℂ) (z.1.2.2 z.2) :=
  N39_2Fin.continuous_act.comp ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).eval continuous_snd))

theorem tK_closed : IsClosed tK := by
  have hev : Continuous fun z : ((ℝ × RawCurve × RawCurve) × I) × I => z.1.1.2.1 z.2 :=
    (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).eval continuous_snd
  have e : tK = Prod.fst '' {z : ((ℝ × RawCurve × RawCurve) × I) × I | z.1.1.2.1 z.2 = translate (z.1.1.1 : ℂ) (z.1.1.2.2 z.1.2)} := by
    ext z; constructor
    · rintro ⟨s, hs⟩; exact ⟨(z, s), hs, rfl⟩
    · rintro ⟨⟨z', s⟩, hs, rfl⟩; exact ⟨s, hs⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hev (cont_mv.comp continuous_fst))

theorem meas_rep : Measurable fun z : ℝ × Curve × Curve => (z.1, z.2.1.rep, z.2.2.rep) :=
  measurable_fst.prodMk ((CurveRepMeasurable.measurable_rep.comp (measurable_fst.comp measurable_snd)).prodMk
    (CurveRepMeasurable.measurable_rep.comp (measurable_snd.comp measurable_snd)))

/-- **The first contact is off `F`**, jointly. -/
theorem meas_hits {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : ℝ × Curve × Curve | Hits z.1 F z.2.1 z.2.2} := by
  have hL : IsClosed (tK ∩ {z | translate (z.1.1 : ℂ) (z.1.2.2 z.2) ∈ F}) := tK_closed.inter (hF.preimage cont_mv)
  have hm := measurableSet_firstOff tK_closed hL inter_subset_left
  have e : {z : ℝ × Curve × Curve | Hits z.1 F z.2.1 z.2.2} = (fun z : ℝ × Curve × Curve => (z.1, z.2.1.rep, z.2.2.rep)) ⁻¹'
      FirstOff tK (tK ∩ {z | translate (z.1.1 : ℂ) (z.1.2.2 z.2) ∈ F}) := by
    ext z
    constructor
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h1, fun h => h2 h.2, h3⟩
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h1, fun h => h2 ⟨h1, h⟩, h3⟩
  rw [e]
  exact meas_rep hm

/-- **A contact inside of `F`**, jointly. -/
theorem meas_nea {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : ℝ × Curve × Curve | Nea z.1 F z.2.1 z.2.2} :=
  meas_rep (isClosed_til tK_closed (hF.preimage cont_mv)).measurableSet

theorem meas_nic {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : ℝ × Curve × Curve | Nic z.1 F z.2.1 z.2.2} := by
  simp only [nic_iff]
  exact (meas_hits rl_closed).inter (meas_nea hF)

/-! ### Fubini -/

/-- **From each point to almost every point**, on a set which need not be measurable. -/
theorem ae_ae_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {N : Set (ℝ × Ω)} (hN : MeasurableSet N)
    (H : ∀ ξ : ℝ, ∀ᵐ ω ∂P, ω ∈ A → (ξ, ω) ∈ N) : ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ ξ : ℝ, (ξ, ω) ∈ N := by
  have h1 : (volume.prod (P.restrict A)) Nᶜ = 0 := by
    rw [Measure.prod_apply hN.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ξ => ?_)
    show P.restrict A (Prod.mk ξ ⁻¹' Nᶜ) = 0
    rw [Measure.restrict_apply (measurable_prodMk_left hN.compl)]
    refine measure_mono_null ?_ (ae_iff.1 (H ξ))
    rintro ω ⟨h2, h3⟩ h4
    exact h2 (h4 h3)
  have hm : Measurable fun ω => volume ((fun ξ : ℝ => (ξ, ω)) ⁻¹' Nᶜ) := measurable_measure_prodMk_right hN.compl
  rw [Measure.prod_apply_symm hN.compl, lintegral_eq_zero_iff hm] at h1
  have h2 : MeasurableSet {ω | volume ((fun ξ : ℝ => (ξ, ω)) ⁻¹' Nᶜ) = 0}ᶜ := (hm (measurableSet_singleton 0)).compl
  have h3 : P.restrict A {ω | volume ((fun ξ : ℝ => (ξ, ω)) ⁻¹' Nᶜ) = 0}ᶜ = 0 := h1
  rw [Measure.restrict_apply h2] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω h4 h5
  by_contra h6
  exact h4 ⟨h6, h5⟩

/-- **A set which meets almost every coset of the rationals is not null.** -/
theorem coset_pos {S : Set ℝ} (H : ∀ᵐ ζ : ℝ, ∃ r : ℚ, ζ + r ∈ S) : volume S ≠ 0 := by
  intro h0
  have h1 : volume (⋃ r : ℚ, (fun ζ : ℝ => ζ + r) ⁻¹' S) = 0 := measure_iUnion_null fun r => by rw [measure_preimage_add_right]; exact h0
  have h2 : ∀ᵐ ζ : ℝ, False := by
    filter_upwards [H, measure_eq_zero_iff_ae_notMem.1 h1] with ζ ⟨r, hr⟩ h3 using h3 (mem_iUnion.2 ⟨r, hr⟩)
  have h3 := ae_iff.1 h2
  simp at h3

/-- A set which is not null has points off each null set. -/
theorem off_null {S N : Set ℝ} (hS : volume S ≠ 0) (hN : volume N = 0) : ∃ ξ ∈ S, ξ ∉ N := by
  by_contra hn
  push Not at hn
  exact hS (measure_mono_null hn hN)

/-- A set which is not null right of `y`, is not null right of `y + δ`. -/
theorem right_pos {S : Set ℝ} {y : ℝ} (hS : volume (S ∩ Ioi y) ≠ 0) : ∃ δ > 0, volume (S ∩ Ioi (y+δ)) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine hS (measure_mono_null ?_ (measure_iUnion_null fun n : ℕ => hn (1 / ((n:ℝ) + 1)) (by positivity)))
  rintro x ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Ioi.1 h2))
  exact mem_iUnion.2 ⟨n, h1, by show y + 1 / ((n:ℝ) + 1) < x; linarith⟩

end IGBlueprint.Lib.N72_4Fin.Mg
