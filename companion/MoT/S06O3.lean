import MoT.S06O3D
import MoT.S05M6A

/-!
# O3: the field read at a moving cut (text Lemma 6.1, lines 26 to 28 and 101 to 118)

Stated with the words of the numbered statements (`Anc6.slide`, `mode`, `decay`, `fresh`, `GoodModes`), so that 6.1 and
the explorations of 6.3 (`Anc6EDef`) can use it directly.

"For `H` as in O2" is read as `GoodModes H`: `goodModes_of_modeGood` with `S06O2.ae_modeGood` gives it for
all fields of O2. More than the plan asks: the rules which read the coefficients from the past are one fixed
sequence `rule n`, valid for each field which has coefficients; the whole known part `a_0 + d x + P` is a Borel function
of the past (`pastField`); the rest `fresh` is Borel in field and cut, and continuous in the cut on each test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O3

open Anc6 S05M6

/-! ## The good fields of O2 are good fields of the numbered statements -/

/-- The word `S06O2.mode` agrees with the word `Anc6.mode` on the good fields of O2. -/
theorem mode_eq {H : Fld quantumStrip} (hH : S06O2.ModeGood H) (n : ℕ) : mode n H = S06O2.mode n H := mode_eq' hH n

/-- The conclusion of O2 contains the conclusions of Lemma 6.1 in the words of the numbered statement. -/
theorem goodModes_of_modeGood {H : Fld quantumStrip} (hH : S06O2.ModeGood H) : GoodModes H := goodModes_of_modeGood' hH

/-! ## Translations: all cuts at once -/

theorem mode_slide (n : ℕ) (H : Fld quantumStrip) (x₀ x : ℝ) : mode n (slide x₀ H) x = mode n H (x + x₀) := mode_slide' n H x₀ x

theorem decay_slide (H : Fld quantumStrip) (x₀ u : ℝ) (z : ℂ) :
    decay (slide x₀ H) u z = decay H (u + x₀) (z + x₀) := decay_slide' H x₀ u z

theorem GoodModes.slide {H : Fld quantumStrip} (hH : GoodModes H) (x₀ : ℝ) : GoodModes (slide x₀ H) := goodModes_slide hH x₀

/-! ## Borel in the field and the cut -/

theorem measurable_slide : Measurable fun p : Fld quantumStrip × ℝ => slide p.2 p.1 := measurable_slide'

/-- The field left of a moving cut is a Borel function of the field and the cut. -/
theorem measurable_past : Measurable fun p : Fld quantumStrip × ℝ => past p.1 p.2 := measurable_past'

theorem measurable_rule (n : ℕ) : Measurable (rule n) := measurable_rule' n

/-- **O3, first part.** `(H, x₀) ↦ (H(· + x₀)|_{x < 0}, (a_n(x₀))_n)` is Borel on the good fields. -/
theorem measurable_cut : Measurable fun p : {H : Fld quantumStrip // GoodModes H} × ℝ =>
    (past p.1 p.2, fun n => mode n p.1.1 p.2) := by
  have h0 : Measurable fun p : {H : Fld quantumStrip // GoodModes H} × ℝ => (p.1.1, p.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h := measurable_past.comp h0
  refine h.prodMk (measurable_pi_iff.2 fun n => ?_)
  have e : (fun p : {H : Fld quantumStrip // GoodModes H} × ℝ => mode n p.1.1 p.2) =
      fun p => rule n (past p.1.1 p.2) := funext fun p => eq_rule (p.1.2.exist n) p.2
  rw [e]
  exact (measurable_rule n).comp h

/-! ## The past determines the coefficients and the harmonic continuation -/

/-- The coefficients at the cut are read from the past, for all cuts at once, by rules which depend neither on
the field nor on the cut. This needs only that `H` has an `n`-th coefficient. -/
theorem IsMode.eq_rule {n : ℕ} {H : Fld quantumStrip} {a : ℝ → ℝ} (ha : IsMode n H a) (x₀ : ℝ) :
    a x₀ = rule n (past H x₀) := S06O3.eq_rule ha x₀

/-- The same in the words of the numbered statement 6.1: `R := rule`. -/
theorem readLeft {H : Fld quantumStrip} (hH : GoodModes H) : ReadLeft rule H := fun n x₀ => S06O3.eq_rule (hH.exist n) x₀

/-- `P_{x₀}`, in the chart of the cut, is a function of the past. -/
theorem decay_eq_past {H : Fld quantumStrip} (hH : GoodModes H) (x₀ : ℝ) (z : ℂ) :
    decay H x₀ (z + x₀) = pastDecay (past H x₀) z := decay_past hH x₀ z

theorem known_eq_past {H : Fld quantumStrip} (hH : GoodModes H) (d x₀ : ℝ) :
    known d (slide x₀ H) = pastKnown d (past H x₀) := known_past hH d x₀

theorem measurable_pastDecay : Measurable fun p : Fld leftStrip × ℂ => pastDecay p.1 p.2 := measurable_pastDecay'

/-- The known part is a Borel function of the past, as a distribution on `x > 0`. -/
theorem measurable_pastField (d : ℝ) : Measurable (pastField d) := measurable_pastField' d

/-- **O3, the past and the rest.** Beyond the cut the field is a function of the past plus the rest `fresh`. -/
theorem fresh_eq {H : Fld quantumStrip} (hH : GoodModes H) (d x₀ : ℝ) :
    fresh d (slide x₀ H) = restrictField rightStrip (slide x₀ H) - pastField d (past H x₀) := by
  rw [pastField_past hH]; rfl

/-- The rest beyond a moving cut is a Borel function of the field and the cut. -/
theorem measurable_fresh (d : ℝ) : Measurable fun p : {H : Fld quantumStrip // GoodModes H} × ℝ =>
    fresh d (slide p.2 p.1.1) := by
  have h0 : Measurable fun p : {H : Fld quantumStrip // GoodModes H} × ℝ => (p.1.1, p.2) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have h1 := ((Lib.N2_3R.measurable_restrictField S03F5.right_le).comp measurable_slide).comp h0
  have h2 := ((measurable_pastField d).comp measurable_past).comp h0
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have h3 := (Lib.N2_3R.measurable_fld_iff.1 h1 φ).sub (Lib.N2_3R.measurable_fld_iff.1 h2 φ)
  have e : (fun p : {H : Fld quantumStrip // GoodModes H} × ℝ => fresh d (Anc6.slide p.2 p.1.1) φ) = fun p =>
      restrictField rightStrip (Anc6.slide p.2 p.1.1) φ - pastField d (past p.1.1 p.2) φ :=
    funext fun p => by rw [fresh_eq p.1.2]; rfl
  rw [e]
  exact h3

/-- A Borel function of what is known is known. -/
theorem known_comp {Ω α β : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {f : α → β} (hf : Measurable f) {g : Ω → α} (hg : KnownBy 𝒟 P g) :
    KnownBy 𝒟 P fun ω => f (g ω) := by
  obtain ⟨k, hk, he⟩ := hg
  exact ⟨fun ω => f (k ω), fun s hs => hk (hf hs), he.fun_comp f⟩

/-- What is observed of the past is observed of the coefficients and of the harmonic continuation. `𝒟` is any
σ-algebra, `H ω` the field in the chart of the cut. -/
theorem knownBy_past {Ω : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Fld quantumStrip} (hH : ∀ᵐ ω ∂P, GoodModes (H ω))
    (h : KnownBy 𝒟 P fun ω => restrictField leftStrip (H ω)) (d : ℝ) :
    (KnownBy 𝒟 P fun ω n => mode n (H ω) 0) ∧ (∀ z, KnownBy 𝒟 P fun ω => decay (H ω) 0 z) ∧
      KnownBy 𝒟 P fun ω => regular rightStrip (known d (H ω)) := by
  have key : ∀ᵐ ω ∂P, past (H ω) 0 = restrictField leftStrip (H ω) :=
    Eventually.of_forall fun ω => by rw [past, slide_zero]
  refine ⟨?_, fun z => ?_, ?_⟩
  · refine (known_comp (measurable_pi_iff.2 measurable_rule) h).congr ?_
    filter_upwards [hH, key] with ω h1 h2
    funext n
    rw [S06O3.eq_rule (h1.exist n) 0, h2]
  · refine (known_comp (measurable_pastDecay.comp (measurable_id.prodMk (measurable_const (a := z)))) h).congr ?_
    filter_upwards [hH, key] with ω h1 h2
    have h3 := decay_past h1 0 z
    rw [h2, Complex.ofReal_zero, add_zero] at h3
    exact h3.symm
  · refine (known_comp (measurable_pastField d) h).congr ?_
    filter_upwards [hH, key] with ω h1 h2
    have h3 := pastField_past h1 d 0
    rwa [h2, slide_zero] at h3

/-! ## Continuity in the cut -/

/-- The translated field is continuous in the cut on each test, for every field. -/
theorem continuous_slide (H : Fld quantumStrip) (φ : Test quantumStrip) : Continuous fun x₀ => slide x₀ H φ := continuous_slide' H φ

/-- **O3, second part.** For a test `φ` on `x > 0` the function `x₀ ↦ ∫ φ P_{x₀}(· + x₀)` is continuous. -/
theorem continuous_decay {H : Fld quantumStrip} (hH : GoodModes H) (φ : Test rightStrip) :
    Continuous fun x₀ : ℝ => ∫ z, decay H x₀ (z + x₀) * φ z := continuous_decay' hH φ

/-- So the rest beyond the cut is continuous in the cut on each test. -/
theorem continuous_fresh {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) (φ : Test rightStrip) :
    Continuous fun x₀ : ℝ => fresh d (slide x₀ H) φ := continuous_fresh' hH d φ

end MoT.S06O3
