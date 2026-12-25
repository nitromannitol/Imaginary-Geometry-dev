import MoT.S07CQ

/-!
#, piece 7.3: the reverse chordal kernel (= Lemma 7.1 of the text, `l:chordkernel`)

Text §7, "Half-plane" (`paper/parts/10-reverse.tex`, lines 86 to 145, and the paragraph after the proof).

* `chord_force`: with a force of any real weight `r`, up to the collision and through zeros where `1/Z` is integrable;
* `chord_free`: without force, driver `γ B`, for every `γ > 0`.

Both are stated for all stopping times `σ`, on `σ ≤ T`, given the driver through `σ` (repair G1 of the plan).
The hypotheses of `chord_force` are the fields of `Anc7.Driver`, written out, and the two conclusions are those of
the numbered statement `Anc.anc_7_1`; that file is not imported, so that it can import this one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S07C

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {γ r : ℝ}

/-- **Piece 7.3, with a force.** `U` is the driving point and `V` the force point of the reverse equation `eq:chordrev`
through the finite stopping time `T`, with a gap `Z = V - U` of one weak sign, `1/Z` integrable and the zeros of `Z` null.
`K` is a field in the frame at time `T` which, given the driver through `T`, is free with the mean
`(2/γ) log|z| - (r/γ) log|z - Z_T|`, modulo constants. Then for each stopping time `σ`, on `σ ≤ T`, given the driver
through `σ`, the field `K ∘ F_{σ,T} + Q log|F_{σ,T}'|` is free with the mean at time `σ`, modulo constants. -/
theorem chord_force (hγ : 0 < γ) (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P) {U V : ℝ≥0 → Ω → ℝ}
    {T : Ω → ℝ≥0} (hU : ∀ t, Measurable[𝓕 t] (U t)) (hV : ∀ t, Measurable[𝓕 t] (V t))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0))
    (hm : ∀ᵐ ω ∂P, S07A.RevMarked (fun t => U t.toNNReal ω) (fun t => V t.toNNReal ω) 0 (T ω))
    (hd : ∀ᵐ ω ∂P, ∀ t ≤ T ω,
      U t ω = U 0 ω + γ * B t ω - r * ∫ x in (0 : ℝ)..t, (V x.toNNReal ω - U x.toNNReal ω)⁻¹)
    {K : Ω → HField}
    (hK : Anc6.FreeGiven hT.measurableSpace P hWin S03F1.kerH
      (fun ω => Anc6.Frame.half.mean γ r 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) K)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
      (fun ω => Anc6.Frame.half.mean γ r 0 ((V (σ ω) ω - U (σ ω) ω : ℝ) : ℂ))
      (fun ω => chg γ hWin (S07A.FRev (fun t => U t.toNNReal ω) (σ ω) (T ω)) (K ω)) :=
  force_aux hγ hB hF hU hV hT hm hd hK hσ

/-- **Piece 7.3, without force**: driver `γ B`, mean `(2/γ) log|z|`, any `γ > 0`. -/
theorem chord_free (hγ : 0 < γ) (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {K : Ω → HField}
    (hK : Anc6.FreeGiven hT.measurableSpace P hWin S03F1.kerH (fun _ z => 2 / γ * Real.log ‖z‖) K)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Anc6.FreeGivenOn hσ.measurableSpace P {ω | σ ω ≤ T ω} hWin S03F1.kerH
      (fun _ z => 2 / γ * Real.log ‖z‖)
      (fun ω => chg γ hWin (S07A.FRev (fun t => γ * B t.toNNReal ω) (σ ω) (T ω)) (K ω)) :=
  free_aux hγ hB hF hT hK hσ

end MoT.S07C
