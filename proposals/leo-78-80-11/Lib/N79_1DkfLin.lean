import IGBlueprint.Lib.N79_1DkfSec

/-!
# Node 79.1: the measurable lines up to every level

`Lines s` says that the line `s` exists in the reference; it is proved for the first line, and for the second line it follows from `ForeGapStep`. `exists_stopped_line` and
`lines_driven` of `GaLines79` are repeated here with proved inputs (proofs of the other group, unchanged).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1Fof (ForeGapStep)

/-- The line `s` in the reference. -/
def Lines (s : Bool) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → ∀ x ∈ Ioo 0 I.modulus,
  ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
    ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h s x y.2 ∧ (s = false → Driven I y.2)

theorem lines_false : Lines false := fun _ _ hp hI hs _ hx => first_reference hp hI hs (hI.2.2.2.2.2.2.2.1) hx

theorem lines_true (h : ForeGapStep) : Lines true := fun _ _ hp hI hs _ hx => second_reference h hp hI hs (hI.2.2.2.2.2.2.2.1) hx

/-- **The measurable stopped line.** -/
theorem stopped_line {s : Bool} (hL : Lines s) {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, StoppedLine p I h s x (F h) ∧ (s = false → Driven I (F h)) := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hx' : mid I x ∈ Ioo 0 I.modulus := ⟨by unfold mid; linarith [hx.1, hx.2], by unfold mid; linarith [hx.2]⟩
  obtain ⟨hμ, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  obtain ⟨ν', hν', hf, hR'⟩ := hL p I hp hI hs x hx
  rw [← hf] at hac
  obtain ⟨ν, hν, hfst, hR⟩ := transfer (I.gaussian p) (restrictField (collar I (mid I x))) (N25_2.measurable_restrictField hle) ν' hac
    (R := fun h A => StoppedLine p I h s x A ∧ (s = false → Driven I A)) hR'
  have huniq : ∀ᵐ h ∂ν.fst, ∀ A B : Curve,
      (StoppedLine p I h s x A ∧ (s = false → Driven I A)) → (StoppedLine p I h s x B ∧ (s = false → Driven I B)) → A = B := by
    rw [hfst]
    filter_upwards [linesNested p I hp hI hs s] with h hn A B hA hB
    rcases hn A B hA.1.1 hB.1.1 with hAB | hBA
    · exact stopped_unique hAB hA.1.2.1 hB.1.2.2
    · exact (stopped_unique hBA hB.1.2.1 hA.1.2.2).symm
  have := point_mass ν (R := fun h A => StoppedLine p I h s x A ∧ (s = false → Driven I A)) hR huniq
  rwa [hfst] at this

/-- **Every line of the first path is driven.** No open input. -/
theorem linesDriven (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A → Driven I A := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hx : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self hm h2
    have h4 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
    exact ⟨by linarith, by linarith⟩
  choose F _ hF using fun n => stopped_line lines_false hp hI hs (hx n)
  filter_upwards [linesNested p I hp hI hs false, ae_all_iff.2 hF] with h hn hF' A hA
  obtain ⟨M, hM, hb⟩ := trace_bound I hm A hA.2.2.2.1
  obtain ⟨n, hn'⟩ := exists_nat_gt (I.modulus / (I.modulus - M))
  have hxn : M < I.modulus - I.modulus / ((n : ℝ) + 2) := by
    have h1 : 0 < I.modulus - M := by linarith
    have h2 : I.modulus / ((n : ℝ) + 2) < I.modulus - M := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn'
      nlinarith
    linarith
  have hB := hF' n
  rcases hn A (F n h) hA hB.1.1 with hAB | hBA
  · exact N80_3Fin.Nod.driven_prefix I hI A (F n h) hAB hB.1.1.2.1 hB.1.1.2.2.2.1 (hB.2 rfl) hA.2.2.1
  · exfalso
    obtain ⟨u, hu, e⟩ := hBA
    obtain ⟨w, hw, hwf⟩ := hB.1.2.1
    have h1 : pt w ∈ A.trace := by
      refine ⟨u, hu, ?_⟩
      rw [hwf, ← e, N31_6.finish_part]
    have := hb w h1
    have hw' : w.re = I.modulus - I.modulus / ((n : ℝ) + 2) := hw
    linarith

/-- The stopped lines at the levels of `linesGiven`, measurable. -/
theorem level_line {s : Bool} (hL : Lines s) {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) {n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) < I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧
      (∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
      (F h).firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1 := by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨F, hF, hae⟩ := stopped_line hL hp hI hs (x := I.modulus - 1 / ((n : ℝ) + 1)) ⟨by linarith, by linarith⟩
  refine ⟨F, hF, hae.mono fun h hh' => ?_⟩
  have hh := hh'.1
  obtain ⟨w, hw, he⟩ := hh.2.1
  exact ⟨hh.1, ⟨w, he.symm, hw⟩, hh.2.2⟩

/-- The pieces `Nested` and `DrivenLines` of 79.1, proved. -/
theorem nested (p : PairParameters) (hp : p.good) : Root79Transport.Nested p := fun I hI hs => linesNested p I hp hI hs false

theorem drivenLines (p : PairParameters) (hp : p.good) : Root79Transport.DrivenLines p := fun I hI hs => linesDriven p I hp hI hs

/-- `DrivenLines` in the words of `GaLines79`. -/
theorem linesDriven' : type_of% @QLines.lines_driven := fun p I hp hI hs _ => linesDriven p I hp hI hs

end IGBlueprint.Lib.N79_1Dkf
