import IGBlueprint.Lib.N6_3Hid

/-!
# Node 6.3: merger couplings up to equivalence

IG.tex 2380-2413 builds the coupling in a field whose heights are changed on a short interval
`(y-e, y)`. There the graph `A` from `0` does not have the chord law; by the interval comparison
(IG.tex 1953-1962) the two laws are only equivalent on paths missing the changed interval
("these events cover almost every original path up to equivalence").

`MergeCouplingAC` therefore asks only that the chord law restricted to the piece `E` be
absolutely continuous with respect to the law of the coupled curve `X`. This is weaker than
`N6_3Hid.MergeCoupling`, which asks for equality of laws (`MergeCoupling.toAC`), and it still
transfers null terminal germ sets (`piece_null_of_couplingAC`), so countably many such
couplings covering the chord law give node 6.3 (`n6_3_of_couplingsAC`).
-/

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N6_3MergeAC

open IGBlueprint IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N6_3Hid

/-- **A merger coupling up to equivalence** on the set `E` of chords: as `MergeCoupling`, but the
chord law restricted to `E` is only absolutely continuous with respect to the law of `X`. -/
def MergeCouplingAC (k : ℝ) (w : Word) (E : Set Curve) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : Ω → Curve) (M : Set Ω),
    Measurable X ∧ (chordal k w).restrict E ≪ P.map X ∧
    (∀ S, MeasurableSet S → S ⊆ E → 0 < P (X ⁻¹' S) → 0 < P (X ⁻¹' S ∩ M)) ∧
    (∀ᵐ ω ∂P, ω ∈ M → ∀ G, Germ stubSeq G → ((X ω).rev ∈ G ↔ Z ω ∈ G)) ∧
    ∀ G, Germ stubSeq G → termRef k (w.total .right) (w.total .left) G = 0 →
      P (M ∩ Z ⁻¹' G) = 0

/-- An exact merger coupling is a merger coupling up to equivalence. -/
theorem MergeCoupling.toAC {k : ℝ} {w : Word} {E : Set Curve} (hc : MergeCoupling k w E) :
    MergeCouplingAC k w E := by
  obtain ⟨Ω, i, P, X, Z, M, hX, hXl, hpos, hgerm, hdom⟩ := hc
  refine ⟨Ω, i, P, X, Z, M, hX, ?_, hpos, hgerm, hdom⟩
  rw [hXl]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- **A merger coupling up to equivalence dominates its piece of the chord law** on terminal germ
sets: null sets of the terminal reference are null for the reversed chord on `E`. -/
theorem piece_null_of_couplingAC {k : ℝ} {w : Word} {E : Set Curve} (hE : MeasurableSet E)
    (hc : MergeCouplingAC k w E) (G : Set Curve) (hG : Germ stubSeq G)
    (h0 : termRef k (w.total .right) (w.total .left) G = 0) :
    chordal k w (E ∩ Curve.rev ⁻¹' G) = 0 := by
  obtain ⟨Ω, _, P, X, Z, M, hX, hac, hpos, hgerm, hdom⟩ := hc
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hS : MeasurableSet (E ∩ Curve.rev ⁻¹' G) :=
    hE.inter (N17_2Rev.continuous_rev.measurable hGm)
  have hP : P (X ⁻¹' (E ∩ Curve.rev ⁻¹' G)) = 0 := by
    by_contra hne
    have hp := hpos _ hS inter_subset_left (pos_iff_ne_zero.2 hne)
    have h0' : P (X ⁻¹' (E ∩ Curve.rev ⁻¹' G) ∩ M) = 0 := by
      refine measure_mono_null_ae ?_ (hdom G hG h0)
      filter_upwards [hgerm] with ω hω hmem
      obtain ⟨⟨-, hxG⟩, hm⟩ := hmem
      exact ⟨hm, (hω hm G hG).1 hxG⟩
    exact hp.ne' h0'
  have hmap : P.map X (E ∩ Curve.rev ⁻¹' G) = 0 := by
    rw [Measure.map_apply hX hS]
    exact hP
  have hres := hac hmap
  rwa [Measure.restrict_apply hS, inter_eq_left.2 inter_subset_left] at hres

/-- **Countably many merger couplings up to equivalence covering the chord law identify the
terminal germ.** -/
theorem termIdent_of_couplingsAC {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    (E : ℕ → Set Curve) (hEm : ∀ n, MeasurableSet (E n))
    (hcov : ∀ᵐ c ∂chordal k w, ∃ n, c ∈ E n) (hc : ∀ n, MergeCouplingAC k w (E n)) :
    TermIdent k w :=
  termIdent_of_null hk hw fun G hG h0 =>
    null_of_cover E hcov fun n => piece_null_of_couplingAC (hEm n) (hc n) G hG h0

/-- **Node 6.3 from countable merger covers up to equivalence** of every legal word. -/
theorem n6_3_of_couplingsAC (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hcover : ∀ w' : Word, w'.legal → ∃ E : ℕ → Set Curve, (∀ n, MeasurableSet (E n)) ∧
      (∀ᵐ c ∂chordal k w', ∃ n, c ∈ E n) ∧ ∀ n, MergeCouplingAC k w' (E n)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  N6_3Field.n6_3_of_hid k w hk hw fun w' hw' => by
    obtain ⟨E, hEm, hcov, hc⟩ := hcover w' hw'
    exact termIdent_of_couplingsAC hk hw' E hEm hcov hc

end IGBlueprint.Lib.N6_3MergeAC
