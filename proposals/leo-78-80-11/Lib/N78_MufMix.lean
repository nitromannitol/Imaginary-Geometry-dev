import IGBlueprint.Lib.N78_MufDrw

/-!
# Node 78.1: free pieces, from a finer condition to a coarser one

`joint_pieces`: free pieces fix the joint law of all pieces. `mix`: if the pieces are free given a finer variable `V`, and `w = h V`, they are free given `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

/-- All pieces of a path. -/
def allPieces (w : AnnularCut × Curve) (s : Bool) (B : Curve) (D : full w.1 w.2 s) : Curve := D.1.piece B

theorem measurable_allPieces (w : AnnularCut × Curve) (s : Bool) : Measurable (allPieces w s) :=
  Measurable.of_eval fun D => N79_1Rul.measurable_piece D.1

/-- Free pieces, read on the joint law. -/
theorem pieces_iff {p : PairParameters} {w : AnnularCut × Curve} {s : Bool} [Countable (full w.1 w.2 s)] {κ : Measure Curve} [IsProbabilityMeasure κ]
    [∀ D : full w.1 w.2 s, IsProbabilityMeasure (inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1)))] :
    Pieces p w s κ ↔ (∀ᵐ B ∂κ, w.1.ordered (if s then (w.2, B) else (B, w.2))) ∧
      κ.map (allPieces w s) = Measure.infinitePi fun D : full w.1 w.2 s => inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1)) := by
  have hm : ∀ D : full w.1 w.2 s, Measurable fun B : Curve => D.1.piece B := fun D => N79_1Rul.measurable_piece D.1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have := (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (D : full w.1 w.2 s) (B : Curve) => D.1.piece B) hm).1 h3
    refine this.trans (congrArg Measure.infinitePi (funext fun D => (h2 D.1 D.2).2))
  · rintro ⟨h1, h2⟩
    have h3 : ∀ D : full w.1 w.2 s, κ.map (fun B => D.1.piece B) = inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1)) := fun D => by
      rw [← Measure.infinitePi_map_eval (fun D : full w.1 w.2 s => inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1))) D, ← h2,
        Measure.map_map (measurable_pi_apply D) (measurable_allPieces w s)]
      rfl
    refine ⟨h1, fun D hD => ⟨(N79_1Rul.measurable_piece D).aemeasurable, h3 ⟨D, hD⟩⟩, ?_⟩
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (D : full w.1 w.2 s) (B : Curve) => D.1.piece B) hm).2 ?_
    exact h2.trans (congrArg Measure.infinitePi (funext fun D => (h3 D).symm))

/-- The laws of the pieces are probability laws if the pieces are free under some law. -/
theorem pieces_prob {p : PairParameters} {w : AnnularCut × Curve} {s : Bool} {κ : Measure Curve} [IsProbabilityMeasure κ] (h : Pieces p w s κ)
    (D : full w.1 w.2 s) : IsProbabilityMeasure (inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1))) := by
  rw [← (h.2.1 D.1 D.2).2]
  exact (Measure.isProbabilityMeasure_map_iff (N79_1Rul.measurable_piece D.1).aemeasurable).2 inferInstance

/-- A mean of laws with free pieces has free pieces. -/
theorem pieces_mean {p : PairParameters} {w : AnnularCut × Curve} {s : Bool} (hI : w.1.marked) (hs : w.1.separated) {X : Type} [MeasurableSpace X]
    {L : Measure X} [IsProbabilityMeasure L] {K : Kernel X Curve} [IsMarkovKernel K] (h : ∀ᵐ v ∂L, Pieces p w s (K v)) :
    Pieces p w s (L.bind K) := by
  obtain ⟨v₀, h₀⟩ := h.exists
  obtain ⟨A, hA⟩ := h₀.1.exists
  have hc : Countable (full w.1 w.2 s) := (N78_Mok.full_countable hI hs hA).to_subtype
  have hpr := pieces_prob h₀
  have hb : IsProbabilityMeasure (L.bind K) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
    simp
  refine pieces_iff.2 ⟨?_, ?_⟩
  · have h1 : ∀ᵐ v ∂L, ∀ᵐ B ∂K v, w.1.ordered (if s then (w.2, B) else (B, w.2)) := h.mono fun v k => k.1
    have ana := (N78_Mok.ordered_ana hI.2.2.2.1 w.2 s).null (L.bind K)
    obtain ⟨t, ht, hm, he⟩ := ana.compl.exists_measurable_subset_ae_eq
    show (L.bind K) {B | w.1.ordered (if s then (w.2, B) else (B, w.2))}ᶜ = 0
    rw [← measure_congr he, Measure.bind_apply hm K.measurable.aemeasurable]
    exact (lintegral_congr_ae (h1.mono fun v k => measure_mono_null ht k)).trans lintegral_zero
  · refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply (measurable_allPieces w s) hE, Measure.bind_apply ((measurable_allPieces w s) hE) K.measurable.aemeasurable]
    have h1 : ∀ᵐ v ∂L, K v (allPieces w s ⁻¹' E)
        = (Measure.infinitePi fun D : full w.1 w.2 s => inChart D.1.chart (chordal p.q (w.1.word p s w.2 D.1))) E := h.mono fun v k => by
      rw [← (pieces_iff.1 k).2, Measure.map_apply (measurable_allPieces w s) hE]
    rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

end IGBlueprint.Lib.N78_Muf
