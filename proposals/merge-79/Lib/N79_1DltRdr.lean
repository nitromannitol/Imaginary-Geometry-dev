import IGBlueprint.Lib.N80_5FinStbMea
import IGBlueprint.Lib.N80_5FinEdb
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N7_3Base

/-!
# `StepMeas` of 79.1: what is read in a grown cut

The code of the field in the window of a random cut `F h` is an almost everywhere measurable function of the field `h` (`code_ae`), and so are the
values of a Borel reader; the condition `EdgeOk` on the edge data is Borel in the cut (`meas_edgeOk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut
open IGBlueprint.Root79Line2 (EdgeOk)

/-- The coded field in the window `W` of a field on `U`. -/
def codeOf (U W : Window) (f : Fld U) : N79_1Field.Code := fun j =>
  if (N79_1Field.block j.1 : Set ℂ) ⊆ points W then
    (if hj : (N79_1Field.block j.1 : Set ℂ) ⊆ U then f (TestFunction.ofSupportedIn hj (N79_1Field.seq j.1 j.2)) else 0) else 0

theorem codeOf_eq {U W : Window} (h : W ≤ U) (f : Fld U) : codeOf U W f = N79_1Field.code W (restrictField W f) := by
  funext j
  by_cases hj : (N79_1Field.block j.1 : Set ℂ) ⊆ W
  · have hj' : (N79_1Field.block j.1 : Set ℂ) ⊆ U := hj.trans h
    have h1 : (N79_1Field.block j.1 : Set ℂ) ⊆ points W := hj
    simp only [codeOf, N79_1Field.code, ite_eq_left h1, dite_eq_left hj, dite_eq_left hj']
    rw [N4_7.restrictField_apply h]
    exact congrArg f (DFunLike.ext _ _ fun z => (N4_7.asTest_apply h (TestFunction.ofSupportedIn hj (N79_1Field.seq j.1 j.2)) z).symm)
  · have h1 : ¬ (N79_1Field.block j.1 : Set ℂ) ⊆ points W := hj
    simp only [codeOf, N79_1Field.code, ite_eq_right h1, dite_eq_right hj]

theorem measurable_codeOf (U : Window) : Measurable fun q : Window × Fld U => codeOf U q.1 q.2 := by
  refine measurable_pi_iff.2 fun j => Measurable.ite
    (measurable_fst (N79_1Field.measurableSet_subset_window (N79_1Field.block j.1).isCompact)) ?_ measurable_const
  by_cases hj : (N79_1Field.block j.1 : Set ℂ) ⊆ U
  · simp only [dite_eq_left hj]
    exact (LQGMetric.measurable_distOn_apply _).comp measurable_snd
  · simp only [dite_eq_right hj]
    exact measurable_const

/-- The coded field of a random cut is almost everywhere measurable. -/
theorem code_ae (p : PairParameters) {U : Window} {μ : Measure (Fld U)} [IsFiniteMeasure μ]
    {C : Fld U → AnnularCut} (hC : AEMeasurable C μ) (hm : ∀ᵐ x ∂μ, (C x).marked ∧ (C x).window ≤ U) :
    AEMeasurable (fun x => N79_1Field.code (C x).window (restrictField (C x).window x)) μ := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨W, hW, hWe⟩ := N80_5FinStb.exists_window p (μ.map C) (QMeas.cut_ae_of_law hC (P := AnnularCut.marked) (hm.mono fun _ h => h.1))
  have h1 : AEMeasurable (fun x => codeOf U (W (C x)) x) μ :=
    (measurable_codeOf U).comp_aemeasurable ((hW.comp_aemeasurable hC).prodMk aemeasurable_id)
  refine h1.congr ?_
  filter_upwards [ae_of_ae_map hC hWe, hm] with x hx hx'
  rw [hx, codeOf_eq hx'.2]

theorem meas_edgeOk (p : PairParameters) (c ε : ℚ) : MeasurableSet {J : AnnularCut | EdgeOk p J true (c,ε,J.force)} := by
  have hw : Measurable fun J : AnnularCut => (J.edgeSteps p c ε).word p.q (-J.force) (pathAngle p true) := by
    have h := EdgeWord.measurable_edge_word (α := AnnularCut) (d := fun J => J.driver) (f := fun J => J.force) QMeas.cut_driver QMeas.cut_force
      0 (-lam p.q) (lam p.q-p.r) p.r c ε p.q (pathAngle p true) (b := fun J => J.edgeSteps p c ε)
      (fun J => (QEdge.edge_spec p J c ε).1) (fun J => (QEdge.edge_spec p J c ε).2)
    have gen : ∀ W : AnnularCut × ℝ → Word, Measurable W → Measurable fun J : AnnularCut => W (J, J.force) :=
      fun W hW => hW.comp (measurable_id.prodMk QMeas.cut_force)
    exact gen (fun q => (q.1.edgeSteps p c ε).word p.q (-q.2) (pathAngle p true)) h
  have e : {J : AnnularCut | EdgeOk p J true (c,ε,J.force)} = {_J : AnnularCut | 0 < ε} ∩ ({J : AnnularCut | 2*(ε:ℝ) < min π J.modulus} ∩ ({J : AnnularCut | |J.force-(c:ℝ)| < (ε:ℝ)} ∩
      (fun J : AnnularCut => (J.edgeSteps p c ε).word p.q (-J.force) (pathAngle p true)) ⁻¹' {w | w.ready})) := by
    ext J
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, Or.inl rfl, h.2.2.2⟩⟩
  rw [e]
  refine (MeasurableSet.const _).inter ((measurableSet_lt measurable_const (measurable_const.min QMeas.cut_modulus)).inter
    ((measurableSet_lt ?_ measurable_const).inter (hw N7_3Base.measurableSet_word_ready)))
  exact continuous_abs.measurable.comp (QMeas.cut_force.sub_const _)

/-- **The reader and the edge data at a random cut**, as functions of the field. -/
theorem reader_version (p : PairParameters) {U : Window} {μ : Measure (Fld U)} [IsFiniteMeasure μ]
    {C : Fld U → AnnularCut} (hC : AEMeasurable C μ) (hm : ∀ᵐ x ∂μ, (C x).marked ∧ (C x).window ≤ U)
    {R : ℚ × ℚ → AnnularCut × N79_1Field.Code → Curve} (hR : ∀ i, Measurable (R i)) :
    ∃ (K : ℚ × ℚ → Fld U → Curve) (E : ℚ × ℚ → Set (Fld U)), (∀ i, Measurable (K i)) ∧ (∀ i, MeasurableSet (E i)) ∧
      ∀ᵐ x ∂μ, ∀ i : ℚ × ℚ, (x ∈ E i ↔ EdgeOk p (C x) true (i.1,i.2,(C x).force)) ∧
        K i x = R i (C x, N79_1Field.code (C x).window (restrictField (C x).window x)) := by
  have hc := code_ae p hC hm
  refine ⟨fun i x => R i (hC.mk C x, hc.mk _ x), fun i => hC.mk C ⁻¹' {J | EdgeOk p J true (i.1,i.2,J.force)},
    fun i => (hR i).comp (hC.measurable_mk.prodMk hc.measurable_mk), fun i => hC.measurable_mk (meas_edgeOk p i.1 i.2), ?_⟩
  filter_upwards [hC.ae_eq_mk, hc.ae_eq_mk] with x h1 h2 i
  refine ⟨?_, ?_⟩
  · show EdgeOk p (hC.mk C x) true (i.1,i.2,(hC.mk C x).force) ↔ _
    rw [← h1]
  · show R i (hC.mk C x, hc.mk _ x) = _
    rw [← h1, ← h2]

end IGBlueprint.Lib.N79_1Dlt
