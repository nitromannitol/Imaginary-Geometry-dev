import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N77_3FinCmp
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N2_9Base

/-!
# 77.5, the product clause: the readings of the two paths are Borel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem meas_mid (A D : Curve) : Measurable (mid A D) :=
  N14_1.measurable_between_of_points measurable_const measurable_const

theorem times_nonneg (c : Curve) (x : Sph) : 0 ≤ c.lastTime x := Real.sSup_nonneg fun _ ht => ht.1.1

theorem meas_last (x : Sph) : Measurable fun c : Curve => c.lastTime x := by
  refine measurable_of_Ici fun s => ?_
  rcases le_or_gt s 0 with hs | hs
  · convert MeasurableSet.univ
    ext c
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    exact hs.trans (times_nonneg c x)
  have e : (fun c : Curve => c.lastTime x) ⁻¹' Ici s = {c : Curve | s ≤ 1 ∧ ¬ Disjoint (c.part s 1).trace {x}} := by
    ext c
    simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
    have hb : BddAbove (c.times x) := ⟨1, fun t ht => ht.1.2⟩
    constructor
    · intro h
      have hx : x ∈ c.trace := by
        by_contra hx
        have : c.times x = ∅ := by
          ext t
          simp only [mem_empty_iff_false, iff_false]
          exact fun ht => hx ⟨t, ht.1, ht.2⟩
        rw [Curve.lastTime, this, Real.sSup_empty] at h
        linarith
      obtain ⟨h1, h2⟩ := N17_2Step.sSup_times_spec hx
      have hs1 : s ≤ 1 := h.trans h1.2
      refine ⟨hs1, not_disjoint_iff.2 ⟨x, ?_, rfl⟩⟩
      rw [N15_1.trace_part c hs.le hs1 le_rfl]
      exact ⟨_, ⟨h, h1.2⟩, h2⟩
    · rintro ⟨hs1, h⟩
      obtain ⟨y, hy, rfl⟩ := not_disjoint_iff.1 h
      rw [N15_1.trace_part c hs.le hs1 le_rfl] at hy
      obtain ⟨t, ht, e⟩ := hy
      exact ht.1.trans (le_csSup hb ⟨⟨hs.le.trans ht.1, ht.2⟩, e⟩)
  rw [e]
  refine (MeasurableSet.const _).inter ?_
  exact ((N43_4Fin.measurable_partAt _ _) (N10_3Fin.isOpen_miss isClosed_singleton).measurableSet).compl

theorem meas_first (x : Sph) : Measurable fun c : Curve => c.firstTime {x} := N2_9.measurable_firstTime isClosed_singleton

theorem meas_cutUp (a b : Sph) : Measurable (cutUp a b) :=
  (N17_2Step.measurable_part (meas_last a) (meas_first b)).prodMk
    ((N17_2Step.measurable_part measurable_const (meas_last a)).prodMk (N17_2Step.measurable_part (meas_first b) measurable_const))

/-- The paths with interior in the union of an open and a closed set are measurable. -/
theorem meas_mixed {O F : Set Sph} (hO : IsOpen O) (hF : IsClosed F) : MeasurableSet {c : Curve | c.openTrace ⊆ O ∪ F} := by
  have hG : IsGδ (O ∪ F) := hO.isGδ.union hF.isGδ
  obtain ⟨T, hT, hTc, e⟩ := hG
  have e2 : {c : Curve | c.openTrace ⊆ O ∪ F} = ⋂ U ∈ T, {c : Curve | c.openTrace ⊆ U} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, e, subset_sInter_iff]
  rw [e2]
  exact MeasurableSet.biInter hTc fun U hU => N77_3Fin.Sup.meas_open (hT U hU)

theorem meas_core {B : Ribbon} (hi : IsOpen B.inner) (ho : IsOpen B.outer) : MeasurableSet (core B) := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  exact ((isClosed_singleton.measurableSet).preimage (N1_1.measurable_run 0)).inter
    (((isClosed_singleton.measurableSet).preimage (N1_1.measurable_run 1)).inter
      (meas_mixed hi (isClosed_closure.sdiff ho)))

theorem meas_miss {O : Set Sph} (hO : IsOpen O) : MeasurableSet {c : Curve | Disjoint c.trace O} := by
  have e : {c : Curve | Disjoint c.trace O} = {c : Curve | c.trace ⊆ Oᶜ} := by
    ext c; exact subset_compl_iff_disjoint_right.symm
  rw [e]
  exact (N10_3Fin.isClosed_sub hO.isClosed_compl).measurableSet

end IGBlueprint.Lib.N77_5FinPrd
