import IGBlueprint.Lib.N77_5FinFstPts
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N47_3FinCrv

/-!
# Node 77.5, support of the first path: the cuts are measurable (`cutMeasStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib

theorem disc_compact (d : Disc) : IsCompact d.set := (isCompact_closedBall _ _).image N4_1.continuous_pt

theorem disc_half (d : Disc) : d.set ⊆ half := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  have h1 := (Complex.abs_im_le_norm (z-(⟨d.1.1,d.1.2.1⟩ : ℂ))).trans (mem_closedBall_iff_norm.1 hz)
  have h2 : ((d.1.2.2 : ℚ) : ℝ) < (d.1.2.1 : ℝ) := by exact_mod_cast d.2.2
  rw [Complex.sub_im] at h1
  have := neg_le_of_abs_le h1
  show 0 < z.im
  simp only at this
  linarith

theorem lastT_bdd (Z : Curve) (A : Region) : BddAbove {t ∈ unitInterval | Z.run t ∈ A} := ⟨1,fun _ h => h.1.2⟩

theorem lastT_nonneg (Z : Curve) (A : Region) : 0 ≤ lastT Z A := Real.sSup_nonneg fun _ h => h.1.1

theorem lastT_le (Z : Curve) (A : Region) : lastT Z A ≤ 1 := Real.sSup_le (fun _ h => h.1.2) zero_le_one

theorem le_lastT {Z : Curve} {A : Region} {t : ℝ} (ht : t ∈ unitInterval) (h : Z.run t ∈ A) : t ≤ lastT Z A := le_csSup (lastT_bdd Z A) ⟨ht,h⟩

/-- The last time is a time in the set. -/
theorem lastT_mem {Z : Curve} {A : Region} (hA : IsClosed A) (h : (Z.trace ∩ A).Nonempty) : Z.run (lastT Z A) ∈ A := by
  obtain ⟨_,⟨t,ht,rfl⟩,hz⟩ := h
  have hc : IsClosed {t ∈ unitInterval | Z.run t ∈ A} := (N1_2.continuousOn_run Z).preimage_isClosed_of_isClosed isClosed_Icc hA
  exact (hc.csSup_mem ⟨t,ht,hz⟩ (lastT_bdd Z A)).2

theorem lastT_ge {Z : Curve} {A : Region} (hA : IsClosed A) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : a ≤ lastT Z A ↔ ¬ Disjoint (Z.part a 1).trace A := by
  rw [N47_3Fin.trace_part Z ha.le ha1 le_rfl,not_disjoint_iff]
  constructor
  · intro h
    have hne : (Z.trace ∩ A).Nonempty := by
      by_contra hn
      have e : {t ∈ unitInterval | Z.run t ∈ A} = ∅ := by
        ext t
        exact ⟨fun ht => hn ⟨_,⟨t,ht.1,rfl⟩,ht.2⟩,fun h => h.elim⟩
      rw [lastT,e,Real.sSup_empty] at h
      linarith
    exact ⟨_,⟨_,⟨h,lastT_le Z A⟩,rfl⟩,lastT_mem hA hne⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,hz⟩
    exact ht.1.trans (le_lastT ⟨ha.le.trans ht.1,ht.2⟩ hz)

theorem measurable_lastT {A : Region} (hA : IsCompact A) (hc : IsClosed A) : Measurable fun Z : Curve => lastT Z A := by
  refine measurable_of_Ici fun a => ?_
  rcases le_or_gt a 0 with h0 | h0
  · rw [show (fun Z : Curve => lastT Z A) ⁻¹' Ici a = univ from eq_univ_of_forall fun Z => h0.trans (lastT_nonneg Z A)]
    exact .univ
  rcases le_or_gt a 1 with h1 | h1
  · have hp : Measurable fun Z : Curve => Z.part a 1 :=
      (CurveMeas.measurable_part).comp (measurable_id.prodMk measurable_const : Measurable fun Z : Curve => (Z,a,(1 : ℝ)))
    have e : (fun Z : Curve => lastT Z A) ⁻¹' Ici a = ((fun Z : Curve => Z.part a 1) ⁻¹' {c | Disjoint c.trace A})ᶜ := by
      ext Z; exact lastT_ge hc h0 h1
    rw [e]
    exact (hp (N4_1.measurableSet_disjoint_trace hA)).compl
  · rw [show (fun Z : Curve => lastT Z A) ⁻¹' Ici a = ∅ from eq_empty_of_forall_notMem fun Z h => absurd (h1.trans_le h) (not_lt.2 (lastT_le Z A))]
    exact .empty

theorem cutMeasStep : CutMeasStep := by
  intro c
  have hc1 := (disc_compact c.1).isClosed
  have hc2 := (disc_compact c.2).isClosed
  have m1 := N2_9.measurable_firstTime hc1
  have m2 := measurable_lastT (disc_compact c.2) hc2
  constructor
  · have e : {Z | isCut c Z} = {Z | Disjoint Z.trace c.1.set}ᶜ ∩ ({Z | Disjoint Z.trace c.2.set}ᶜ ∩ {Z | Z.firstTime c.1.set < lastT Z c.2.set}) := by
      ext Z
      simp only [isCut,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,not_disjoint_iff_nonempty_inter]
    rw [e]
    exact (N4_1.measurableSet_disjoint_trace (disc_compact _)).compl.inter ((N4_1.measurableSet_disjoint_trace (disc_compact _)).compl.inter
      (measurableSet_lt m1 m2))
  · exact ((CurveMeas.measurable_part).comp (measurable_id.prodMk (measurable_const.prodMk m1) : Measurable fun Z : Curve => (Z,(0 : ℝ),Z.firstTime c.1.set))).prodMk
      ((CurveMeas.measurable_part).comp (measurable_id.prodMk (m2.prodMk measurable_const) : Measurable fun Z : Curve => (Z,lastT Z c.2.set,(1 : ℝ))))

end IGBlueprint.Lib.N77_5FinFst
