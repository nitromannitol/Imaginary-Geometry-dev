import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.CutRecords

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint CurveBorel

attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

/-- A first visit to a variable physical point is jointly measurable in the
curve and point, by projecting a closed condition over the compact clock. -/
theorem measurable_firstTime_point :
    Measurable (fun z : Curve × Sph => z.1.firstTime {z.2}) := by
  refine measurable_of_Iic fun a => ?_
  let K := {z : RawCurve × Sph | ∃ t : unitInterval, (t : ℝ) ≤ a ∧ z.1 t = z.2}
  let C := {q : (RawCurve × Sph) × unitInterval | (q.2 : ℝ) ≤ a ∧ q.1.1 q.2 = q.1.2}
  have hC : IsClosed C := by
    refine (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter ?_
    exact isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)
  have hK : IsClosed K := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    simp only [K,C,mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right]
  have hrep : Measurable (fun z : Curve × Sph => (z.1.rep,z.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  have he : (fun z : Curve × Sph => z.1.firstTime {z.2}) ⁻¹' Iic a =
      {z : Curve × Sph | 1 ≤ a} ∪ (fun z : Curve × Sph => (z.1.rep,z.2)) ⁻¹' K := by
    ext z
    exact (N37_3.firstTime_le_iff isClosed_singleton z.1 a).trans (by simp only [K,mem_singleton_iff]; rfl)
  rw [he]
  exact (MeasurableSet.const _).union (hrep hK.measurableSet)

/-- The exact middle record between two observed physical points is measurable. -/
theorem measurable_between_points :
    Measurable (fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2) := by
  let R := fun z : Curve × Sph => z.1.firstTime {z.2}
  let A := fun z : Curve × Sph × Sph => (z.1,z.2.1)
  let B := fun z : Curve × Sph × Sph => (z.1,z.2.2)
  have hR : Measurable R := measurable_firstTime_point
  have hA : Measurable A := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hB : Measurable B := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let Q := fun z : Curve × Sph × Sph => (z.1,R (A z),R (B z))
  have hQ : Measurable Q := measurable_fst.prodMk ((hR.comp hA).prodMk (hR.comp hB))
  change Measurable ((fun x : Curve × ℝ × ℝ => x.1.part x.2.1 x.2.2) ∘ Q)
  exact CurveMeas.measurable_part.comp hQ

/-- The undirected parameter of a cut is unnecessary when the observed path is
simple: the endpoint of the supplied prefix uniquely specifies the remaining
path in the original directed representative. -/
theorem after_through_simple {c : Curve} (hc : c.Simple) (Z : Set Sph) :
    c.after (c.through Z) = c.part (c.firstTime Z) 1 := by
  have ht := N2_9.firstTime_nonneg c Z
  have ht' := N2_9.firstTime_le_one c Z
  obtain ⟨s,hs,hpre,hsuff⟩ := Classical.epsilon_spec (show ∃ d, ∃ t ∈ unitInterval,
      c.part 0 t = c.through Z ∧ c.part t 1 = d from
    ⟨c.part (c.firstTime Z) 1,c.firstTime Z,⟨ht,ht'⟩,rfl,rfl⟩)
  have hc' := congrArg Curve.finish hpre
  rw [N1_1J.part_finish,Curve.through,N1_1J.part_finish] at hc'
  have he := hc hs ⟨ht,ht'⟩ hc'
  change c.part s 1 = c.after (c.through Z) at hsuff
  exact hsuff.symm.trans (congrArg (fun t => c.part t 1) he)

/-- Reversing a simple path preserves simplicity in the canonical curve
quotient. -/
theorem simple_rev {c : Curve} (hc : c.Simple) : c.rev.Simple := by
  rw [N17_2Rev.rev_eq]
  refine N4_5B.simple_ofRaw fun u v h => ?_
  rw [N17_2Rev.revRaw_apply,N17_2Rev.revRaw_apply] at h
  have he := hc (unitInterval.symm u).2 (unitInterval.symm v).2
    (by rwa [N1_2.run_eq_rep,N1_2.run_eq_rep])
  have he' : unitInterval.symm u = unitInterval.symm v := Subtype.ext he
  exact by simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm he'

/-- An ambient measurable version of the exact cut on simple paths. The cut
uses the first visit of the reversed path, so the last outward return is kept. -/
def cutToRead (e : End) (Z : Region) (c : Curve) : Curve :=
  let a := (e.outward c).rev
  (a.part (a.firstTime Z) 1).rev

theorem measurable_cutToRead (e : End) {Z : Region} (hZ : IsClosed Z) :
    Measurable (cutToRead e Z) := by
  let a := fun c : Curve => (e.outward c).rev
  have ha : Measurable a := by
    have hr := N17_2Rev.continuous_rev.measurable
    cases e
    · exact hr
    · exact hr.comp hr
  have hT : Measurable (fun c : Curve => (a c).firstTime Z) :=
    (N37_3.measurable_firstTime hZ).comp ha
  have hm : Measurable (fun c : Curve => (a c).part ((a c).firstTime Z) 1) :=
    CurveMeas.measurable_part.comp (ha.prodMk (hT.prodMk measurable_const))
  exact N17_2Rev.continuous_rev.measurable.comp hm

theorem cutToRead_eq (e : End) (Z : Region) {c : Curve} (hc : c.Simple) :
    cutToRead e Z c = c.cutTo e Z := by
  have ho : (e.outward c).Simple := by
    cases e
    · exact hc
    · exact simple_rev hc
  let a := (e.outward c).rev
  change (a.part (a.firstTime Z) 1).rev = (a.after (a.through Z)).rev
  exact congrArg Curve.rev (after_through_simple (simple_rev ho) Z).symm

/-- Measurable reading of both gates and of the exact central record between
the two last outward visits. -/
def centralRecordRead (g : PairOfCuts) (c : Curve) : Curve :=
  c.between (cutToRead .bottom (g .bottom) c).finish (cutToRead .top (g .top) c).finish

theorem measurable_between_of_points {f b : Curve → Sph} (hf : Measurable f) (hb : Measurable b) :
    Measurable (fun c : Curve => c.between (f c) (b c)) := by
  let R := fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2
  let Q := fun c : Curve => (c,f c,b c)
  have hR : Measurable R := measurable_between_points
  have hQ : Measurable Q := (measurable_id : Measurable (id : Curve → Curve)).prodMk (hf.prodMk hb)
  change Measurable (R ∘ Q)
  exact hR.comp hQ

theorem measurable_centralRecordRead (g : PairOfCuts) (hg : ∀ e, IsClosed (g e)) :
    Measurable (centralRecordRead g) := by
  let f := fun c : Curve => (cutToRead .bottom (g .bottom) c).finish
  let b := fun c : Curve => (cutToRead .top (g .top) c).finish
  have hf : Measurable f := N17_2Ends.continuous_finish.measurable.comp (measurable_cutToRead .bottom (hg .bottom))
  have hb : Measurable b := N17_2Ends.continuous_finish.measurable.comp (measurable_cutToRead .top (hg .top))
  exact measurable_between_of_points hf hb

theorem centralRecordRead_eq (g : PairOfCuts) {c : Curve} (hc : c.Simple) :
    centralRecordRead g c = c.betweenCuts g := by
  unfold centralRecordRead Curve.betweenCuts Curve.ends
  rw [cutToRead_eq .bottom (g .bottom) hc,cutToRead_eq .top (g .top) hc]

end IGBlueprint.Lib.N14_1
