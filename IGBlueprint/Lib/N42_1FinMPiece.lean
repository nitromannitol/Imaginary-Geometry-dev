import IGBlueprint.Lib.N42_1FinFibS
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N37_3Gm
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 42.1: the parts of a random strand are measurable

For an almost everywhere measurable strand `a`, almost surely good, and a random time `t ≤ life`: the
unzipping chart at each point, the segment, the path, the reworded word and the active field are almost
everywhere measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {k : ℝ} {a : Ω → Stage} {v : Ω → Word} {t : Ω → ℝ≥0}

theorem cont_fixS (a : Stage) : Cont (fixS a) := by
  unfold fixS
  split_ifs
  · exact cont_normS a
  · exact ⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩

theorem exists_fix (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) :
    ∃ Y : Ω → Stage, Measurable Y ∧ (∀ ω, Cont (Y ω)) ∧ (∀ ω, (Y ω).W 0 = 0) ∧ a =ᵐ[Q] Y := by
  refine ⟨fun ω => fixS (ha.mk a ω), measurable_fixS.comp ha.measurable_mk, fun ω => cont_fixS _,
    fun ω => fixS_zero _, ?_⟩
  filter_upwards [hg, ha.ae_eq_mk] with ω h1 h2
  rw [← h2, fixS_good h1]

theorem meas_unzip (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) (ht : AEMeasurable t Q)
    {z : ℂ} (hz : z ∈ IGBlueprint.H) : AEMeasurable (fun ω => (a ω).unzip (t ω) z) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := exists_fix ha hg
  refine ⟨_, N37_3Gm.measurable_unzip hY (fun g => (hc g).1.1) h0 ht.measurable_mk hz, ?_⟩
  filter_upwards [he, ht.ae_eq_mk] with ω h1 h2
  rw [h1, h2]
  rfl

theorem meas_zip (hk : flowing k) (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω))
    (ho : ∀ᵐ ω ∂Q, (v ω).ordered) (ht : AEMeasurable t Q) (htl : ∀ᵐ ω ∂Q, (t ω : ℝ≥0∞) ≤ (a ω).life)
    {p : Sph} (hp : p ∈ closure half) : AEMeasurable (fun ω => (a ω).zipChart (t ω) p) Q := by
  refine aemeasurable_closure (D := half) (F := fun ω => (a ω).zipChart (t ω)) ?_ ?_ hp
  · filter_upwards [hg, ho, htl] with ω h1 h2 h3
    exact (h1.reg.pieceAll hk h2 h1.pos h3).geo.cont
  · rintro _ ⟨z, hz, rfl⟩
    have h := OnePoint.continuous_coe.measurable.comp_aemeasurable (meas_unzip ha hg ht hz)
    refine h.congr ?_
    filter_upwards [hg, htl] with ω h1 h3
    exact ((h1.reg.unzip h3).1 z hz).symm

theorem meas_active (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) (ht : AEMeasurable t Q)
    {F : Ω → HField} (hF : AEMeasurable F Q) : AEMeasurable (fun ω => (a ω).active k (F ω) (t ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := exists_fix ha hg
  refine ⟨_, N37_3Hc.measurable_active' hY (fun g => (hc g).1.1) h0 ht.measurable_mk hF.measurable_mk k, ?_⟩
  filter_upwards [he, ht.ae_eq_mk, hF.ae_eq_mk] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem meas_reword (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) (ht : AEMeasurable t Q)
    (hv : AEMeasurable v Q) : AEMeasurable (fun ω => (a ω).reword (v ω) (t ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := exists_fix ha hg
  refine ⟨_, measurable_reword hY hc ht.measurable_mk hv.measurable_mk, ?_⟩
  filter_upwards [he, ht.ae_eq_mk, hv.ae_eq_mk] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem meas_segment (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) (ht : AEMeasurable t Q) :
    AEMeasurable (fun ω => (a ω).segment (t ω)) Q := by
  obtain ⟨Y, hY, hc, h0, he⟩ := exists_fix ha hg
  let T := ht.mk t
  have hT : Measurable T := ht.measurable_mk
  let R : Ω → RawCurve := fun ω => ⟨fun u => pt ((Y ω).η ((T ω : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((hc ω).2.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hR : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact OnePoint.continuous_coe.measurable.comp (meas_eta_at hY hc
      ((hT.coe_nnreal_real.mul_const (u : ℝ)).real_toNNReal))
  refine ⟨fun ω => Curve.ofRaw (R ω), measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [he, ht.ae_eq_mk, hg] with ω h1 h2 h3
  obtain ⟨R', h4, h5⟩ := h3.reg.segment_eq (t ω)
  rw [h4]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  rw [h5, h1, h2]
  rfl

theorem meas_path (ha : AEMeasurable a Q) (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) :
    AEMeasurable (fun ω => (a ω).path) Q := by
  refine (PathMeasurable.measurable_path'.comp_aemeasurable ha).congr ?_
  filter_upwards [hg] with ω h
  exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.reg.gen)).symm

/-- The translate of a random field by a random number. -/
theorem meas_translate {y : Ω → ℝ} (hy : AEMeasurable y Q) {F : Ω → HField} (hF : AEMeasurable F Q) :
    AEMeasurable (fun ω => pullAdd hWin (fun z => z + (y ω : ℂ)) (fun _ => 0) (F ω)) Q := by
  have h1 : Measurable fun p : HField × ℝ => pullAdd hWin (fun z => z + (p.2 : ℂ)) (fun _ => 0) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun (y : ℝ) (z : ℂ) => z + (y : ℂ))
      (fun _ _ => 0) (fun y => (conf_shift y).hol) (fun y => (conf_shift y).inj) (fun y => (conf_shift y).maps)
      (fun z _ => by fun_prop) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  exact h1.comp_aemeasurable (hF.prodMk hy)

theorem meas_line {y : Ω → ℝ} (hy : AEMeasurable y Q) : AEMeasurable (fun ω => linePiece 0 (y ω)) Q := by
  have h1 : Measurable fun x : ℝ => linePiece 0 x := by
    simp only [linePiece_eq]
    refine measurable_ofRaw.comp (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
    show Measurable fun x : ℝ => realPt (u * x)
    exact OnePoint.continuous_coe.measurable.comp
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id))
  exact h1.comp_aemeasurable hy

end IGBlueprint.Lib.N42_1Fin
