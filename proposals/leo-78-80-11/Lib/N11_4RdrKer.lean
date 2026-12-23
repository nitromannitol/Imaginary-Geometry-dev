import IGBlueprint.Lib.N11_4RdrDefs
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N8_1FinLaw
import IGBlueprint.Lib.N14_1FinTrcKer

/-! # Node 11.4, the arrival of the redrawn chord: the reference law and the key are Borel

* `complete_kernel`: the law `T.complete d k` of the arrivals through a tube is a finite kernel in the chord `d`.
* `keyB`: the key of the arrival, read in a Borel way from the record of the walks, their missing ends and the arc. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo

/-- **The arrivals through a tube are a finite kernel in the chord.** -/
theorem complete_kernel {k : ℝ} (hk : ordinary k) {T : Tube} (hT : T.valid) : ∃ e : Kernel ChordData Curve, IsFiniteKernel e ∧
    (∀ d, e d univ ≤ 1) ∧ ∀ d : ChordData, d.good → e d = T.complete d k := by
  obtain ⟨⟨P, hP, hPe⟩, hO⟩ := RepJoint.probKernelOn_paired
  have hs := N7_3Base.sampler_sampleStage
  have m0 : Measurable fun d : ChordData => (d.w, d.f) := comap_measurable _
  -- the chord in the half plane
  let K : Kernel ChordData Curve := ⟨fun d => N7_4.chordalCode k hk.1 d.w, (N7_4.measurable_chordalCode hk.1 hs).comp m0.fst⟩
  have : IsMarkovKernel K := ⟨fun d => N7_4.isProbabilityMeasure_chordalCode hk.1 hs d.w⟩
  -- its image
  let im : ChordData × Curve → Curve := fun q => N8_1Fin.imgB (N8_1Fin.bk q.1.f, q.2)
  have mim : Measurable im := N8_1Fin.measurable_imgB.comp
    ((N8_1Fin.measurable_bk.comp (m0.snd.comp measurable_fst)).prodMk measurable_snd)
  let S : Set (ChordData × Curve) := {q | q.2.finish = pole ∧ T.follows (im q)}
  have mS : MeasurableSet S :=
    (N15_3.measurableSet_finish_pole.preimage measurable_snd).inter ((N11_3Fin.meas_follows hT).preimage mim)
  let e : Kernel ChordData Curve := ((Kernel.id ×ₖ K).restrict mS).map im
  have ev : ∀ d, e d = ((K d).restrict {c | (d, c) ∈ S}).map fun c => im (d, c) := fun d => by
    show ((Kernel.id ×ₖ K).restrict mS).map im d = _
    rw [Kernel.map_apply _ mim, Kernel.restrict_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.restrict_map measurable_prodMk_left mS, Measure.map_map mim measurable_prodMk_left]
    rfl
  refine ⟨e, inferInstance, fun d => ?_, fun d hd => ?_⟩
  · have m1 : Measurable fun c => im (d, c) := mim.comp measurable_prodMk_left
    rw [ev, Measure.map_apply m1 MeasurableSet.univ]
    exact (Measure.restrict_apply_le _ _).trans prob_le_one
  · have hc : ContinuousOn d.f (closure half) := hd.2.1.2
    have ek : K d = chordal k d.w := N7_4.chordalCode_eq hk hs hd.1
    have him : ∀ᵐ c ∂chordal k d.w, im (d, c) = c.map d.f := by
      filter_upwards [N11_3Fin.ae_trace_half hk hd.1] with c h
      show N8_1Fin.imgB (N8_1Fin.bk d.f, c) = _
      unfold N8_1Fin.imgB
      dsimp only
      rw [ite_eq_left h]
      exact N17_2Chart.map_congr h (N8_1Fin.fill_bk hc)
    have hset : ({c | (d, c) ∈ S} : Set Curve) =ᵐ[chordal k d.w] {c | c.finish = pole ∧ T.follows (c.map d.f)} := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [him] with c h
      show c.finish = pole ∧ T.follows (im (d, c)) ↔ _
      rw [h]
    rw [ev, ek, Measure.restrict_congr_set hset]
    exact Measure.map_congr (ae_restrict_of_ae him)

/-! ### The key -/

section
variable {α : Type} [MeasurableSpace α]

theorem meas_restoreCurve {c : α → Curve} {a : α → Ends} (hc : Measurable c) (ha : Measurable a) :
    Measurable fun x => restoreCurve (c x) (a x) :=
  measurable_join_comp (measurable_join_comp (measurable_pi_iff.1 ha .bottom) hc) (measurable_rev_comp (measurable_pi_iff.1 ha .top))

theorem meas_restoreWalks {w : α → Walks} {b : α → WalkEnds} (hw : Measurable w) (hb : Measurable b) :
    Measurable fun x => restoreWalks (w x) (b x) := by
  have h : ∀ s i, Measurable fun x => restoreCurve (walkArc (w x) s i) (b x s i) := fun s i =>
    meas_restoreCurve ((measurable_walkArc s i).comp hw) (measurable_pi_iff.1 (measurable_pi_iff.1 hb s) i)
  exact ((h _ _).prodMk (measurable_rev_comp (h _ _))).prodMk ((h _ _).prodMk (measurable_rev_comp (h _ _)))

end

theorem meas_nearSlit (J : Junction) (h : ℝ) : Measurable fun m : Curve => J.nearSlit h m :=
  measurable_through_comp (circle_closed _) ((meas_zoom J.e h).comp (measurable_rev_comp measurable_id))

theorem meas_nearArc (J : Junction) (h : ℝ) : Measurable fun c : Curve => J.nearArc h c :=
  measurable_through_comp (circle_closed _) ((measurable_outward J.e).comp (meas_zoom J.e h))

theorem meas_flanks (s : Side) : Measurable fun w : Walks => flanks w s := by
  have h : Measurable fun w : Walks => ((shields w).1, (shields w).2) :=
    (measurable_rev_comp measurable_fst.snd).prodMk (measurable_rev_comp measurable_snd.snd)
  cases s
  exacts [h.fst, h.snd]

/-- The key, read from the record, the missing ends and the arc. -/
def keyB (J₁ : Junction) (D₁ : ℝ) (z : Rec × Curve) : Key := keyOf J₁ D₁ (restoreWalks z.1.1 z.1.2) z.2

theorem meas_keyB (J₁ : Junction) (D₁ : ℝ) : Measurable (keyB J₁ D₁) :=
  (measurable_pi_iff.2 fun s => (meas_nearArc J₁ _).comp ((meas_flanks s).comp (meas_restoreWalks measurable_fst.fst measurable_fst.snd))).prodMk
    ((meas_nearSlit J₁ _).comp measurable_snd)

end IGBlueprint.Lib.N11_4Rdr
