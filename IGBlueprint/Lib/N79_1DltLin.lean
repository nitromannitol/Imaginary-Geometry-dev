import IGBlueprint.Lib.N79_1DkfFin
import IGBlueprint.Lib.N79_1DkfGrw
import IGBlueprint.Lib.N80_3FinNodTip
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N42_1FinOrder

/-!
# `StepMeas` of 79.1: the stopped second lines and the landing of the first line

At almost every field the stopped lines 2 are the prefixes, with an end in the strip, of countably many measurable curves (`lines_version`), and the
event that line 1 lands in its receiver is null measurable (`lands_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut IGBlueprint.Lib.N79_1Dkf

variable {p : PairParameters} {I : AnnularCut}

theorem level_true (hp : p.good) (hI : I.marked) (hs : I.separated) : LevelLines p I :=
  levelLines (lines_true foreGapStep) hp hI hs

/-- **The stopped second lines.** -/
theorem lines_version (hp : p.good) (hI : I.marked) (hs : I.separated) :
    ∃ G : ℕ → Fld I.window → Curve, (∀ n, Measurable (G n)) ∧ ∀ᵐ h ∂I.gaussian p, ∀ B, I.lineBefore p h true B ↔
      B.finish ∈ I.strip ∧ ∃ n, ∃ t ∈ unitInterval, (G n h).part 0 t = B := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨N, hN⟩ := levels hm
  choose L hL hae using fun n => level_true hp hI hs true (N + n) (hN n)
  refine ⟨L, hL, ?_⟩
  filter_upwards [ae_all_iff.2 hae, linesNested p I hp hI hs true] with h h2 h3 B
  refine ⟨fun hB => ⟨hB.2.2.1, ?_⟩, fun ⟨hf, n, t, ht, e⟩ => N80_3Fin.Nod.line_prefix (h2 n).1 ⟨t, ht, e⟩ hf⟩
  obtain ⟨M, hM, hb⟩ := QLines.trace_bound I hm B hB.2.2.2.1
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N)
  obtain ⟨n, h4⟩ := (h1.eventually (gt_mem_nhds (sub_pos.2 hM))).exists
  simp only [Function.comp_apply] at h4
  rw [Nat.add_comm] at h4
  refine ⟨n, ?_⟩
  rcases h3 B (L n h) hB (h2 n).1 with h5 | ⟨u, hu, e⟩
  · exact h5
  · exfalso
    obtain ⟨w, hw, hr⟩ := (h2 n).2.1
    have h6 : pt w ∈ B.trace := ⟨u, hu, by rw [← hw, ← e, N31_6.finish_part]⟩
    linarith [hb w h6]

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem meas_receive (hI : I.marked) (s : Bool) : MeasurableSet (I.receive s) := by
  have hc : Continuous I.edgeAngle := (Root79Tail.disk_sides I hI).2.2.2.2.2.2.2.1
  have h1 : MeasurableSet I.oneEdge := by
    have h : MeasurableSet {z : ℂ | z.re = I.modulus} := (isClosed_eq Complex.continuous_re continuous_const).measurableSet
    exact OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 h
  have h2 : Measurable fun z : Sph => I.edgeAngle (value z).im - fullTurn * I.outer.offsets s :=
    (hc.measurable.comp (Complex.measurable_im.comp N79_1Cross.measurable_value)).sub_const _
  exact h1.inter (h2 measurableSet_Ioo)
end

/-- **The landing of line 1.** -/
theorem lands_meas (hp : p.good) (hI : I.marked) (hs : I.separated) :
    NullMeasurableSet {h | ∃ G, I.graphAt p h false G ∧ G.finish ∈ I.receive false} (I.gaussian p) := by
  obtain ⟨hA, hE⟩ := graphsExist hp hI hs (level_true hp hI hs)
  have h1 : AEMeasurable (fun h => (I.experiment p h).1.finish) (I.gaussian p) :=
    N1_1.measurable_finish.comp_aemeasurable (measurable_fst.comp_aemeasurable hA)
  refine (h1.nullMeasurable (meas_receive hI false)).congr ?_
  filter_upwards [hE, graphsUnique p I hp hI] with h h2 h3
  refine propext ⟨fun h4 => ?_, fun ⟨G, hG, hf⟩ => ?_⟩
  · rcases h2.1 with h5 | ⟨h5, -⟩
    · exact ⟨_, h5, h4⟩
    · exfalso
      have h6 : (I.experiment p h).1.finish ∈ I.receive false := h4
      rw [h5, N42_1Fin.finish_const] at h6
      obtain ⟨z, hz, e⟩ := h6.1
      have h7 : z = (if false = true then I.force else I.driver) * Complex.I := OnePoint.coe_injective e
      have h8 : z.re = I.modulus := hz
      rw [h7] at h8
      have h9 : (0 : ℝ) = I.modulus := by simpa using h8
      exact hI.2.2.2.1.ne h9
  · rcases h2.1 with h5 | ⟨-, h5⟩
    · show (I.experiment p h).1.finish ∈ I.receive false
      rw [h3 false _ _ h5 hG]; exact hf
    · exact absurd hG (h5 G)

end IGBlueprint.Lib.N79_1Dlt
