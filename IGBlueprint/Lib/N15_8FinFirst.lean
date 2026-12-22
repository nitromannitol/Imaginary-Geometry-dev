import IGBlueprint.Lib.N15_8FinOut
import IGBlueprint.Lib.N15_8FinWord
import IGBlueprint.Lib.N15_8FinLawGraph
import IGBlueprint.Lib.N15_5FinSwap
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N6_3FinNull

/-!
# Node 15.8: the two lines of one field, from the first line

`joined_ae`: the lines from `0` and `1` of the field `stp k ρ` meet or are disjoint as in node 5.2.
`first_law`: the pair of the two lines is the image of an independent pair of the first line and an
outgoing arm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

/-- The line from `1`, read from its root. -/
def lineY (k ρ : ℝ) (h : HField) : Curve := graphPath k ((stp k ρ).word k 1 0) (shiftField 1 h)

theorem local41 (hk : 0 < k) : Local41 k := (N4_1Final.n4_1 k hk).1

theorem first_fst (hk : 0 < k) :
    (paired k ((stp k ρ).word k 0 0)).map Prod.fst = adjLaw k ρ (-k/2) :=
  (N15_6.paired_fst hk (N5_2.word_ordered _ k 0 0)).trans (base_law hk)

theorem lineY_law (hk : flowing k) :
    HasLawOn (paired k ((stp k ρ).word k 0 0)) (fun ω => lineY k ρ ω.2) (chordal k (near k ρ)) := by
  have := N15_5Fin.line_hasLaw hk (stp_valid k ρ) 1
  rwa [shift_law' hk.1] at this

theorem half_lt (hk : flowing k) : -2 < -k/2 := by have := hk.2; linarith

theorem good_first (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ x ∂adjLaw k ρ (-k/2), Good x ∧ realPt 1 ∉ x.trace := by
  filter_upwards [N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (N7_1.legal_adj hρ (half_lt hk)),
    N15_7Fin.miss_one hk hρ (half_lt hk)] with x h1 h2
  exact ⟨h1, h2⟩

theorem near_legal (hk : flowing k) (hρ : -2 < ρ) : (near k ρ).legal := by
  refine ⟨three_ordered _ _ _, fun s r hr => ?_⟩
  rw [← shift_cum hk.1 s hr]
  exact (shift_legal hk hρ).2 s r hr

theorem good_second (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ ω ∂paired k ((stp k ρ).word k 0 0), Good (lineY k ρ ω.2) := by
  refine ae_of_ae_map (lineY_law hk).1 ?_
  rw [(lineY_law hk).2]
  exact N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (near_legal hk hρ)

/-- **Node 5.2 for the two lines.** -/
theorem joined_ae (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ ω ∂paired k ((stp k ρ).word k 0 0),
      NoMeeting ω.1 ((lineY k ρ ω.2).map up) ∨ FirstJoin ω.1 ((lineY k ρ ω.2).map up) := by
  have := isProb_paired hk.1 (stp k ρ) 0 0
  obtain ⟨hA, hB⟩ := N15_5Fin.exists_two hk (stp_valid k ρ) 1
  exact (N5_2Fin.n5_2_of N4_1Final.n4_1 _ this k 0 1 0 hk zero_ne_one _ (stp_valid k ρ) Prod.snd
    (paired_gff hk.1 (stp_valid k ρ)) _ _ hA hB).1 (base_legal hk hρ) (shift_legal hk hρ)

theorem first_ae [hprob : IsProbabilityMeasure (paired k ((stp k ρ).word k 0 0))] (hk : flowing k)
    (hρ : -2 < ρ) (hO : ∀ᵐ c ∂chordal k (outgoing k), landed c) :
    ∀ᵐ x ∂(paired k ((stp k ρ).word k 0 0)).map Prod.fst, ∃ e : HField → Curve,
      HasLawOn ((paired k ((stp k ρ).word k 0 0)).condKernel x) e (chordal k (outgoing k)) ∧
      ∀ᵐ h ∂(paired k ((stp k ρ).word k 0 0)).condKernel x, lineY k ρ h = second (x, e h) := by
  have hb := stp_valid k ρ
  have h1o := N5_2.word_ordered (stp k ρ) k 1 0
  have hr0 := N5_2.ready_of_legal (base_legal hk hρ)
  have hr1 := N5_2.ready_of_legal (shift_legal hk hρ)
  obtain ⟨Φ⟩ := nonempty_fam (local41 hk.1) hr1
  have hfam : ∀ᵐ ω ∂paired k ((stp k ρ).word k 0 0), Φ.good (shiftField 1 ω.2) := by
    have h1 := Φ.ae_good hk.1 h1o
    rw [← shift_law hk.1 hb (paired_gff hk.1 hb) 1] at h1
    exact ae_of_ae_map ((measurable_shiftField 1).comp measurable_snd).aemeasurable h1
  have hx : ∀ᵐ x ∂(paired k ((stp k ρ).word k 0 0)).map Prod.fst, Good x ∧ realPt 1 ∉ x.trace := by
    rw [first_fst hk.1]; exact good_first hk hρ
  filter_upwards [hx, completed_pocket ⟨hk.1, hk.2.le⟩ hr0, ae_cond hfam, ae_cond (joined_ae hk hρ),
    ae_cond (good_second hk hρ)] with x ⟨hg, h1⟩ hpock hgood hjoin hgoodY
  have hOut := exists_out hg h1
  set p := incident x 1 with hpdef
  have hp := hOut.spec.1
  have hat : p.atReal (p.side.sign * 1) = 1 - 0 := by
    rw [sub_zero]; exact atReal_mark hOut.spec.2.2.1
  have hpos : ∀ z ∈ p.side.ray, 0 < p.atReal z := fun z hz => by
    obtain ⟨t, ht, hte⟩ := hp.2.2.2.2.2.1 (base_atReal hp hz)
    have h2 : t = p.atReal z := N9_8.realPt_injective hte
    have h3 : 0 < p.side.sign * t := ht
    rw [hOut.sign, one_mul, h2] at h3
    exact h3
  obtain ⟨hF, hlawW⟩ := out_word hk hρ hp hOut.side hpos hat
  have hG := hpock hg.2.2.1 p hp
  have hsgn : p.side.sign * 1 = 1 := by rw [hOut.sign, one_mul]
  -- the arm in the pocket
  obtain ⟨hHm, hlaw⟩ := pocket_law hp hk.1 ((stp k ρ).word k 0 0) 1 hG
  have hord := hF.ready.1
  have hgl := N15_6.hasLawOn_graphPath hk.1 hord
  have hHa : AEMeasurable (fun h => shiftField (p.side.sign * 1) (p.inPocket k h))
      ((paired k ((stp k ρ).word k 0 0)).condKernel x) :=
    ((measurable_shiftField _).comp hHm).aemeasurable
  have hgm : AEMeasurable (graphPath k (pword hp ((stp k ρ).word k 0 0) k 1))
      (((paired k ((stp k ρ).word k 0 0)).condKernel x).map
        fun h => shiftField (p.side.sign * 1) (p.inPocket k h)) := by
    rw [hlaw]; exact hgl.1
  have hE : HasLawOn ((paired k ((stp k ρ).word k 0 0)).condKernel x)
      (fun h => graphPath k (pword hp ((stp k ρ).word k 0 0) k 1)
        (shiftField (p.side.sign * 1) (p.inPocket k h))) (chordal k (outgoing k)) := by
    refine ⟨hgm.comp_aemeasurable hHa, ?_⟩
    have := AEMeasurable.map_map_of_aemeasurable hgm hHa
    rw [hlaw, hgl.2, hlawW] at this
    exact this.symm
  refine ⟨_, hE, ?_⟩
  have hfol := follow_kernel hp hk.1 (local41 hk.1) hb (u := 0) (v := 1) (θ := 0) one_pos hat hr1
    hF.ready Φ hG (by simpa using hgood)
  have hland : ∀ᵐ h ∂(paired k ((stp k ρ).word k 0 0)).condKernel x,
      landed (graphPath k (pword hp ((stp k ρ).word k 0 0) k 1)
        (shiftField (p.side.sign * 1) (p.inPocket k h))) := by
    refine ae_of_ae_map hE.1 ?_
    rw [hE.2]; exact hO
  filter_upwards [hfol, hland, hjoin, hgoodY] with h h2 h3 h4 h5
  have hL := lands_of h3
  obtain ⟨-, -, hF'⟩ := h2
  rw [sub_zero] at hF'
  have hY : (fun h => graphPath k ((stp k ρ).word k 1 0) (shiftField 1 h)) h = lineY k ρ h := rfl
  set e := graphPath k (pword hp ((stp k ρ).word k 0 0) k 1)
    (shiftField (p.side.sign * 1) (p.inPocket k h)) with hedef
  have hupe : ∀ z, translate ((p.side.sign * 1 : ℝ) : ℂ) z = up z := fun z => by rw [hsgn]; rfl
  obtain ⟨s, hs, a1, a2, a3, a4⟩ := visit hg hp one_pos hL.sub one_pos ⟨zero_le_one, le_rfl⟩
    (fun t ht => by
      rw [hupe]
      rcases hL.before ⟨t, ht, rfl⟩ with h6 | ⟨z, hz, hze⟩
      · exact Or.inl (up_half h6)
      · refine Or.inr ⟨z + 1, ?_, ?_⟩
        · show 0 < p.side.sign * (z + 1)
          rw [hOut.sign, one_mul]
          linarith [show (0 : ℝ) ≤ z from hz]
        · rw [← hze, up_real])
    (by
      obtain ⟨z, hz, hze⟩ := hL.finish
      refine ⟨z + 1, ?_, ?_⟩
      · show 0 < p.side.opp.sign * (z + 1)
        rw [hOut.side]
        show 0 < (-1 : ℝ) * (z + 1)
        linarith [show z < -1 from hz]
      · rw [hupe, show e.run 1 = realPt z from hze.symm, up_real]) hF'
  have hC : ∀ z, p.chart (up z) = out x z := fun z => by rw [hOut.eq]; rfl
  rw [hupe, hC] at a1
  -- the physical second line
  obtain ⟨s', hs', b1, b2⟩ := map_first (c := lineY k ρ h) (F := up) (subset_univ _)
    cont_up.continuousOn hs (P := fun q => q ∉ x.trace ∧ ∃ u' ∈ Ico (0 : ℝ) 1, q = out x (e.run u'))
    fun u hu => by
      obtain ⟨c1, u', hu', c2⟩ := a4 u hu
      rw [hupe, hC] at c2
      exact ⟨c1, u', hu', c2⟩
  have hysimp : ((lineY k ρ h).map up).Simple := simple_up h5.1 h5.2.2.2
  obtain ⟨σ, hσ⟩ := joined_of_first hysimp h4 hs' (by rw [b1]; exact a2) (by rw [b1]; exact a3)
    fun u hu => (b2 u hu).1
  refine First.eq ⟨σ, s', hσ, ?_⟩ hg.1 hL.sub h5
  refine map_eq_part hL.simple hL.sub hOut.cont hOut.inj hysimp hσ.t.1 hσ.t.2.le ?_ ?_ ?_
  · rw [hL.start, hOut.zero, ← up_zero, ← h5.2.1]
    exact N6_3Fin.map_start_of cont_up _
  · rw [b1]; exact a1
  · intro u hu
    obtain ⟨-, u', hu', c2⟩ := b2 u hu
    exact ⟨e.run u', ⟨u', ⟨hu'.1, hu'.2.le⟩, rfl⟩, c2.symm⟩

/-- **The law of the two lines from the first line and an outgoing arm.** -/
theorem first_law (hk : flowing k) (hρ : -2 < ρ) (hO : ∀ᵐ c ∂chordal k (outgoing k), landed c) :
    (paired k ((stp k ρ).word k 0 0)).map (fun z => (z.1, lineY k ρ z.2)) =
      ((adjLaw k ρ (-k/2)).prod (chordal k (outgoing k))).map (fun z => (z.1, second z)) := by
  have hprob := isProb_paired hk.1 (stp k ρ) 0 0
  have hO' : IsProbabilityMeasure (chordal k (outgoing k)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (three_ordered _ _ _)
  have hY : AEMeasurable (lineY k ρ) ((paired k ((stp k ρ).word k 0 0)).map Prod.snd) := by
    have h1 := (lineY_law (ρ := ρ) hk).1
    have hgl := N15_6.hasLawOn_graphPath hk.1 (N5_2.word_ordered (stp k ρ) k 1 0)
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_shiftField 1).aemeasurable
    rw [Measure.map_map (measurable_shiftField 1) measurable_snd]
    have := shift_law hk.1 (stp_valid k ρ) (paired_gff hk.1 (stp_valid k ρ)) 1
    show AEMeasurable _ (Measure.map (fun ω : Curve × HField => shiftField 1 ω.2) _)
    rw [this]
    exact hgl.1
  have h := law_graph hY measurable_second (first_ae hk hρ hO)
  rwa [first_fst hk.1] at h

end IGBlueprint.Lib.N15_8Fin
