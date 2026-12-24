import IGBlueprint.Lib.N50_2FinLkd
import IGBlueprint.Lib.N63_1FinHst
import IGBlueprint.Lib.N64_2FinSlE
import IGBlueprint.Lib.N47_2FinLawTop
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N47_2FinLawPrdStp
import IGBlueprint.Lib.N47_2FinLawRstAsm

/-!
# Node 50.2, `KerStep`: the closing chord for fixed depths

For fixed depths `e` the two boundary paths `outC K (e, g)` of the closing chord are the two walks of 47.2 for the outward field (`wks_ae`). So the cells
between them have the law of 47.2, given the two paths (`good_fix`). `Fct`: the other facts which hold almost surely: the path of 47.2 is the reversed closing
chord, and the chord misses the rational points before the depths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (gaps dual_flowing tipPlan two_walks)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri eq_chord walk_tame)
open IGBlueprint.Lib.N47_2FinLaw (GoodAt Cod Rel Btw Into tipB wks aem_wks fixStep out MeaStep meaStep_of chtStep wrdStep restStep)
open IGBlueprint.Lib.N63_1Fin (wd Dep ft olS arc arcO outC outer chd side_walk tri_walks wd_legal inner_legal' pre_ae meas_outC meas_wd meas_chd out0 meas_out0)

variable {K : ℝ} {e : Side → ℝ}

theorem outS_perm (hK : narrow K) (he : Dep e) : (outS K (wd K e)).permits (dual K) tipPlan := by
  have := N47_2Fin.outer_permits hK.1 (wd_legal hK he) (x₀ := 0) (Or.inl rfl) (u := tipPlan) fun i hi => by
    obtain ⟨s, rfl⟩ := N47_2Fin.mem_tipPlan hi; exact N47_2Fin.abs_θ s
  rwa [N47_2FinTip.moved_zero, ← N47_2Fin.outS_eq] at this

/-- **The boundary paths are the walks**, for the outward field. -/
theorem wks_out (hK : narrow K) (he : Dep e) : ∀ᵐ h ∂(outS K (wd K e)).law,
    wks K (outS K (wd K e)) h = ((olS e .left).join (arcO K e h .left), (olS e .right).join (arcO K e h .right)) := by
  have hb : (outS K (wd K e)).valid := outS_valid
  have hk := dual_flowing hK.1
  have ha := outS_perm hK he
  have hP : IsProbabilityMeasure (outS K (wd K e)).law := (N47_2Fin.gff_of_law hb).1
  obtain ⟨X, E, F⟩ := N47_2Fin.Wal.frame_law hK.1 hb (inner_legal' hK he)
  filter_upwards [side_walk hK he .left F.hist, side_walk hK he .right F.hist, tri_walks hK.1 hb (inner_legal' hK he) F,
    two_walks hk hb ha F.hist, walk_tame hk hb ha .left, walk_tame hk hb ha .right] with h h1 h2 ⟨L, R, h3, h4, h5⟩ h6 h7 h8
  have eL : N47_2Fin.Wal.wk (dual K) (outS K (wd K e)) .left h = L := eq_chord h7 h3.sL h3.hL ((h6 .left).trans h4.symm)
  have eR : N47_2Fin.Wal.wk (dual K) (outS K (wd K e)) .right h = R := eq_chord h8 h3.sR h3.hR ((h6 .right).trans h5.symm)
  have o := h3.order
  rw [h1.1 L ⟨o.1, o.2.2.1⟩ h4, h2.1 R ⟨o.2.1, o.2.2.2.1⟩ h5]
  exact Prod.ext eL eR

/-- The two boundary paths, in the measurable form. -/
def bks (K : ℝ) (p : (Side → ℝ) × HField) : Curve × Curve := (outC K p .left, outC K p .right)

theorem meas_bks (hK : narrow K) : Measurable (bks K) := (meas_outC hK .left).prodMk (meas_outC hK .right)

/-- **The boundary paths are the walks** of the data at the tip of a slit of length zero. -/
theorem wks_ae (hK : narrow K) (he : Dep e) : ∀ᵐ g ∂(wd K e).field K,
    wks K (tipB K (N64_2Fin.base K (wd K e))) (centeredOut (dual K) g) = bks K (e, g) := by
  have hlaw := N47_2Fin.Pie.out_law K (wd K e)
  rw [← N47_2Fin.outS_eq] at hlaw
  have h1 := wks_out hK he
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1, pre_ae hK he] with g a1 a2
  rw [N64_2Fin.base_wks hK.1, ← N47_2Fin.outS_eq, a1]
  exact Prod.ext (N63_1Fin.outC_eq he (a2.start .left)).symm (N63_1Fin.outC_eq he (a2.start .right)).symm

theorem meaStep : MeaStep := meaStep_of chtStep wrdStep restStep

theorem meas_base (hK : narrow K) : Measurable fun e : Side → ℝ => N64_2Fin.base K (wd K e) := by
  have h : (fun e : Side → ℝ => N64_2Fin.base K (wd K e)) = fun e => (out0 K e, (0 : ℝ)) := funext fun e => by
    show (((wd K e).outerSteps K).word (dual K) 0 0, (0 : ℝ)) = _
    rw [← N47_2Fin.outS_eq]; rfl
  rw [h]; exact (meas_out0 hK).prodMk measurable_const

/-- **The conditional law of the outward field given the boundary paths is good.** -/
theorem good_fix (hK : narrow K) (he : Dep e) {θ : Kernel (Curve × Curve) HField} [IsMarkovKernel θ]
    (h : ((wd K e).field K).map (fun g => (bks K (e, g), g)) = ((wd K e).field K).map (fun g => bks K (e, g)) ⊗ₘ θ) :
    ∀ᵐ b ∂((wd K e).field K).map (fun g => bks K (e, g)),
      GoodAt K (N64_2Fin.base K (wd K e)) b.1 b.2 ((θ b).map (centeredOut (dual K))) := by
  have hP : IsProbabilityMeasure ((wd K e).field K) := N7_1F.isProb_word K _
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set P := (wd K e).field K with hPd
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out (dual K)
  have hW : Measurable fun g => bks K (e, g) := (meas_bks hK).comp measurable_prodMk_left
  have hl := (N47_2Fin.Pie.out_law K (wd K e)).2
  have hperm := N64_2Fin.base_permits hK.1 (wd_legal hK he)
  have e0 : (tipB K (N64_2Fin.base K (wd K e))).law = P.map (centeredOut (dual K)) := (N64_2Fin.base_law hK.1).trans hl.symm
  have hwk := aem_wks hK.1 (N47_2Fin.tipSteps_valid _ _) hperm
  have e1 : wks K (tipB K (N64_2Fin.base K (wd K e))) ∘ centeredOut (dual K) =ᵐ[P] fun g => bks K (e, g) := wks_ae hK he
  rw [e0] at hwk
  have e2 : (P.map (centeredOut (dual K))).map (wks K (tipB K (N64_2Fin.base K (wd K e)))) = P.map fun g => bks K (e, g) := by
    rw [AEMeasurable.map_map_of_aemeasurable hwk hm.aemeasurable]; exact Measure.map_congr e1
  have hF := fixStep K _ hK.1 hperm (θ.map (centeredOut (dual K))) (Kernel.IsMarkovKernel.map _ hm) (by
    have e4 : AEMeasurable (fun h => (wks K (tipB K (N64_2Fin.base K (wd K e))) h, h)) (P.map (centeredOut (dual K))) := hwk.prodMk aemeasurable_id
    rw [e0, e2, AEMeasurable.map_map_of_aemeasurable e4 hm.aemeasurable]
    have e3 : (P.map fun g => (bks K (e, g), g)).map (Prod.map id (centeredOut (dual K))) = P.map fun g => (bks K (e, g), centeredOut (dual K) g) := by
      have mm : Measurable fun g : HField => (bks K (e, g), g) := hW.prodMk measurable_id
      rw [Measure.map_map (measurable_id.prodMap hm) mm]; rfl
    have e5 : (fun h => (wks K (tipB K (N64_2Fin.base K (wd K e))) h, h)) ∘ centeredOut (dual K) =ᵐ[P]
        fun g => (bks K (e, g), centeredOut (dual K) g) := e1.mono fun g hg => Prod.ext hg rfl
    rw [Measure.map_congr e5]
    rw [← e3, h, Measure.compProd_map hm])
  rw [e0] at hF
  refine AeFactor.ae_map_of_ae hW ?_
  filter_upwards [ae_of_ae_map hm.aemeasurable hF, e1] with g a1 a2
  have a2' : wks K (tipB K (N64_2Fin.base K (wd K e))) (centeredOut (dual K) g) = bks K (e, g) := a2
  rw [a2', Kernel.map_apply _ hm] at a1
  exact a1

/-! ### The other facts for fixed depths -/

/-- What holds for almost every field, for fixed depths. -/
structure Fct (K : ℝ) (e : Side → ℝ) (g : HField) : Prop where
  pre : N63_1Fin.Pre K e g
  out : out K (N64_2Fin.base K (wd K e)) (centeredOut (dual K) g) = (chd K e g).map exchange
  mis : ∀ (s : Side) (x : ℚ), 0 < s.sign * x → s.sign * x < |e s| → realPt x ∉ (chd K e g).trace

theorem out_ae (hK : narrow K) (he : Dep e) : ∀ᵐ g ∂(wd K e).field K,
    out K (N64_2Fin.base K (wd K e)) (centeredOut (dual K) g) = (chd K e g).map exchange := by
  filter_upwards [N63_1Fin.chd_ae hK he] with g hg
  unfold out
  rw [N64_2Fin.base_inner hK.1, ← N47_2Fin.outS_eq, N42_3Fin.signedIn_eq, show QuantumZipper.chiC (dual K) = chi (dual K) from rfl, N47_2Fin.ret_out, hg]

theorem mis_ae (hK : narrow K) (he : Dep e) {s : Side} {x : ℝ} (h0 : 0 < s.sign * x) (h1 : s.sign * x < |e s|) :
    ∀ᵐ g ∂(wd K e).field K, realPt x ∉ (chd K e g).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := N63_1Fin.wd_ordered (K := K) he
  have hax : |x| = s.sign * x := by
    have h2 : |s.sign * x| = |x| := by rw [abs_mul]; cases s <;> simp [Side.sign]
    rw [← h2, abs_of_pos h0]
  have hc : (wd K e).cum s |x| = 0 := by
    rw [hax]
    cases s
    · rw [N63_1Fin.cum_left he, ite_eq_right]
      rw [abs_of_nonpos he.left] at h1; exact not_le.2 h1
    · rw [N63_1Fin.cum_right he, ite_eq_right]
      rw [abs_of_nonneg he.right] at h1; exact not_le.2 h1
  have h := N51_3Fin.miss_point hK0 hv (s := s) (x := x) h0 (fun y hy _ => (wd_legal hK he).2 s y hy) (by
    rw [hc]; unfold crit; linarith [hK.2])
  have h2 := (N47_2Fin.Wal.jointGraph_spec.2 K _ hK0 hv).2
  rw [← N6_3.paired_fst hK0 hv] at h
  have h3 := ae_of_ae_map measurable_fst.aemeasurable h
  rw [← N37_3.paired_snd hK0 hv]
  have hm : Measurable fun g : HField => chd K e g := (meas_chd K).comp measurable_prodMk_left
  refine (ae_map_iff measurable_snd.aemeasurable ((N10_9Fin.measurableSet_on.preimage (measurable_const.prodMk hm)).compl)).2 ?_
  filter_upwards [h2, h3] with q a1 a2
  show realPt x ∉ (jointGraph ((K, wd K e), q.2)).trace
  rw [show jointGraph ((K, wd K e), q.2) = q.1 from a1]; exact a2

theorem fct_ae (hK : narrow K) (he : Dep e) : ∀ᵐ g ∂(wd K e).field K, Fct K e g := by
  have h : ∀ᵐ g ∂(wd K e).field K, ∀ (s : Side) (x : ℚ), 0 < s.sign * x → s.sign * x < |e s| → realPt x ∉ (chd K e g).trace := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun x => ?_
    by_cases h : 0 < s.sign * (x : ℝ) ∧ s.sign * (x : ℝ) < |e s|
    · filter_upwards [mis_ae hK he h.1 h.2] with g hg _ _ using hg
    · exact ae_of_all _ fun g h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [pre_ae hK he, out_ae hK he, h] with g a1 a2 a3 using ⟨a1, a2, a3⟩

end IGBlueprint.Lib.N50_2Fin
