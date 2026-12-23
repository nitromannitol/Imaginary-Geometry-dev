import IGBlueprint.Lib.N64_6FinNul
import IGBlueprint.Lib.N64_6FinPts
import IGBlueprint.Lib.N64_4FinMea
import IGBlueprint.Lib.N64_3FinFib
import IGBlueprint.Lib.N61_2FinBas

/-!
# Node 64.6: `FootStep`

If the foot lay on the opposite old side, it would be a contact of the old band, and so its image would cut the past. With the past held fixed the cuts have null
preimage in the parameter of the cell, and the foot avoids null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N51_1Fin.Krn (Mks mks_ae Tgt tgt_ae cod_det)
open IGBlueprint.Lib.N51_1Fin.Tre (Rd)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_cl)
open IGBlueprint.Lib.N49_3Fin (toH)

variable {d : Fusion} {K : ℝ} {w : Word} {u : ℂ}

/-- **The foot on the opposite side is a contact of the old band.** -/
theorem foot_contact (h : glue d) (hG : N60_4Fin.Good d) (hq : q d ∈ (Z d).trace) :
    q d ∈ (oldBanks d).contacts ∧ q d ≠ rPlus d ∧ q d ≠ pole ∧ coverIn d.u (q d) = intrinsicMap d (foot d) := by
  obtain ⟨⟨q1, q2, q3, -⟩, ⟨-, e2, -, e4, e5, -, -, -, e9⟩, ⟨-, -, -, l4, l5, -, -, l8, -⟩, -⟩ := h
  have hw : lapOf (foot d) ∈ Ioo (-1 : ℝ) 0 := q2
  have h3 : lapOf (foot d) ≠ 0 := hw.2.ne
  have h4 : foot d ≠ pole := fun e => h3 (by rw [e, ← lapAt_zero, lapOf_lapAt])
  have hlapq : lapAt (lapOf (foot d)) = foot d := by
    obtain ⟨x, hx⟩ := N57_2Fin.front_half q1.2 h4
    have hx : foot d = realPt x := hx
    rw [hx] at h3 ⊢
    rw [lapAt_ne h3]
    show realPt (-(fullTurn * coverLap ((x:ℝ):ℂ).re)⁻¹) = realPt x
    rw [Complex.ofReal_re]
    have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
    congr 1; unfold coverLap; field_simp
  have hcl : (Fusion.side d).toRight (foot d) ∈ closure half := toRight_cl _ (hlapq ▸ front_cl (lapAt_front _))
  have hup : ContinuousOn (up d) (closure half) := e4.comp (cont_toRight _).continuousOn fun _ hx => toRight_cl _ hx
  have hcov : coverIn d.u (q d) = intrinsicMap d (foot d) := e9 hcl
  have hlap : q d ∈ (lap d).trace := by
    have h1 := lapArc_trace 0 (-1)
    have h2 : (lapArc 0 (-1)).trace ⊆ closure half := by rw [h1.1]; rintro _ ⟨x, -, rfl⟩; exact front_cl (lapAt_front x)
    show q d ∈ ((lapArc 0 (-1)).map (up d)).trace
    rw [(N7_4Fin.map_facts' (hup.mono h2)).2.2, h1.1, uIcc_of_ge (by norm_num)]
    exact ⟨_, ⟨_, ⟨hw.1.le, hw.2.le⟩, hlapq⟩, rfl⟩
  have hside : q d ∈ (oldBanks d (Fusion.side d)).trace := by
    rw [l8, N7_3Fin.trace_join (l4.trans l5.symm)]; exact Or.inl hlap
  refine ⟨N47_2Fin.contact_of hside hq (by cases Fusion.side d <;> decide), fun e => h4 ?_, fun e => pole_out hG (by rw [← e, hcov]; exact q3), hcov⟩
  have h5 : inclusion d ((Fusion.side d).toRight (foot d)) = inclusion d pole := by rw [e2]; exact e
  have h6 := e5 hcl (front_cl N17_2Far.pole_mem_frontier) h5
  rw [← N1_1.toRight_invol (Fusion.side d) (foot d), h6, N1_3.toRight_pole]

/-- The cell at the time `t` is off the path up to an earlier time. -/
theorem dom_off {r : Radial} (hW : N47_2Fin.Whole r) (hA : N23_1Fin.AllGen r.W) (hu : u ∈ H) {s t : ℝ≥0} (hst : s ≤ t) :
    Disjoint (diskToHalf u '' (pt '' radialDomain r.W t)) ((r.arc s).map (diskToHalf u)).trace := by
  rw [N49_3Fin.cut_trace hW hu s, disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, e⟩
  have h1 : radialTip r.W v = z := N51_1Fin.Tre.toH_inj hu e
  exact N23_1Fin.traceSet_disjoint (hA.gen0 t) (Or.inr ⟨v, ⟨hv.1, hv.2.trans hst⟩, h1⟩) hz

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The image of the foot is measurable. -/
theorem foot_meas (h35 : Open35_3) (h57 : N57_2Fin.Statement) (hN : NullStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    AEMeasurable (fun g => intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u))) (w.field K) := by
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => Fusion.chart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine h1.congr (Eventually.of_forall fun g => ?_)
    exact ite_eq_left hp
  have hck : ∀ᵐ g ∂w.field K, N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u)) := (tgt_ae h35 hK hw hu).mono fun g hg => hg.ck
  have hi := N64_4Fin.image_meas h35 (N64_4Fin.rootLift_of h57) hK hw hu
  have hre : ∀ᵐ g ∂w.field K, coverOut Complex.I (N64_4Fin.footOf (Fusion.side (fusedAt K w g u)) (rootBanks K (Fusion.side (fusedAt K w g u)) Complex.I
      (Fusion.unsigned (fusedAt K w g u)) (Fusion.side (fusedAt K w g u)))) ∈ closure half :=
    N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => coverOut Complex.I (N64_4Fin.footOf s (rootBanks K s Complex.I h s)) ∈ closure half) fun s =>
      (hN K s hK ∅ (by simp)).mono fun h ⟨x, _, hx⟩ => by
        show coverOut Complex.I (footOf s (rootBanks K s Complex.I h s)) ∈ _
        rw [hx]; exact N9_8.realPt_mem_closure_half x
  have hq := N42_1Fin.aemeasurable_mapCurve (hck.mono fun g hg => hg.K_cont) hch (CurveMeas.measurable_const_curve.comp_aemeasurable hi)
    (hre.mono fun g hg => by
      show (Curve.const _).trace ⊆ _
      rw [DefectA06.trace_const]; exact singleton_subset_iff.2 hg)
  refine (N43_3Fin.measurable_finish.comp_aemeasurable hq).congr ?_
  filter_upwards [hre, hck] with g h1 h2
  show Curve.finish _ = intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u))
  refine Eq.trans ?_ (N64_4Fin.foot_read (fusedAt K w g u)).symm
  have h3 := (N59_2Fin.map_facts' (c := Curve.const (coverOut Complex.I (N64_4Fin.footOf (Fusion.side (fusedAt K w g u)) (rootBanks K (Fusion.side (fusedAt K w g u)) Complex.I
      (Fusion.unsigned (fusedAt K w g u)) (Fusion.side (fusedAt K w g u)))))) (f := Fusion.chart (fusedAt K w g u)) (isClosed_closure (s := half)).isCompact
      (by rw [DefectA06.trace_const]; exact singleton_subset_iff.2 h1) h2.K_cont).2.1
  have h4 : ∀ q : Sph, (Curve.const q).finish = q := fun q => by
    have : (Curve.const q).finish ∈ (Curve.const q).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rwa [DefectA06.trace_const] at this
  rw [h4] at h3
  exact h3

/-- The past up to a fixed time is measurable. -/
theorem cutAt_meas (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) :
    AEMeasurable (fun g => cutAt (fusedAt K w g u) t) (w.field K) := by
  have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
  have hd : Rd (w.field K) (N33_1Rep.radialTarget K w u) (fun _ => t) (w.circular K u) := ⟨hD.mR, aemeasurable_const, hD.run⟩
  exact hd.arc hu

end Meas

/-- **`FootStep`.** -/
theorem footStep : FootStep := by
  intro h35 h47 h57 h604 h645 hN K w u hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hy := foot_meas h35 h57 hN hK hw hu
  have hT : AEMeasurable (fun g => Fusion.time (fusedAt K w g u)) (w.field K) := (N51_1Fin.Tre.pth_of h35 hK hw hu).mT
  have key : ∀ q' : ℚ, ∀ᵐ g ∂w.field K, ¬ ((q' : ℝ).toNNReal < Fusion.time (fusedAt K w g u) ∧ intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) ∈ half ∧
      Piv (cutAt (fusedAt K w g u) (q' : ℝ).toNNReal) (intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)))) := fun q' => by
    set t := (q' : ℝ).toNNReal
    refine N64_3Fin.fibreStep h35 K w hK hw u hu (fun g => Lts (fusedAt K w g u) ∧ Tgt K w u g ∧ Mks (w.circular K u) (N33_1Rep.radialTarget K w u g)) _
      ((late_ae h35 h47 hK hw hu).and ((tgt_ae h35 hK hw hu).and (mks_ae h35 hK hw hu))) ?_ ?_
    · refine NullMeasurableSet.compl (s := {g | _ ∧ _ ∧ _}) ((nullMeasurableSet_lt aemeasurable_const hT).inter
        ((hy.nullMeasurableSet_preimage N64_3Fin.half_meas).inter (um_piv.pre ((cutAt_meas h35 hK hw hu t).prodMk hy))))
    · intro g₀ ⟨hL, hT₀, hM₀⟩
      set S := {x : ℝ | Fusion.chart (fusedAt K w g₀ u) (realPt x) ∈ half ∧ Piv (cutAt (fusedAt K w g₀ u) t) (Fusion.chart (fusedAt K w g₀ u) (realPt x))} with hS
      have h0 : volume (if t < Fusion.time (fusedAt K w g₀ u) then S else ∅) = 0 := by
        split_ifs with ht
        · refine cut_null hL ht hT₀.ck.extended ?_
          exact dom_off hT₀.run.whole hT₀.run.gen hu ht.le
        · simp
      filter_upwards [hN K _ hK _ h0] with U ⟨x, hx, hx'⟩ g ⟨_, hTg, hMg⟩ ⟨_, _, hp, hs, hc, _⟩ hU ⟨h1, h2, h3⟩
      obtain ⟨e1, e2, -⟩ := cod_det hT₀ hTg hM₀ hMg hp
      rw [← e1] at h1
      rw [ite_eq_left h1] at hx
      have hyx : intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) = Fusion.chart (fusedAt K w g₀ u) (realPt x) := by
        refine (N64_4Fin.foot_read (fusedAt K w g u)).trans ?_
        rw [← hs, ← hc, hU]
        exact congrArg (Fusion.chart (fusedAt K w g₀ u)) hx'
      have hcut : cutAt (fusedAt K w g u) t = cutAt (fusedAt K w g₀ u) t :=
        congrArg (fun A : Curve => A.map (diskToHalf u)) (N61_2Fin.arcW_congr fun s hs => (e2 s (hs.trans h1.le)).symm)
      rw [hyx] at h2 h3
      rw [hcut] at h3
      exact hx ⟨h2, h3⟩
  filter_upwards [late_ae h35 h47 hK hw hu, h645 K w u hK hw hu, ae_all_iff.2 key] with g hL hg hk
  intro _ hq
  obtain ⟨h1, h2, h3, h4⟩ := foot_contact hg hL.good hq
  obtain ⟨t₀, ht₀, h5⟩ := piv_of_contact hL.good hg.2.2.1.1 h1 h2 h3
  obtain ⟨q', hq1, hq2⟩ : ∃ q' : ℚ, t₀ < (q' : ℝ).toNNReal ∧ (q' : ℝ).toNNReal < Fusion.time (fusedAt K w g u) := by
    obtain ⟨q', a, b⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 ht₀)
    exact ⟨q', Real.lt_toNNReal_iff_coe_lt.2 a, (Real.toNNReal_lt_iff_lt_coe (t₀.2.trans a.le)).2 b⟩
  refine hk q' ⟨hq2, hg.1.2.2.1, ?_⟩
  rw [← h4]; exact h5 _ ⟨hq1, hq2⟩

end IGBlueprint.Lib.N64_6Fin
