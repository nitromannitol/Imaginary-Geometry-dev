import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N13_2FinOne
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N63_4FinWrd
import IGBlueprint.Lib.N63_4FinFar
import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N36_2FinReaCnd
import IGBlueprint.Lib.N12_1FinRef
import IGBlueprint.Lib.N36_2FinAsm

/-!
# Node 63.4: the eastern attempt

`meas_far`: the event `Far d` is measurable. `meas_east`: the graph of the eastern word is measurable. `eastStep : EastStep`: by node
62.5 the eastern field has, given the landing record, the law of the field of the eastern word; so the attempt is a chord with the
eastern word, and `farStep` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (dd)
open IGBlueprint.Lib.N56_3Fin (Low near0 measurableSet_Low)
open IGBlueprint.Lib.N62_7Fin (Slit viewed Rnd seen Vers rnd_slit glue meas_moveF width_pos viewed_valid slit_valid)

/-! ### The event is measurable -/

theorem dimH_inv {S : Set ℝ} (h : ∀ x ∈ S, x ≠ 0) : dimH ((fun x : ℝ => -x⁻¹) '' S) = dimH S := by
  have key : ∀ S : Set ℝ, (∀ x ∈ S, x ≠ 0) → dimH ((fun x : ℝ => -x⁻¹) '' S) ≤ dimH S := fun S h =>
    DifferentiableOn.dimH_image_le (𝕜 := ℝ) (((differentiableOn_id (𝕜 := ℝ)).inv h).neg)
  refine (key S h).antisymm ?_
  have h2 : (fun x : ℝ => -x⁻¹) '' ((fun x : ℝ => -x⁻¹) '' S) = S := by
    rw [image_image]; exact (image_congr fun x _ => by simp).trans (image_id' S)
  conv_lhs => rw [← h2]
  refine key _ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact neg_ne_zero.2 (inv_ne_zero (h x hx))

/-- The exchange moves the points near `-∞` to the points near `0⁺`. -/
theorem near_exch (c : Curve) {r : ℝ} (hr : 0 < r) : dimH (near0 (c.map exchange) r) = dimH (c.realTrace ∩ Iio (-r⁻¹)) := by
  rw [← dimH_inv (S := c.realTrace ∩ Iio (-r⁻¹)) fun x hx => by
    have h1 : x < -r⁻¹ := hx.2
    have := inv_pos.2 hr
    linarith]
  congr 1
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := map_exchange_mem h1
    rw [DefectA03.exchange_realPt h2.ne'] at h4
    exact ⟨-y⁻¹, ⟨h4, mem_Iio.2 (neg_lt_neg ((inv_lt_inv₀ hr h2).2 h3))⟩, by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have h2 : x < -r⁻¹ := h2
    have h3 := inv_pos.2 hr
    have h4 : x < 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · show realPt (-x⁻¹) ∈ (c.map exchange).trace
      rw [N30_2Trace.trace_map c N17_2Rev.continuous_exchange]
      exact ⟨_, h1, DefectA03.exchange_realPt h4.ne⟩
    · have := inv_lt_zero.2 h4; show 0 < -x⁻¹; linarith
    · show -x⁻¹ < r
      rw [← inv_neg]
      exact (inv_lt_comm₀ (by linarith) hr).2 (by linarith)

theorem far_iff {d : ℝ≥0∞} {c : Curve} : Far d c ↔ c.trace ⊆ closure half ∧
    ∀ (j : ℕ) (q : ℚ), ENNReal.ofReal q < d → c.map exchange ∉ Low q (1/((j:ℝ)+1)) := by
  refine and_congr_right fun _ => ⟨fun h j q hq hc => ?_, fun h M => ?_⟩
  · have h1 : dimH (near0 (c.map exchange) (1/((j:ℝ)+1))) ≤ ENNReal.ofReal q := hc
    rw [near_exch c (by positivity)] at h1
    exact (hq.trans_le (h _)).not_ge h1
  · obtain ⟨j, hj⟩ := exists_nat_gt M
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨q, -, hbq, hqd⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    have h2 := h j q (by simpa [ENNReal.ofReal] using hqd)
    have h3 : ENNReal.ofReal q < dimH (near0 (c.map exchange) (1/((j:ℝ)+1))) := not_le.1 h2
    rw [near_exch c (by positivity)] at h3
    refine (show b < ENNReal.ofReal q by simpa [ENNReal.ofReal] using hbq).trans (h3.trans_le (dimH_mono ?_))
    refine inter_subset_inter_right _ (Iio_subset_Iio ?_)
    rw [one_div, inv_inv]; linarith

theorem meas_far (d : ℝ≥0∞) : MeasurableSet {c : Curve | Far d c} := by
  have e : {c : Curve | Far d c} = {c | c.trace ⊆ closure half} ∩ ⋂ j : ℕ, ⋂ q : ℚ, ⋂ (_ : ENNReal.ofReal q < d),
      (fun c : Curve => c.map exchange) ⁻¹' (Low q (1/((j:ℝ)+1)))ᶜ := by
    ext c
    rw [show c ∈ {c : Curve | Far d c} ↔ Far d c from Iff.rfl, far_iff]
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
    rfl
  rw [e]
  exact N12_1Fin.measurableSet_sub.inter (.iInter fun j => .iInter fun q => .iInter fun _ =>
    N12_1Fin.measurable_exch (measurableSet_Low _ _).compl)

/-! ### The eastern graph -/

/-- The graph of the eastern word. -/
def east (a : Arrival) : Curve :=
  N47_2Fin.jointGraph ((a.k, a.singleWord .right), shift (viewed N43_3Fin.flip a .right) (Side.right.sign * a.cornerShift .right))

theorem attempt_east {a : Arrival} (h : (a.singleWord .right).legal) :
    attempt N43_3Fin.flip N47_2Fin.jointGraph a .right = east a := by
  unfold attempt
  simp only [h, ↓reduceIte]
  rfl

/-- **The eastern graph is measurable.** -/
theorem meas_east {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField} (hb : b.valid) :
    let A := fun g => (⟨k,θ,b,z,h g⟩ : Arrival)
    AEMeasurable (fun g => (A g).record) P → AEMeasurable (fun g => (A g).unzipped) P →
      (∀ᵐ g ∂P, Slit (A g).stem z (A g).x (A g).port (A g).seam) → AEMeasurable (fun g => east (A g)) P := by
  intro A hrec hunz hS
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨G, hG, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := rnd_slit (h := h) hb hGm (measurable_fst.comp hrcm) hp hS'
  -- the shift of the index `m`
  let T : ℤ → ℝ := fun m => Side.right.sign * (-Side.right.sign * lam k - arriveHeight k m .right)
  have hT : ∀ m, ∀ g ∈ G ∩ (fun g => (hrec.mk _ g).2.1) ⁻¹' {m}, Side.right.sign * (A g).cornerShift .right = T m := fun m g hg => by
    have h1 : (A g).index = m := (hS' g hg.1).2.2.1.trans hg.2
    unfold Arrival.cornerShift
    rw [h1]
  have hW : ∀ m : ℤ, ∃ W : HField → Word, Measurable W ∧ ∀ g ∈ G ∩ (fun g => (hrec.mk _ g).2.1) ⁻¹' {m},
      (A g).singleWord .right = W g := fun m => by
    have h3 : Rnd (G ∩ (fun g => (hrec.mk _ g).2.1) ⁻¹' {m}) fun g => (A g).singleData .right := by
      refine (((hR m).seen .right hr).height (T m)).congr fun g hg => ?_
      have e1 : (A g).viewedData .right = seen .right ((A g).port .right) (A g).slitData := rfl
      unfold Arrival.singleData
      rw [e1, hT m g hg, (hlr g hg.1).2]
    exact h3.word (hGm.inter (hn (measurableSet_singleton m))) k
  choose W hWm hWe using hW
  have hf : Measurable fun g => moveField hWin (r g : ℂ) 0 (hunz.mk _ g) := meas_moveF.comp (hunz.measurable_mk.prodMk hr)
  have hV : ∀ m, Measurable fun g => shift (moveField hWin (r g : ℂ) 0 (hunz.mk _ g)) (T m) := fun m =>
    (ExtMillerWu.meas_shift (T m)).comp hf
  refine ⟨fun g => N47_2Fin.jointGraph ((k, W (hrec.mk _ g).2.1 g), shift (moveField hWin (r g : ℂ) 0 (hunz.mk _ g)) (T (hrec.mk _ g).2.1)),
    ?_, ?_⟩
  · exact N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk (glue hn hWm)).prodMk (glue hn hV))
  · filter_upwards [hG] with g hg
    have hu : (A g).unzipped = hunz.mk _ g := (hGs g hg).2
    show N47_2Fin.jointGraph ((k, (A g).singleWord .right), shift (moveField hWin ((A g).port .right : ℂ) 0 (A g).unzipped)
      (Side.right.sign * (A g).cornerShift .right)) = _
    rw [hWe _ g ⟨hg, rfl⟩, hT _ g ⟨hg, rfl⟩, hu, (hlr g hg).2]

/-! ### The law of the eastern attempt -/

/-- The bare word is in the range of returns. -/
theorem bare_returnRange {K : ℝ} (hK : narrow K) : Word.bare.returnRange K := by
  have h := fun s r => N36_2Fin.bare_cum s r
  refine ⟨⟨N13_2Fin.bare_ordered, fun s r _ => ?_⟩, fun s t _ => ?_⟩
  · rw [h]; norm_num
  · rw [h]
    have := hK.1; have := hK.2
    unfold crit avoid
    constructor <;> linarith

/-- The word depends only on the record. -/
theorem single_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (hk : a.k = a'.k) :
    a.singleWord .right = a'.singleWord .right := by
  unfold Arrival.singleWord Arrival.singleData
  rw [SameRecord.viewedData_eq h, SameRecord.cornerShift_eq h, hk]

theorem crit_qe {θ : ℝ} (hθ : θ ∈ Ico (π/2) (3*π/2)) : crit k5 < qe θ ∧ qe θ < avoid k5 := by
  obtain ⟨p1, p2⟩ := frac_mem hθ
  unfold crit avoid qe
  rw [k5_eq]
  constructor <;> linarith

/-- **The eastern attempt near `-∞`.** -/
theorem eastStep : EastStep := by
  intro θ hθ
  have hi : Complex.I ∈ H := (by simp : 0 < Complex.I.im)
  have hk : flowing k5 := flow5
  have hk2 : k5 ≠ 2 := by rw [k5_eq]; norm_num
  have hb : (Word.bare.outerSteps 5).valid := N47_2Fin.outerSteps_valid 5 _
  have hz := N62_7Fin.seed_mem hi
  have hlaw := N56_9Fin.out_law 5 Word.bare
  have hm : Measurable (centeredOut (dual 5)) := N56_9Fin.meas_out _
  have hprob : IsProbabilityMeasure (Word.bare.field 5) := N7_1F.isProb_word 5 _
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A := arr θ with hA
  set P := (Word.bare.field 5).restrict {g | (A g).regularHit} with hP
  have hN := (N62_5Fin.lawStep k5 (θ-π) (Word.bare.outerSteps 5) (-(Complex.I)⁻¹) hk hk2 hb hz
    (N62_5Fin.known_ae (θ := θ-π) N62_1Fin.statement N62_5Fin.seamStep narrow5 hb hz)).1
  rw [← hlaw] at hN
  have hNA : NullMeasurableSet {g | (A g).regularHit} (Word.bare.field 5) :=
    hN.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩
  have hslit : ∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam := (ae_restrict_iff'₀ hNA).2 (knownStep θ)
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := N62_5Fin.n62_5 5 .bare Complex.I θ narrow5 (N36_2Fin.bare_branching (by norm_num)) hi ⟨hθ.1, hθ.2.le⟩
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hG.1
  have hun : AEMeasurable (fun g => (A g).unzipped) P :=
    measurable_snd.comp_aemeasurable (hrec (bare_returnRange narrow5)).1.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hcon := N62_5Fin.const_ae hG
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  have hE : NullMeasurableSet {g | Far (dd k5 (qe θ)) (east (A g))} P :=
    (meas_east (k := k5) (θ := θ-π) hb hrm hun hslit).nullMeasurableSet_preimage (meas_far _)
  have hfar : ∀ᵐ g ∂P, Hit (A g) → g ∈ {g | Far (dd k5 (qe θ)) (east (A g))} := by
    refine N36_2Fin.of_cond hG hE ?_
    filter_upwards [hc', hpr, hcon, hslit] with g h1 h2 h3 h4 hh
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨-, -, -, h5, -⟩, h6⟩ := (h1.and h3).exists
    rw [SameRecord.viewedData_eq (hsame g g' h6)] at h5
    obtain ⟨hleg, htot⟩ := eastWord θ hθ g hh h4
    set C := Side.right.sign * (A g).cornerShift .right with hC
    have hvv : ((A g).viewedData .right).valid := by
      intro y hy
      filter_upwards [viewed_valid (slit_valid h4 hb) .right 0 y hy] with z hz'
      have hz' : ((A g).viewedData .right).value z + 0 = ((A g).viewedData .right).value y + 0 := hz'
      simpa using hz'
    obtain ⟨m1, f1⟩ := (N62_5Fin.fol_law hvv).shift C
    have hsv : ((A g).singleData .right).valid := viewed_valid (slit_valid h4 hb) .right C
    have h7 : HasLawOn (κ ((Arrival.record ∘ A) g)) (fun h => shift (viewed N43_3Fin.flip (A h) .right) C)
        (((A g).singleWord .right).field k5) := by
      refine ⟨m1.comp_aemeasurable h5.1, ?_⟩
      rw [show (fun h => shift (viewed N43_3Fin.flip (A h) .right) C) = (fun T : HField => shift T C) ∘
        fun h => viewed N43_3Fin.flip (A h) .right from rfl, ← AEMeasurable.map_map_of_aemeasurable m1.aemeasurable h5.1, h5.2]
      rw [show ((A g).singleWord .right).field k5 = ((A g).singleData .right).law from N42_1Fin.field_word hk.1 hsv]
      exact f1.eq hsv finite_empty fun x _ => rfl
    have h8 := N62_5Fin.pathOf_joint hk.1 hleg h7
    obtain ⟨c1, c2⟩ := crit_qe hθ
    have h9 := farStep k5 _ hk hleg (htot ▸ c1) (htot ▸ c2)
    rw [htot, ← N15_6.paired_fst hk.1 hleg.1, ← h8.2] at h9
    have h10 := ae_of_ae_map h8.1 (ae_of_ae_map measurable_fst.aemeasurable h9)
    filter_upwards [h10, h3] with g'' h11 h12
    have h13 := hsame g g'' h12
    show Far _ (N47_2Fin.jointGraph (((A g'').k, (A g'').singleWord .right),
      shift (viewed N43_3Fin.flip (A g'') .right) (Side.right.sign * (A g'').cornerShift .right)))
    rw [single_same h13 rfl, SameRecord.cornerShift_eq h13]
    exact h11
  filter_upwards [ae_imp_of_ae_restrict hfar, knownStep θ] with g h1 h2 a hh
  have S := h2 hh.hit
  show Far _ (attempt _ _ (arr θ g) .right)
  rw [attempt_east (eastWord θ hθ g hh S).1]
  exact h1 hh.hit hh

end IGBlueprint.Lib.N63_4Fin
