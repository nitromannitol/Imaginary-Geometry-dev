import IGBlueprint.Lib.N79_1RulPstMvlFld
import IGBlueprint.Lib.N79_1RulPstMvlFib
import IGBlueprint.Lib.N79_1RulPstMvlSrv
import IGBlueprint.Lib.N79_1RulPstMvlPre
import IGBlueprint.Lib.N79_1RulPstMov
import IGBlueprint.Lib.N79_1RulLauRng
import IGBlueprint.Lib.N79_1RulRsdAsm
import IGBlueprint.Lib.N79_1RulStyGeo

/-!
# `MoveLevel`

`stop_mean`: there is a mean of the field off the stopped line alone, given the stopped line and the mean. `stop_limit`: it has the heights of a flow line on
both sides. `carry_two`: the mean off both lines has the same values at a common wall. `moveLevel`: the two together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal IGBlueprint.Lib.N79_1RulMov IGBlueprint.Lib.N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Law (off bg line off_le)
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem half_mono clear)
open IGBlueprint.Lib.N79_1Rul.Ray (Rim Splits notMem_off)
open IGBlueprint.Lib.N79_1Rul.Lau (Neat carry_pull collar_ring mean_harm)
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_meas ringW_sub ring_map ring_green)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulSty (Strand strand_of)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {n : ℕ}

/-- The moving line is a stopped line in the sense of `Strand`. -/
theorem strand_mover (hI : I.marked) (hn : 1 / ((n : ℝ) + 1) < I.modulus) {h : Fld I.window} {L : Curve} (hL : Reach p I second n h L) :
    Strand p I h second L := by
  obtain ⟨h1, h2, h3⟩ := hL
  refine ⟨h1, _, sub_pos.2 hn, strand_of hI.2.2.2.1 h1 (sub_pos.2 hn) h2 ((N79_1Cross.firstTime_eq_one L _).2 fun t ht ⟨z, hz, e⟩ => ?_)⟩
  by_contra h4
  have h5 := h3 t ⟨ht.1, lt_of_le_of_ne ht.2 h4⟩
  rw [← e] at h5
  exact h5.ne hz

/-- **A mean off the stopped line, recorded with the line.** -/
theorem stop_mean (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p)
    (second : Bool) (i : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) : AEMeasurable (stopAt p I second n i) (I.gaussian p) ∧
      ∃ N : Fld I.window → Fld I.window, AEMeasurable N (I.gaussian p) ∧ SplitMean (bg p I) (I.gaussian p)
        (readSigma (I.gaussian p) fun h => (stopAt p I second n i h, N h)) (fun h => h) (fun h => off I (stopAt p I second n i h)) N := by
  have hS : AEMeasurable (stopAt p I second n i) (I.gaussian p) :=
    (N37_3.measurable_through (isClosed_ball i)).comp_aemeasurable (moverStep p hp hL I hI hs hm second n hn)
  refine ⟨hS, mean_of_same hp hI hS (V := off I) (Loc.measurable_offWindow hI) (off_le I) (runs_ae hp hL hI hs second hn) fun {K} hK hKU {x y} hx hy e hw => ?_⟩
  refine stop_same hI hK hKU hx hy e i fun v hv => ?_
  rintro ⟨z, hz, e'⟩
  exact (interior_subset (s := pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' (stopAt p I second n i x).trace)) (hw hz)).2 ⟨v, hv, e'.symm⟩

/-- **The heights of the mean off the stopped line.** -/
theorem stop_limit (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (second : Bool) (i : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) {N : Fld I.window → Fld I.window}
    (hCm : AEMeasurable (stopAt p I second n i) (I.gaussian p)) (hNm : AEMeasurable N (I.gaussian p))
    (hsp : SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) fun h => (stopAt p I second n i h, N h)) (fun h => h)
      (fun h => off I (stopAt p I second n i h)) N) :
    ∀ᵐ h ∂I.gaussian p, ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
      Shore (mover p I second n h) (clear I (stopAt p I second n i h)) e (stopPlace p I second n i h) r f → Fit I (mover p I second n h) e r f T a →
        Tendsto (fun w => Rai.turned p I (hvalue (N h)) (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p second e)) := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  set Q : Fld I.window → Curve := stopAt p I second n i with hQ
  have hZ := hCm.prodMk hNm
  set Z := hZ.mk _ with hZd
  have hZm : Measurable Z := hZ.measurable_mk
  have hs' : SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) Z) (fun h => h) (fun h => off I (Q h)) N := by
    rw [hZd, ← N42_1Fin.readSigma_congr hZ.ae_eq_mk]; exact hsp
  have hlaw := Rsd.cond_label (N79_1PosSta.greenian_window hI).2 hZm aemeasurable_id (fun h => off_le I (Q h)) hs'
  have hgv := N22_1Fin.given_condDistrib (P := I.gaussian p) hZm.aemeasurable (aemeasurable_id (μ := I.gaussian p))
  have hid : (I.gaussian p).map id = I.gaussian p := Measure.map_id
  -- the stopped line is known
  have hcst := Rsd.cond_const (P := I.gaussian p) (h := id) hZm aemeasurable_id measurable_fst hCm.measurable_mk (by
    filter_upwards [hCm.ae_eq_mk, hZ.ae_eq_mk] with h h1 h2
    show hCm.mk Q h = (Z h).1
    rw [← h1, hZd, ← h2])
  have hcst' := ae_of_ae_map hZm.aemeasurable (Edg.given_ae hgv (T := fun h => Q h = hCm.mk Q h) (by rw [hid]; exact hCm.ae_eq_mk))
  -- the good fields
  let G : Fld I.window → Prop := fun h => Reach p I second n h (mover p I second n h) ∧ ∀ A : Curve, Strand p I h second A →
    ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Shore A (bare I A) e 1 r f → Fit I A e r f T a → Seen p I h r f a (Rai.level p second e)
  have hG : ∀ᵐ h ∂I.gaussian p, G h := by
    filter_upwards [runs_ae hp hL hI hs second hn, ae_seen hp hL hI hs hm second] with h h1 h2 using ⟨h1.1, h2⟩
  have hw' := ae_of_ae_map hZm.aemeasurable (Edg.given_ae hgv (T := G) (by rw [hid]; exact hG))
  -- the weight
  obtain ⟨w, hw, hw1, hw2⟩ := Gro.exists_weight (Gro.ring_green hI) ((ringW_sub I).trans ball_subset_closedBall)
  have hr := ring_meas p hI
  have h1 : ∫⁻ h, w (ringField p I (id h)) ∂I.gaussian p < ⊤ := by
    show ∫⁻ h, w (ringField p I h) ∂I.gaussian p < ⊤
    rw [← lintegral_map hw hr, Gro.ring_law p hI]
    exact hw1
  filter_upwards [hlaw, hcst, hcst', hw', hG, hZ.ae_eq_mk, ae_of_ae_map hZm.aemeasurable (Gro.given_fin hgv (hw.comp hr) h1)] with h a1 a2 a3 a4 a5 a6 a7
  obtain ⟨b1, b2⟩ := a1
  have hQZ : (Z h).1 = Q h := by rw [hZd, ← a6]
  have hκ := a7.1
  intro e r f T a b F
  obtain ⟨M, -, g⟩ := (strand_mover hI hn a5.1).2
  set L := mover p I second n h with hLd
  have hσ : L.firstTime (ball i) ∈ Ioc (0 : ℝ) 1 := by
    obtain ⟨s, hs, -⟩ := b.2.2.2.2.2.1 0 ⟨by linarith [b.1], b.1.le⟩
    exact ⟨hs.1.trans hs.2, (first_mem L _).2⟩
  have hrim : Rim I (Q h) e 0 1 r f := stop_rim hσ rfl subset_rfl b
  refine limit_of_fibre hI b1 ?_ b2 hrim (fit_lift b.2.2.2.1 b.2.2.1 F) (Eventually.frequently ?_)
  · exact hw2 _ ((Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hκ) (by rw [lintegral_map hw hr]; exact a7.2) _ _ (Egz.ringOf_le I _)
      (Egz.ringOf_adm I _) (Egz.rest_harm hI (off_le I _) b1) (Egz.ring_part hI (off_le I _) b1 b2)
  · filter_upwards [a2, a3, a4] with k k1 k2 k3
    have e2 : Q h = Q k := by rw [k2, k1, hQZ]
    have hS := strand_mover hI hn k3.1
    obtain ⟨M', -, g'⟩ := hS.2
    set L' := mover p I second n k with hLd'
    have e3 : Q h = L'.part 0 (L'.firstTime (ball i)) := e2
    have hσ' : L'.firstTime (ball i) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne (first_mem L' _).1 fun e0 => ?_, (first_mem L' _).2⟩
      -- the piece is not constant
      have h2 : ∀ x ∈ Icc (0 : ℝ) 1, (Q h).run x = L'.run 0 := fun x hx => by
        rw [e3, ← e0, N48_3Fin.part_run L' ⟨le_rfl, zero_le_one⟩ hx, zero_mul]
      have z1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h3 : L.run (L.firstTime (ball i) * 0) = L.run (L.firstTime (ball i) * (1 / 2)) := by
        rw [← part_val (C := Q h) hσ rfl z0, ← part_val (C := Q h) hσ rfl z1, h2 _ z0, h2 _ z1]
      have h4 := line_inj g (by rw [mul_zero]; exact z0) ⟨mul_nonneg hσ.1.le z1.1, by linarith [hσ.1, hσ.2]⟩ (congrArg value h3)
      linarith [hσ.1]
    obtain ⟨r', hr', s1, s2⟩ := stop_shore hI g g' hσ hσ' rfl e3 hrim F
    exact (k3.2 L' hS e r' f T a s1 s2).large hr'.2

/-- **Two means at a common wall**: off both lines, and off a second window. `Lau.carry_strip` for the two lines. -/
theorem carry_two (hI : I.marked) (hP : IsProbabilityMeasure (I.gaussian p)) {i : ℕ} {E : Set (Curve × Curve)} {M : Fld I.window → Fld I.window}
    (hM : PairMean p I second n i E M) {B : Fld I.window → Window} {N : Fld I.window → Fld I.window} (hB : ∀ᵐ h ∂I.gaussian p, B h ≤ I.window)
    (hN : Splits (bg p I) (I.gaussian p) (fun h => h) B N) :
    ∀ᵐ h ∂I.gaussian p, (line p I second h, stopAt p I second n i h) ∈ E → line p I second h ∈ Law.lands I second →
      ∀ (r : ℝ) (f : ℂ → ℂ), Neat r f → N79_1Rul.Lau.Wall I (offTwo I (line p I second h) (stopAt p I second n i h)) r f → N79_1Rul.Lau.Wall I (B h) r f →
        Tendsto (fun w => hvalue (M h) (look I (f w)) - hvalue (N h) (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have g1 := N21_3.readSigma_le (I.gaussian p) (fun h => (seenTwo I second E (line p I second h) (stopAt p I second n i h), (bg p I).gauge.pin (M h)))
  have h0 : AEMeasurable (fun h : Fld I.window => h) (I.gaussian p) := aemeasurable_id
  obtain ⟨G₂, g2, s2⟩ := hN
  have key := @carry_pull (Fld I.window) _ G₂ (LQGMetric.DistOn.measurableSpace I.window) (I.gaussian p) I.window (ringW I) (localCoord I.map) _ _ _ _ _ _ _ hP
    g1 g2 h0 (ring_map hI) (mean_harm p hI) (ring_green hI).2 (Eventually.of_forall fun h => seenTwo_le E _ _) hB hM s2
  clear s2 g2 G₂
  filter_upwards [key] with h k1 hE hl r f hn w1 w2
  have h5 : seenTwo I second E (line p I second h) (stopAt p I second n i h) = offTwo I (line p I second h) (stopAt p I second n i h) := ite_eq_left ⟨hE, hl⟩
  rw [← h5] at w1
  exact k1 r _ (collar_ring hI hn w1) (collar_ring hI hn w2)

/-- **Part 1 of `ValueStep`: the heights on the moving line.** -/
theorem moveLevel : MoveLevel := by
  intro p hp hL I hI hs hm second n i hn E M _ hM
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  obtain ⟨hCm, N, hNm, hsp⟩ := stop_mean hp hL hI hs hm second i hn
  filter_upwards [stop_limit hp hL hI hs hm second i hn hCm hNm hsp,
    carry_two hI hP hM (Eventually.of_forall fun h => off_le I _) ⟨_, N21_3.readSigma_le _ _, hsp⟩] with h h1 h2 hE hl hR e r f T a b F
  set C := stopAt p I second n i h with hC
  set A := line p I second h
  have hsub : points (offTwo I A C) ⊆ points (off I C) := ((sub_offTwo (offTwo I A C).isOpen A C).1 subset_rfl).2
  have hcl : clearTwo I A C ⊆ clear I C := fun w hw => ⟨hw.1, hsub hw.2⟩
  have b' : Shore (mover p I second n h) (clear I C) e (stopPlace p I second n i h) r f :=
    ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun z hz => hcl (b.2.2.2.2.1 hz), b.2.2.2.2.2.1, b.2.2.2.2.2.2⟩
  have L1 := h1 e r f T a b' F
  have hσ : stopPlace p I second n i h ∈ Ioc (0 : ℝ) 1 := by
    obtain ⟨s, hs, -⟩ := b.2.2.2.2.2.1 0 ⟨by linarith [b.1], b.1.le⟩
    exact ⟨hs.1.trans hs.2, (first_mem _ _).2⟩
  have hrim : Rim I C e 0 1 r f := stop_rim hσ rfl subset_rfl b'
  -- a small half disc
  obtain ⟨hr0, hfc, hfi, hfd, hfm, -, -⟩ := id b
  have h00 : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem hr0 ⟨by linarith, hr0.le⟩
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.1 (hfc _ h00) 1 one_pos
  obtain ⟨r', hr'⟩ : ∃ r', r' = min r (η / 2) := ⟨_, rfl⟩
  have hr1 : 0 < r' := by rw [hr']; exact lt_min hr0 (by linarith)
  have hle : r' ≤ r := by rw [hr']; exact min_le_left _ _
  have hI' : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hle
  have hcl' : closure (halfDisk r') ⊆ closure (halfDisk r) := closure_mono (half_mono hle)
  have him : ∀ z ∈ closure (halfDisk r'), |(f z).im - (f ((0 : ℝ) : ℂ)).im| < 1 := fun z hz => by
    have h3 := hball (hcl' hz) (by
      rw [Complex.ofReal_zero, dist_zero_right]
      have h4 := (N27_6Fin.clHalf_sub hz).2
      have h5 : r' ≤ η / 2 := by rw [hr']; exact min_le_right _ _
      linarith)
    rw [dist_eq_norm] at h3
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h3
  have hneat : Neat r' f := ⟨hr1, hfc.mono hcl', hfi.mono hcl', hfd.mono (half_mono hle), fun x hx y hy => by
    have h3 := abs_lt.1 (him x hx); have h4 := abs_lt.1 (him y hy)
    have h5 := Real.pi_gt_three
    rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]⟩
  have hout : ∀ x ∈ Icc (-r') r', f (x : ℝ) ∈ I.openStrip → look I (f (x : ℝ)) ∉ points (off I C) := fun x hx h3 => by
    obtain ⟨t, ht, e1⟩ := hrim.2.2.2.2.2.1 x (hI' hx)
    rw [e1] at h3 ⊢
    exact notMem_off hI (Ioo_subset_Icc_self ht) h3
  have L2 := h2 hE hl r' f hneat ⟨fun z hz => hfm (half_mono hle hz), fun x hx h3 h4 => hout x hx h3 (hsub h4)⟩
    ⟨fun z hz => hcl (hfm (half_mono hle hz)), hout⟩
  have L3 := L1.add L2
  rw [add_zero] at L3
  refine L3.congr fun w => ?_
  unfold Rai.turned; ring

end IGBlueprint.Lib.N79_1RulPstMvl
