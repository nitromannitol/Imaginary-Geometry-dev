import IGBlueprint.Lib.N72_4FinChwLin

/-!
# Node 72.4, part 3 (the chord world): the exit corner of a pocket, preparations

* `pw_cum'`: the word of a left pocket of the chord, read near the exit, has the sums of the fixed word `wor .left k (fh k h)`.
* `far_prob`: the path of a flank word stays away from the end of its base until it escapes, with probability near one.
* `exists_exit`: base points near the exit, in a prescribed coset of the rationals, with a large coordinate; `sca_real`: the reading in the scaled coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor Bnd exists_sca)

variable {k m h : ℝ} {q p : Pocket} {c : Curve}

/-- The word of the chord with its seeds. -/
def fwc (k m h : ℝ) : Word := (N7_1H.stepsOf k (cw m h)).word k 0 0

theorem fwc_heights (hk : 0 < k) (hm : 0 ≤ m) : (fwc k m h).heights k = (cw m h).heights k :=
  N14_1.heights_eq_of_cum (N5_2.word_ordered _ _ _ _) (cw_ordered hm) fun s r _ => (N7_1N.norm_word hk (cw_ordered hm)).2.1 s r

theorem fwc_legal (hk : 0 < k) (hm : 0 ≤ m) (h1 : -2 < h) : (fwc k m h).legal := N7_1All.legal_fw hk (cw_legal hm h1)

theorem fwc_paired (hk : 0 < k) (hm : 0 ≤ m) : paired k (fwc k m h) = paired k (cw m h) := N11_1FinWord.paired_norm hk (cw_ordered hm)

theorem neg_ray {x : ℝ} (hs : q.side = .left) (hx : x < 0) : x ∈ q.side.ray := by rw [hs]; show 0 < (-1:ℝ) * x; linarith

theorem pw_neg (hk : 0 < k) (hm : 0 ≤ m) (hq : q.ofChord c) (hs : q.side = .left) {x : ℝ} (hx : x < 0) :
    (pst hq (fwc k m h) k).value x = (cw m h).heights k (q.atReal x) :=
  (ite_eq_left (neg_ray hs hx)).trans (congrFun (fwc_heights hk hm) _)

/-- **The word of a left pocket, read near the exit, is the fixed word.** -/
theorem pw_cum' (hk : 0 < k) (hm : 0 ≤ m) (hq : q.ofChord c) (hs : q.side = .left) {η : ℝ} (hη : 0 ≤ η) (h1 : ∀ x < -η, q.atReal x < -m)
    (h2 : ∀ x, -η < x → x < 0 → -m < q.atReal x) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (pword hq (fwc k m h) k (1 + η)).cum s r = (wor .left k (fh k h)).cum s r := by
  have hl := N9_5Fin.lam_pos hk
  have e1 := cum_out hk (pst_valid hq (fwc k m h) k) (q.side.sign * (1 + η)) 0 s hr
  have e2 := cum_out hk (fla_valid (k := k) (fh k h)) (Side.left.sign * 1) 0 s hr
  have far : ∀ x < -η, (pst hq (fwc k m h) k).value x = fh k h := fun x hx => by
    rw [pw_neg hk hm hq hs (by linarith), cw_far hm (h1 x hx)]
  have mid : ∀ x > -η, (pst hq (fwc k m h) k).value x = -lam k := fun x hx => by
    rcases lt_or_ge x 0 with h0 | h0
    · rw [pw_neg hk hm hq hs h0, cw_mid (h2 x hx h0).le (atReal_neg hq hs h0)]
    · exact pv_pos hq hs h0
  have key : outL (pst hq (fwc k m h) k).value s (s.sign * r + q.side.sign * (1 + η)) =
      outL (fla .left (fh k h) (lam k)).value s (s.sign * r + Side.left.sign * 1) := by
    rw [hs]
    show outL _ s (s.sign * r + (-1) * (1 + η)) = outL _ s (s.sign * r + (-1) * 1)
    set x := s.sign * r + (-1) * 1 with hx
    have hxe : s.sign * r + (-1) * (1 + η) = x - η := by rw [hx]; ring
    rw [hxe]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [outL_near s (eventually_of_mem (Iio_mem_nhds (show x - η < -η by linarith)) fun z hz => far z hz),
        outL_near s (eventually_of_mem (Iio_mem_nhds h) fun z hz => fla_neg hz)]
    · rw [h, zero_sub]
      cases s
      · rw [outL_l (eventually_of_mem self_mem_nhdsWithin fun z hz => far z hz), outL_l (eventually_of_mem self_mem_nhdsWithin fun z hz => fla_neg hz)]
      · rw [outL_r (eventually_of_mem self_mem_nhdsWithin fun z hz => mid z hz), outL_r (eventually_of_mem self_mem_nhdsWithin fun z hz => fla_pos (le_of_lt hz))]
    · rw [outL_near s (eventually_of_mem (Ioi_mem_nhds (show -η < x - η by linarith)) fun z hz => mid z hz),
        outL_near s (eventually_of_mem (Ioi_mem_nhds h) fun z hz => fla_pos (le_of_lt hz))]
  have h3 : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
  have h4 := mul_left_cancel₀ h3 (e1.trans ((congrArg (· + 0 * chi k) key).trans e2.symm))
  exact add_left_cancel h4

/-! ### Away from the end of the base -/

theorem far_mono {s : Side} {η η' : ℝ} (hη : η ≤ η') {e : Curve} (H : Far s η' e) : Far s η e := by
  obtain ⟨h1, t, h2, h3⟩ := H
  exact ⟨h1, t, h2, fun r hr => compl_subset_compl.2 (image_mono (ball_subset_ball hη)) (h3 r hr)⟩

theorem far_exists {s : Side} {e : Curve} (H : Esc s 1 e) : ∃ n : ℕ, Far s (1 / ((n:ℝ) + 1)) e := by
  obtain ⟨t, ⟨x, hx, hxe⟩, hb⟩ := id H
  have ht : e.rep t ∈ flk s 1 := by rw [hxe]; exact realPt_mem_flk.2 hx.le
  have hK : IsClosed (e.rep '' Iic t) := (isClosed_Iic.isCompact.image e.rep.continuous).isClosed
  have hn : pt ((s.sign : ℝ) : ℂ) ∉ e.rep '' Iic t := by
    rintro ⟨r, hr, he⟩
    have hs : s.sign * s.sign = 1 := N5_2Fin.sign_sq' s
    rcases (show r ≤ t from hr).lt_or_eq with h1 | rfl
    · exact hb r h1 (by rw [he]; exact realPt_mem_flk.2 hs.ge)
    · have h2 : realPt x = realPt s.sign := hxe.symm.trans he
      have h3 : x = s.sign := by exact_mod_cast OnePoint.coe_injective h2
      rw [h3, hs] at hx; exact lt_irrefl _ hx
  obtain ⟨η, hη, hb'⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage OnePoint.continuous_coe) _ hn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨n, H, t, ht, fun r hr => ?_⟩
  rintro ⟨z, hz, he⟩
  exact hb' (ball_subset_ball hn.le hz) ⟨r, hr, he.symm⟩

/-- **The path stays away from the end of its base until it escapes**, with probability near one. -/
theorem far_prob (hk : flowing k) {s : Side} {w : Word} (hw : FlankWord s 1 w) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ∃ η > 0, δ < chordal k w {e | Far s η e} := by
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.ready.1
  have h1 := tendsto_measure_iUnion_atTop (μ := chordal k w) (s := fun n : ℕ => {e | Far s (1 / ((n:ℝ) + 1)) e})
    fun i j hij e he => far_mono (one_div_le_one_div_of_le (by positivity) (by have : (i:ℝ) ≤ j := by exact_mod_cast hij
                                                                               linarith)) he
  have h3 : (⋃ n : ℕ, {e | Far s (1 / ((n:ℝ) + 1)) e}) ∈ ae (chordal k w) := (ae_esc hk hw).mono fun e he => mem_iUnion.2 (far_exists he)
  have h2 : chordal k w (⋃ n : ℕ, {e | Far s (1 / ((n:ℝ) + 1)) e}) = 1 := by
    rw [measure_congr (eventuallyEqSet_univ.2 h3), measure_univ]
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds hδ)).exists
  exact ⟨_, by positivity, hn⟩

/-! ### The scaled coordinate -/

theorem sca_real (hp : p.ofChord c) (hs : p.side = .left) {b : ℝ} (hb : 0 < b) (hq : ∀ z ∈ closure half, q.chart z = p.chart (dilation b z))
    (hqc : q.ofChord c) (hqs : q.side = .left) {x : ℝ} (hx : x < 0) : q.atReal x = p.atReal (b * x) := by
  have h1 := (N5_2L.pocket_chart hqc).2.2.2.2 x (neg_ray hqs hx)
  have h2 := (N5_2L.pocket_chart hp).2.2.2.2 (b * x) (neg_ray hs (mul_neg_of_pos_of_neg hb hx))
  rw [hq _ (N9_8.realPt_mem_closure_half _)] at h1
  have h3 : dilation b (realPt x) = realPt (b * x) := by
    show dilation b (pt (x:ℂ)) = pt ((b * x : ℝ) : ℂ)
    rw [PocketExist.dilation_pt]; congr 1; push_cast; ring
  rw [h3, h2] at h1
  exact_mod_cast (OnePoint.coe_injective h1).symm

/-- The chart is near the exit far out. -/
theorem chart_far (hp : p.ofChord c) {F : Set Sph} (hF : F ∈ 𝓝 (c.run p.last)) : p.chart pole ∈ F ∧ ∃ R > 0, ∀ z : ℂ, pt z ∈ closure half → R ≤ ‖z‖ → p.chart (pt z) ∈ F := by
  obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
  have h0 : p.chart pole = c.run p.last := hp.2.2.2.2.1.1.2.2
  have hpc : pole ∈ closure half := N5_2Fin.ray_closure_half .right (N5_2Fin.pole_closure .right)
  refine ⟨h0 ▸ mem_of_mem_nhds hF, ?_⟩
  have h1 : p.chart ⁻¹' F ∈ 𝓝[closure half] pole := hcont pole hpc (by rw [h0]; exact hF)
  obtain ⟨O, hO, hOF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨O', hO', hOo, hOp⟩ := mem_nhds_iff.1 hO
  have hK : IsCompact ((pt ⁻¹' O')ᶜ : Set ℂ) := (OnePoint.isOpen_iff_of_mem hOp).1 hOo |>.2
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨max R 0 + 1, by positivity, fun z hz hzR => hOF ⟨hO' ?_, hz⟩⟩
  by_contra hn
  have := hR z hn
  linarith [le_max_left R 0]

/-- **The mark seen in the pocket, and base points near the exit.** -/
theorem exists_exit (hp : p.ofChord c) (hs : p.side = .left) {y₀ : ℝ} (he : c.run p.last = realPt y₀) (hy : y₀ < -m) (ζ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ ≥ 0, (∀ x < -a₀, p.atReal x < -m) ∧ (∀ x, -a₀ < x → x < 0 → -m < p.atReal x) ∧
      ∀ A : ℝ, ∃ a > A, a₀ < a ∧ ∃ r : ℚ, p.atReal (-a) = ζ + r ∧ ζ + r < y₀ + ε := by
  have hmo : StrictMonoOn p.atReal (Iio 0) := fun x hx y hy' hxy => atReal_mono hp (neg_ray hs hx) (neg_ray hs hy') hxy
  -- near the exit
  have hlim : ∀ y > y₀, ∃ R > 0, ∀ x ≤ -R, p.atReal x < y := by
    intro y hyy
    have hF : pt '' {z : ℂ | z.re < y} ∈ 𝓝 (c.run p.last) := by
      rw [he]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨_, hyy, rfl⟩
    obtain ⟨-, R, hR, h1⟩ := chart_far hp hF
    refine ⟨R, hR, fun x hx => ?_⟩
    have hx0 : x < 0 := by linarith
    obtain ⟨z, hz, hze⟩ := h1 (x:ℂ) (N9_8.realPt_mem_closure_half _) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0]; linarith)
    have h2 := (N5_2L.pocket_chart hp).2.2.2.2 x (neg_ray hs hx0)
    have h3 : z = ((p.atReal x : ℝ) : ℂ) := OnePoint.coe_injective (hze.trans h2)
    have h4 : z.re < y := hz
    rwa [h3, Complex.ofReal_re] at h4
  set A : Set ℝ := {a | 0 < a ∧ p.atReal (-a) < -m} with hA
  obtain ⟨R₀, hR₀, h0⟩ := hlim (-m) hy
  have hne : A.Nonempty := ⟨R₀, hR₀, h0 _ le_rfl⟩
  have hbd : BddBelow A := ⟨0, fun a ha => ha.1.le⟩
  have hup : ∀ x < -sInf A, p.atReal x < -m := fun x hx => by
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne (show sInf A < -x by linarith)
    exact (hmo (show x < 0 by linarith [ha.1]) (show -a < 0 by linarith [ha.1]) (by linarith)).trans ha.2
  have hlo : ∀ x, -sInf A < x → x < 0 → -m ≤ p.atReal x := fun x hx h0 => by
    by_contra hn
    have := csInf_le hbd (show -x ∈ A from ⟨by linarith, by rw [neg_neg]; exact not_le.1 hn⟩)
    linarith
  refine ⟨sInf A, le_csInf hne fun a ha => ha.1.le, hup, fun x hx h0 => ?_, fun B => ?_⟩
  · obtain ⟨x', hx1, hx2⟩ := exists_between hx
    exact (hlo x' hx1 (hx2.trans h0)).trans_lt (hmo (hx2.trans h0) h0 hx2)
  · obtain ⟨R, hR, h1⟩ := hlim (y₀ + ε) (by linarith)
    set M := max (max B R) (max (sInf A) 0) with hM
    have m1 : B ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have m2 : R ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have m3 : sInf A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have m4 : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hc : ContinuousOn (fun a : ℝ => p.atReal (-a) - ζ) (Ioi M) := by
      intro a ha
      obtain ⟨d, -, hd⟩ := atReal_deriv hp (neg_ray hs (show -a < 0 by linarith [mem_Ioi.1 ha]))
      have h2 : ContinuousAt (fun a : ℝ => -a) a := by fun_prop
      exact ((ContinuousAt.comp (g := p.atReal) hd.continuousAt h2).sub continuousAt_const).continuousWithinAt
    have ho := (isPreconnected_Ioi.image _ hc).ordConnected
    have hlt : p.atReal (-(M+2)) - ζ < p.atReal (-(M+1)) - ζ :=
      sub_lt_sub_right (hmo (show -(M+2) < 0 by linarith) (show -(M+1) < 0 by linarith) (by linarith)) _
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha, hae⟩ := ho.out (mem_image_of_mem _ (show M + 2 ∈ Ioi M by simp)) (mem_image_of_mem _ (show M + 1 ∈ Ioi M by simp)) ⟨hr1.le, hr2.le⟩
    have ha' : M < a := ha
    have h3 : p.atReal (-a) = ζ + r := by linarith [show p.atReal (-a) - ζ = r from hae]
    exact ⟨a, by linarith, by linarith, r, h3, h3 ▸ h1 _ (by linarith)⟩

end IGBlueprint.Lib.N72_4Fin.Mg
