import IGBlueprint.Lib.N14_1FinTrcCorAsm
import IGBlueprint.Lib.N14_1FinTrcCorSli

/-!
# Node 11.4 for models without returns: the corridors, `corridors : Corridors`

The model and its box in the logarithmic coordinate are a `Path0` and a `PBox`; `plane_corr` gives the arc, compactness gives the margin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N14_1FinTrcBox

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The logarithmic coordinate. -/
def lg (p : Sph) : ℂ := Complex.log (value p)

theorem lg_log {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ Real.pi) : lg (logPoint ζ) = ζ :=
  Complex.log_exp (by linarith [Real.pi_pos]) h1

theorem log_cont : ContinuousOn Complex.log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => by
  by_cases h : z ∈ Complex.slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff] at h
    push Not at h
    have h1 : z.re < 0 := lt_of_le_of_ne h.1 fun e => hz.2 (Complex.ext e h.2)
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero h1 h.2).mono fun w hw => hw.1

theorem half_pt {p : Sph} (hp : p ∈ half) : ∃ z : ℂ, 0 < z.im ∧ p = pt z := by
  obtain ⟨z, hz, rfl⟩ := hp; exact ⟨z, hz, rfl⟩

theorem half_lg {p : Sph} (hp : p ∈ half) : logPoint (lg p) = p ∧ 0 < (lg p).im ∧ (lg p).im < Real.pi := by
  obtain ⟨z, hz, rfl⟩ := half_pt hp
  have h0 : z ≠ 0 := by rintro rfl; exact lt_irrefl _ hz
  have e : lg (pt z) = Complex.log z := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; unfold logPoint; rw [Complex.exp_log h0]
  · rw [e, Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · rw [e, Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem lg_cont {f : ℂ → Sph} {S : Set ℂ} (hf : ContinuousOn f S) (h : ∀ z ∈ S, f z ∈ half) : ContinuousOn (fun z => lg (f z)) S := by
  have h1 : ContinuousOn (fun z => value (f z)) S := fun z hz => by
    obtain ⟨w, -, e⟩ := half_pt (h z hz)
    have h2 : ContinuousAt value (f z) := by
      rw [e]
      exact (OnePoint.continuousAt_coe).2 (by
        show ContinuousAt (fun w : ℂ => value (pt w)) _
        exact continuousAt_id)
    exact h2.comp_continuousWithinAt (hf z hz)
  refine log_cont.comp h1 fun z hz => ?_
  obtain ⟨w, hw, e⟩ := half_pt (h z hz)
  show 0 ≤ (value (f z)).im ∧ value (f z) ≠ 0
  rw [e]
  exact ⟨hw.le, by rintro (h0 : w = 0); rw [h0] at hw; exact lt_irrefl _ hw⟩

variable {a θ : ℝ} {γ Γ : Curve} {G : EndBox}

/-- **The model and its box in the logarithmic coordinate.** -/
theorem in_plane (ha : 0 < a) (hA : Arm (4 * a) (2 * θ) Γ) (hu : noReturn (15 * a / 16) (a / 16) Γ)
    (hd : noReturn (-(15 * a / 16)) (a / 16) Γ) (hf : Fits a θ G Γ) :
    ∃ τ₁ τ₂ : ℝ, Path0 (fun s => lg (Γ.run s)) a τ₁ τ₂ ∧ PBox (fun z => lg (G.F z)) (fun s => lg (Γ.run s)) a τ₁ τ₂ := by
  obtain ⟨u, v, q, hu0, huv, hv1, hm, hqc, qu, qv, hq, ho⟩ := axis_coord hf hA.simple
  have hsub : Icc u v ⊆ I := fun r hr => ⟨hu0.trans hr.1, hr.2.trans hv1⟩
  have ex : ∀ c ∈ Icc (-4 : ℝ) 5, ∃ r ∈ Icc u v, q r = c := fun c hc =>
    intermediate_value_Icc huv.le hqc (by rwa [qu, qv])
  obtain ⟨τ₁, j1, f1⟩ := ex (-(15 / 4)) (by norm_num)
  obtain ⟨τ₂, j2, f2⟩ := ex (19 / 4) (by norm_num)
  have l12 : τ₁ < τ₂ := (hm.lt_iff_lt j1 j2).1 (by rw [f1, f2]; norm_num)
  have hr : ∀ s ∈ I, logPoint (lg (Γ.run s)) = Γ.run s ∧ (lg (Γ.run s)).im ∈ Icc 0 Real.pi := fun s hs => by
    obtain ⟨ζ, i0, i1, -, e⟩ := hA.mem hs
    rw [e, lg_log i0 i1]; exact ⟨rfl, i0, i1⟩
  have hG : ∀ z ∈ EndBox.frame, G.F z ∈ half := fun z hz => hf.valid.2.2 ⟨z, hz, rfl⟩
  have lev : ∀ z ∈ EndBox.frame, |(lg (G.F z)).re| ≤ a / 4 := fun z hz =>
    band_log.1 (by rw [(half_lg (hG z hz)).1]; exact hf.low ⟨z, hz, rfl⟩)
  have q12 : ∀ s ∈ Icc τ₁ τ₂, s ∈ Icc u v ∧ q s ∈ Icc (-(15 / 4) : ℝ) (19 / 4) := fun s hs => by
    have h1 : s ∈ Icc u v := ⟨j1.1.trans hs.1, hs.2.trans j2.2⟩
    exact ⟨h1, f1 ▸ hm.monotoneOn j1 h1 hs.1, f2 ▸ hm.monotoneOn h1 j2 hs.2⟩
  have hh : ∀ (h : ℝ) (s : ℝ), s ∈ I → (high h (Γ.run s) ↔ h < (lg (Γ.run s)).re) := fun h s hs => by
    rw [← N14_1FinOvl.high_log, (hr s hs).1]
  have hl : ∀ (h : ℝ) (s : ℝ), s ∈ I → (low h (Γ.run s) ↔ (lg (Γ.run s)).re < h) := fun h s hs => by
    rw [← N14_1FinOvl.low_log, (hr s hs).1]
  refine ⟨τ₁, τ₂, ⟨ha, ?_, ?_, fun s hs => (hr s hs).2, ?_, ?_, ?_, ?_, (hsub j1).1, l12, (hsub j2).2, ?_⟩,
    ⟨lg_cont (hf.valid.1.mono ins_sub) fun z hz => hG z (ins_sub hz), ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine log_cont.comp hA.at_cont fun s hs => ?_
    obtain ⟨ζ, i0, i1, -, e⟩ := hA.mem hs
    rw [show value (Γ.run s) = Complex.exp ζ from at_of e]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi i0 i1)
  · intro s hs t ht e
    exact hA.simple hs ht (by rw [← (hr s hs).1, ← (hr t ht).1]; exact congrArg logPoint e)
  · obtain ⟨ζ, i0, i1, e, e'⟩ := hA.start
    show (lg Γ.start).re ≤ _
    rw [e', lg_log i0 i1, e]; linarith
  · obtain ⟨ζ, i0, i1, e, e'⟩ := hA.finish
    show _ ≤ (lg Γ.finish).re
    rw [e', lg_log i0 i1, e]; linarith
  · intro s t hs hst ht h
    have h1 := hu s t hs hst ht ((hh _ s ⟨hs, hst.le.trans ht⟩).2 (by linarith))
    rw [hl _ t ⟨hs.trans hst.le, ht⟩, not_lt] at h1
    show _ ≤ (lg (Γ.run t)).re; linarith
  · intro s t hs hst ht h
    have h1 := hd s t hs hst ht ((hh _ s ⟨hs, hst.le.trans ht⟩).2 (by linarith))
    rw [hl _ t ⟨hs.trans hst.le, ht⟩, not_lt] at h1
    show _ ≤ (lg (Γ.run t)).re; linarith
  · intro s hs
    obtain ⟨h1, -⟩ := q12 s hs
    show |(lg (Γ.run s)).re| < _
    rw [(hq s h1).2]; linarith [lev _ (ofReal_frame (hq s h1).1)]
  · intro z hz w hw e
    exact hf.valid.2.1 (ins_sub hz) (ins_sub hw) (by
      rw [← (half_lg (hG z (ins_sub hz))).1, ← (half_lg (hG w (ins_sub hw))).1]; exact congrArg logPoint e)
  · intro z hz
    show |(lg (G.F z)).re| < _
    linarith [lev z (ins_sub (rct_ins hz))]
  · intro s hs z hz e
    have hz' := ins_sub (rct_ins hz)
    have e1 : G.F z = Γ.run s := by rw [← (half_lg (hG z hz')).1, ← (hr s hs).1]; exact congrArg logPoint e
    have h1 : s ∈ Icc u v := by
      by_contra hn; exact ho s hs hn ⟨z, hz', e1⟩
    have h2 : z = (q s : ℂ) := hf.valid.2.1 hz' (ofReal_frame (hq s h1).1) (by rw [e1]; exact (hq s h1).2)
    have h3 : z.re = q s := by rw [h2]; exact Complex.ofReal_re _
    refine ⟨by rw [h2]; exact Complex.ofReal_im _, ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
    · exact (hm.le_iff_le j1 h1).1 (by rw [f1, ← h3]; exact hz.1.1)
    · exact (hm.le_iff_le h1 j2).1 (by rw [f2, ← h3]; exact hz.1.2)
    · exact hm.injOn h1 j1 (by rw [f1, ← h3, h])
    · exact hm.injOn h1 j2 (by rw [f2, ← h3, h])
  · intro s hs
    obtain ⟨h1, h2⟩ := q12 s hs
    exact ⟨(q s : ℂ), ⟨by rw [Complex.ofReal_re]; exact h2, by rw [Complex.ofReal_im, abs_zero]; norm_num⟩, Complex.ofReal_im _,
      congrArg lg (hq s h1).2.symm⟩
  · intro z hz h0
    obtain ⟨s, hs, e⟩ := ex z.re ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    refine ⟨s, hsub hs, congrArg lg ?_⟩
    rw [(hq s hs).2, e]; congr 1; exact Complex.ext rfl (by simp [h0])

/-- **The corridors.** -/
theorem corridors : Corridors := fun a θ ha hθ hθ' e γ hγ G hf => by
  have ha0 : 0 < a := by linarith
  have hA := arm_turn hγ.toModel e
  have hu := turn_up hγ e
  have hd := turn_down hγ e
  set Γ := turn e γ
  obtain ⟨τ₁, τ₂, h, P⟩ := in_plane ha0 hA hu hd hf
  have hG : ∀ z ∈ EndBox.frame, G.F z ∈ half := fun z hz => hf.valid.2.2 ⟨z, hz, rfl⟩
  have hr : ∀ s ∈ I, logPoint (lg (Γ.run s)) = Γ.run s ∧ (lg (Γ.run s)).im ∈ Icc 0 Real.pi := fun s hs => by
    obtain ⟨ζ, i0, i1, -, e⟩ := hA.mem hs
    rw [e, lg_log i0 i1]; exact ⟨rfl, i0, i1⟩
  have hπ := Real.pi_pos
  obtain ⟨ε, hε, H⟩ := plane_corr h P hθ (by linarith) (fun z hz => by
    rintro ⟨s, hs, rfl⟩
    refine hA.clear _ (hr s hs).2.1 (le_trans hz (by linarith)) ?_
    rw [(hr s hs).1]; exact ⟨s, hs, rfl⟩) fun z hz => by
      have hz' := ins_sub (rct_ins hz)
      obtain ⟨h1, h2, h3⟩ := half_lg (hG z hz')
      refine ⟨not_le.1 fun h4 => hf.off _ h2.le h4 ?_, h3⟩
      rw [h1]; exact ⟨z, hz', rfl⟩
  refine ⟨ε, hε, fun t ht ℓ hℓ => ?_⟩
  obtain ⟨β, bc, bi, b0, b1, bs, bl, br, bg, bo⟩ := H t ht ℓ hℓ
  have bim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (β s).im ∧ (β s).im ≤ Real.pi := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, b0]; exact ⟨hπ.le, le_rfl⟩
    rcases hs.2.eq_or_lt with h2 | h2
    · rw [h2, b1]; exact ⟨le_rfl, hπ.le⟩
    · exact ⟨(bs s ⟨h1, h2⟩).1.le, (bs s ⟨h1, h2⟩).2.le⟩
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have gR : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), (⟨t, ε * (3 - 6 * (4 * s - 2))⟩ : ℂ) ∈ Rct := fun s hs =>
    ⟨⟨by show _ ≤ t; linarith [ht.1], by show t ≤ _; linarith [ht.2]⟩, by
      show |ε * _| ≤ 3; rw [abs_mul, hεa, one_mul]; exact abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have gate : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), logPoint (β s) = G.F ⟨t, ε * (3 - 6 * (4 * s - 2))⟩ := fun s hs => by
    rw [bg s hs]; exact (half_lg (hG _ (ins_sub (rct_ins (gR s hs))))).1
  -- the parts outside the gate avoid the model and the core
  have core_inn : boxCore G ⊆ G.F '' Inn := image_mono fun z hz =>
    ⟨⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩, by linarith [hz.2.2]⟩
  have av : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo (1 / 2 : ℝ) (3 / 4) → logPoint (β s) ∉ Γ.trace ∪ boxCore G := by
    rintro s hs hn (⟨r, hr', e1⟩ | h2)
    · refine (bo s hs hn).1 ⟨r, hr', ?_⟩
      show lg (Γ.run r) = _
      rw [show Γ.run r = logPoint (β s) from e1, lg_log (bim s hs).1 (bim s hs).2]
    · obtain ⟨z, hz, e1⟩ := core_inn h2
      refine (bo s hs hn).2 ⟨z, hz, ?_⟩
      show lg (G.F z) = _
      rw [e1, lg_log (bim s hs).1 (bim s hs).2]
  have hcore : IsCompact (boxCore G) := by
    have e1 : {z ∈ EndBox.frame | z.re ∈ Icc (-(7 / 2) : ℝ) (9 / 2) ∧ |z.im| ≤ 2} = Icc (-(7 / 2) : ℝ) (9 / 2) ×ℂ Icc (-2 : ℝ) 2 := by
      ext z
      refine ⟨fun h => ⟨h.2.1, abs_le.1 h.2.2⟩, fun h => ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, abs_le.2 ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩, h.1, abs_le.2 h.2⟩⟩
    unfold boxCore
    rw [e1]
    refine (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hf.valid.1.mono ?_)
    rw [← e1]; exact fun z hz => hz.1
  have hTc : IsClosed (Γ.trace ∪ boxCore G) := by
    rw [trace_run]
    exact (isCompact_Icc.image (N17_2Window.continuous_run Γ)).isClosed.union hcore.isClosed
  let O : Set ℂ := {z ∈ ins | |z.re - t| < 1 / 2}
  have hO : IsOpen (G.F '' O) := by
    let O' : Set ℂ := {z | |z.re - t| < 1 / 2}
    have hO' : IsOpen O' := isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const
    have h1 : IsOpen ((fun z => lg (G.F z)) '' O) := open_image (ins_open.inter hO') (P.cont.mono inter_subset_left) (P.inj.mono inter_subset_left)
    have h2 : IsOpen ((fun z => value (G.F z)) '' O) := by
      have h3 : ContinuousOn (fun z => value (G.F z)) O := by
        have h4 : ContinuousOn (fun z => Complex.exp (lg (G.F z))) O := Complex.continuous_exp.comp_continuousOn (P.cont.mono inter_subset_left)
        exact h4.congr fun z hz => (congrArg value (half_lg (hG z (ins_sub hz.1))).1).symm
      refine open_image (ins_open.inter hO') h3 fun z hz w hw e1 => P.inj hz.1 hw.1 ?_
      exact congrArg Complex.log e1
    have e2 : G.F '' O = pt '' ((fun z => value (G.F z)) '' O) := by
      rw [image_image]
      refine image_congr fun z hz => ?_
      obtain ⟨w, -, e1⟩ := half_pt (hG z (ins_sub hz.1))
      rw [e1]; rfl
    rw [e2]; exact OnePoint.isOpen_image_coe.2 h2
  -- the margins
  have bc' : ContinuousOn (fun s => logPoint (β s)) (Icc 0 1) := continuous_logPoint.comp_continuousOn bc
  have K1 : IsCompact ((fun s => logPoint (β s)) '' (Icc 0 1 \ Ioo (1 / 2 : ℝ) (3 / 4))) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (bc'.mono sdiff_subset)
  obtain ⟨ρ₁, r1, g1⟩ := gap K1 hTc (disjoint_left.2 (by rintro _ ⟨s, hs, rfl⟩; exact av s hs.1 hs.2))
  obtain ⟨ρ₂, r2, g2⟩ := gap (isCompact_Icc.image_of_continuousOn bc') (hTc.sdiff hO) (disjoint_left.2 (by
    rintro _ ⟨s, hs, rfl⟩ ⟨h1, h2⟩
    by_cases hn : s ∈ Ioo (1 / 2 : ℝ) (3 / 4)
    · refine h2 ⟨_, ⟨rct_ins (gR s (Ioo_subset_Icc_self hn)), ?_⟩, (gate s (Ioo_subset_Icc_self hn)).symm⟩
      show |t - t| < 1 / 2; rw [sub_self, abs_zero]; norm_num
    · exact av s hs hn h1))
  refine ⟨min ρ₁ ρ₂, β, lt_min r1 r2, bc, bi, b0, b1, bs, bl, br, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, fun s hs => ?_, fun s hs p hp hc => ?_⟩
  · rw [gate s hs]; congr 3; ring
  · by_contra hn
    have hn : sdist p (logPoint (β s)) < min ρ₁ ρ₂ := not_le.1 hn
    rw [CurveBorel.sdist_comm] at hn
    have hd := (CurveBorel.dist_le_sdist _ _).trans_lt hn
    rcases hc with hc | hc
    · exact g1 _ ⟨s, ⟨hs, hc⟩, rfl⟩ p (hd.trans_le (min_le_left _ _)) hp
    · refine g2 _ ⟨s, hs, rfl⟩ p (hd.trans_le (min_le_right _ _)) ⟨hp, fun h1 => hc ?_⟩
      obtain ⟨z, hz, e1⟩ := h1
      exact ⟨z, ⟨ins_sub hz.1, hz.2⟩, e1⟩

end IGBlueprint.Lib.N14_1FinTrcCor
