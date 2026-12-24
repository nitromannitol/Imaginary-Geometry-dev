import IGBlueprint.Lib.N53_3FinNoi
import IGBlueprint.Lib.N53_3FinRea
import IGBlueprint.Lib.N66_1FinLim

/-!
# Node 53.3: `ArcStep` from the actual heights of the field

`res o p q T`: the field `T`, seen in the half-plane through the chart of the target, with the coordinate term and without the harmonic function of
the marks. `BankStep`: for the actual field it has the boundary value zero near all but finitely many real points. `arcStep_of`: `BankStep` gives
`ArcStep`, since the field minus its mean has no boundary values (`noise`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (cy cy_bij)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The field `T` in the half-plane, with the coordinate term and without the harmonic function of the marks. -/
def res (o : OuterView) (p q : Seed) (T : PlaneField) : HField :=
  pullAdd hWin (localCoord o.f ∘ cy) (fun w => -tw o p (cy w) + o.mean q (cy w)) T

/-- **The actual heights of the field at the two sides of the target.** -/
def BankStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView), IsView K G p z i o →
  ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∃ S : Set ℝ, S.Finite ∧ ∀ x : ℝ, x ∉ S → ∃ J : Set ℝ, IsOpen J ∧ x ∈ J ∧
    boundaryValue (res (o h) p (p.exteriorSeed K) ((lowVisits K G p z).realField i h)) J 0

theorem cy_eq (w : ℂ) : cy w = N26_2.cay w := by
  have h1 : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  show cis 0 * ((w - Complex.I) / (w - (starRingEnd ℂ) Complex.I)) = (w - Complex.I) / (w + Complex.I)
  rw [h1, sub_neg_eq_add]
  simp [cis]

variable {U : Window} {o : OuterView} {p q : Seed} {M T : PlaneField}

/-- The growth of the difference. -/
theorem diff_grow (h : normalizedDisk U o.time o.f) (hg : fieldGrowth U M) : ∃ C, ∀ z ∈ D, |diff o p q M z| ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨C, hC, h1⟩ := hg.2.2 _ _ h
  obtain ⟨C', hC', h2⟩ := tw_grow (p := p) h
  obtain ⟨C'', hC'', h3⟩ := mean_bdd (o := o) q
  refine ⟨C + C' + C'', fun z hz => ?_⟩
  have hl : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith [mem_ball_zero_iff.1 hz]) (by linarith [norm_nonneg z])
  have a1 := h1 z hz
  have a2 := h2 z hz
  have a3 := h3 z hz
  rw [abs_le] at a1 a2 a3 ⊢
  unfold diff
  constructor <;> nlinarith

/-- **The reading of the mean is the reading of the field minus the noise.** -/
theorem res_split (h : normalizedDisk U o.time o.f) (hM : HarmonicDist M (points U)) (φ : HTest) :
    res o p q T φ - noi o (T - M) φ = ∫ w, -diff o p q M (cy w) * φ w := by
  have hF := N46_3Fin.chart_conf h
  have hF' : IsConformalBijection (localCoord o.f) (points dWin) (points U) := by rw [N46_3Fin.dpts]; exact hF
  have h3 : ContinuousOn (fun w => -tw o p (cy w) + o.mean q (cy w)) (points hWin) := by
    have hm : MapsTo cy (points hWin) D := by rw [← N46_3Fin.dpts]; exact cy_bij.2.mapsTo
    exact ((tw_cont h).comp cy_bij.1.continuousOn hm).neg.add ((mean_cont q).comp cy_bij.1.continuousOn hm)
  have h1 := N30_4Fin.push_split (U := ⊤) (V := hWin) (A := U) le_top (hF'.1.comp cy_bij.1 cy_bij.2.mapsTo)
    (hF'.2.injOn.comp cy_bij.2.injOn cy_bij.2.mapsTo) (hF'.2.mapsTo.comp cy_bij.2.mapsTo) h3 (h := T) hM φ
  unfold res noi
  rw [h1, add_sub_cancel_left]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (hvalue M (localCoord o.f (cy w)) + (-tw o p (cy w) + o.mean q (cy w))) * φ w = _
  unfold diff
  ring

/-- **The limits of the difference at the circle.** -/
theorem lim_of_bank (h : normalizedDisk U o.time o.f) (hg : fieldGrowth U M) (hn : N62_1Fin.Good (noi o (T - M))) {J : Set ℝ} (hJ : IsOpen J) {x : ℝ}
    (hx : x ∈ J) (hb : boundaryValue (res o p q T) J 0) : Tendsto (diff o p q M) (𝓝[D] (cy x)) (𝓝 0) := by
  have hd : DifferentiableOn ℂ cy H := cy_bij.1
  have hm : MapsTo cy H D := fun w hw => (N46_3Fin.cb_cy hw).1
  have hH := diff_harm (p := p) (q := q) h hg.1
  have h1 : Harmonic H fun w => -diff o p q M (cy w) := fun w hw =>
    (N4_1.harmonicAt_comp (hH _ (hm hw)) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw))).neg
  obtain ⟨C, hC⟩ := diff_grow (p := p) (q := q) h hg
  have h2 := N66_1Fin.lim_of_bv h1 (T := res o p q T - noi o (T - M)) (fun φ => res_split h hg.1 φ) hJ hx
    ⟨1, one_pos, bound_of (e := fun z => -diff o p q M z) (C := C) (fun z hz => by rw [abs_neg]; exact hC z hz) (g := fun w => cy (w + x))
      (c := 2 / (|x| + 2) ^ 2) (by positivity) fun w hw => by
        have hi : 0 < (w + x).im := by simpa using (show 0 < w.im from hw.1)
        rw [cy_eq]
        refine ⟨cay_lt hi, le_trans (le_of_eq ?_) (cay_gap hi (R := |x| + 2) ?_)⟩
        · simp; ring
        · have h2 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
          calc ‖w + x + Complex.I‖ ≤ ‖w‖ + ‖(x : ℂ)‖ + ‖Complex.I‖ := norm_add₃_le
            _ ≤ _ := by rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]; linarith⟩
    (fun K hK hKH hKJ Φ hΦ hc => by
      refine ⟨(hb K hK hKH hKJ Φ hΦ hc).1, ?_⟩
      have h3 := (hb K hK hKH hKJ Φ hΦ hc).2.sub (N62_1Fin.bv_zero hn hK hKH hΦ hc)
      rw [sub_zero] at h3
      refine h3.congr fun n => ?_
      simp only [zero_mul, sub_zero]
      rfl)
  -- back to the disk
  have hx1 : cy x ≠ 1 := by
    rw [cy_eq]
    intro e
    have h0 := den_ne (w := (x : ℂ)) (by simp)
    rw [N26_2.cay, div_eq_one_iff_eq h0] at e
    have := congrArg Complex.im e
    simp at this; norm_num at this
  have h3 : Tendsto N26_2.invCayley (𝓝[D] (cy x)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : ContinuousAt N26_2.invCayley (cy x) :=
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hx1.symm)
      have h5 : N26_2.invCayley (cy x) = x := by
        have h0 := den_ne (w := (x : ℂ)) (by simp)
        have h6 : 1 - (((x : ℂ) - Complex.I) / (x + Complex.I)) ≠ 0 := by
          have := sub_ne_zero.2 hx1.symm
          rwa [cy_eq] at this
        rw [cy_eq]
        unfold N26_2.invCayley N26_2.cay
        rw [div_eq_iff h6]
        field_simp
        ring_nf
      have := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := D))
      rwa [h5] at this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : w ≠ 1 := by rintro rfl; exact absurd (mem_ball_zero_iff.1 hw) (by simp)
      obtain ⟨a1, a2⟩ := N26_2.cay_invCayley hw1
      exact (N26_2.norm_cay_lt_iff a2).1 (by rw [a1]; exact mem_ball_zero_iff.1 hw)
  have h4 := (h2.comp h3).neg
  rw [neg_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw1 : w ≠ 1 := by rintro rfl; exact absurd (mem_ball_zero_iff.1 hw) (by simp)
  show - -diff o p q M (cy (N26_2.invCayley w)) = _
  rw [neg_neg, cy_eq, (N26_2.cay_invCayley hw1).1]

/-- **`BankStep` gives `ArcStep`.** -/
theorem arcStep_of (H : BankStep) : ArcStep := by
  intro K G p z E i o M ho hM
  filter_upwards [H K G p z E i o ho, noise E ho hM, hM.grow, disk_ae E ho] with h h1 h2 h3 h4
  obtain ⟨S, hS, h5⟩ := h1
  refine ⟨insert 1 ((fun x : ℝ => cy x) '' S), (hS.image _).insert _, fun a ha haS => ?_⟩
  have ha1 : a ≠ 1 := fun e => haS (e ▸ mem_insert _ _)
  -- the real point over `a`
  obtain ⟨b1, b2⟩ := N26_2.cay_invCayley ha1
  have hi : (N26_2.invCayley a).im = 0 := by
    refine le_antisymm (not_lt.1 fun hp => ?_) (not_lt.1 fun hn => ?_)
    · have := (N26_2.norm_cay_lt_iff b2).2 hp
      rw [b1, ha] at this; exact lt_irrefl _ this
    · have h6 : ‖N26_2.cay (N26_2.invCayley a)‖ ≠ 1 := by
        rw [N26_2.cay, norm_div, Ne, div_eq_one_iff_eq (norm_ne_zero_iff.2 b2)]
        intro e
        have e2 := congrArg (· ^ 2) e
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] at e2
        nlinarith
      exact h6 (by rw [b1, ha])
  set x : ℝ := (N26_2.invCayley a).re with hx
  have e1 : ((x : ℝ) : ℂ) = N26_2.invCayley a := Complex.ext (by simp [hx]) (by simp [hi])
  have e2 : cy x = a := by rw [cy_eq, e1, b1]
  obtain ⟨J, hJ, hxJ, hb⟩ := h5 x fun hxS => haS (Or.inr ⟨x, hxS, e2⟩)
  rw [← e2]
  exact lim_of_bank h4 h3 h2 hJ hxJ hb

/-- **`BankStep` gives `ReadStep`.** -/
theorem readStep_of_bank (H : BankStep) : ReadStep := readStep_of (arcStep_of H)

end IGBlueprint.Lib.N53_3Fin
