import IGBlueprint.Lib.N53_3FinWaB
import IGBlueprint.Lib.N46_3FinRdXLbk
import IGBlueprint.Lib.N53_1FinHGl
import IGBlueprint.Lib.N63_2FinPrj

/-!
# Node 53.3: the heights of the walls in the logarithmic plane

`wall_lbk`: almost surely, in every section, the line of the origin ray of an angle has at each time and in each side chart of the logarithmic plane the
heights of a flow line (`Lbk`, defined in `Lib/N46_3FinRdXLbk.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Wa

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_3Fin.RdX (Lbk lf Et height_carry pull_small)
open IGBlueprint.Lib.N66_1Fin (reoff reoff_chart side_carry)
open IGBlueprint.Lib.N53_1Fin (ln)

variable {p : Seed} {T : PlaneField} {b : Passage} {t : ℝ}

/-- The field on the sheet of a disc, read through the exponential map. -/
theorem lf_win {L : Lab} (hL : L.ok ⊤) {q : ℝ} {α : ℂ → ℝ} {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (halfDisk q))
    (hi : InjOn (Complex.exp ∘ Φ) (halfDisk q)) (hα : ContinuousOn α (halfDisk q)) (hm : ∀ z ∈ halfDisk q, Complex.exp (Φ z) ∈ points L.win ∧
      L.sh.log (Complex.exp (Φ z)) = Φ z) :
    coordField (hCap q) (Complex.exp ∘ Φ) (fun z => α z + (Φ z).im) (chi p.q) (L.sh.field L.win p T) = lf p T q α Φ := by
  have hde : DifferentiableOn ℂ (Complex.exp ∘ Φ) (points (hCap q)) := by rw [cap_pts]; exact Complex.differentiable_exp.comp_differentiableOn hd
  have hie : InjOn (Complex.exp ∘ Φ) (points (hCap q)) := by rwa [cap_pts]
  have hme : MapsTo (Complex.exp ∘ Φ) (points (hCap q)) (points L.win) := by rw [cap_pts]; exact fun z hz => (hm z hz).1
  have ha : ContinuousOn (fun z => α z + (Φ z).im) (points (hCap q)) := by
    rw [cap_pts]; exact hα.add (Complex.continuous_im.comp_continuousOn hd.continuousOn)
  have hins : ContinuousOn (L.sh.insertion p) (points L.win) := by
    have := hL.over.1.continuousOn
    unfold Sheet.insertion
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  rw [coordField, N27_5FinHR.field_eq le_top hL.over p T, N4_6FieldCompose.pullAdd_comp (U := ⊤) (f := fun z => z) differentiableOn_id (injOn_id _)
    (mapsTo_univ _ _) hins hde hie hme (ha.const_mul _)]
  refine N21_2Fin.pullAdd_congr_window T (fun _ _ => rfl) fun z hz => ?_
  rw [cap_pts] at hz
  show L.sh.insertion p (Complex.exp (Φ z)) + -chi p.q * (α z + (Φ z).im) = Et p α Φ z
  unfold Sheet.insertion Et
  rw [(hm z hz).2]
  show _ + -p.σ * _ = _
  ring

/-- **The heights in a disc pass to the logarithmic plane.** -/
theorem lbk_win {L : Lab} (hL : L.ok ⊤) (hc : ∀ᶠ r in 𝓝 t, r ∈ b.I ∧ ContinuousAt b.pos r)
    (h0 : Complex.exp (b.pos t) ∈ points L.win) (he : L.sh.log (Complex.exp (b.pos t)) = b.pos t)
    (hb : Banked p.q (L.sh.field L.win p T) (b.project 0) t) : Lbk p T b t := by
  have hcl : ContinuousAt (fun z => L.sh.log (Complex.exp z)) (b.pos t) :=
    ContinuousAt.comp (g := L.sh.log) (hL.over.1.differentiableAt (L.win.isOpen.mem_nhds h0)).continuousAt Complex.continuous_exp.continuousAt
  have heo : 0 < N27_1Fin.eo := N27_1Fin.eo_pos
  -- a small disc of the logarithmic plane
  obtain ⟨R, hR, hB⟩ : ∃ R > 0, ∀ z ∈ ball (b.pos t) R, Complex.exp z ∈ points L.win ∧ L.sh.log (Complex.exp z) = z := by
    have h1 : ∀ᶠ z in 𝓝 (b.pos t), Complex.exp z ∈ points L.win := Complex.continuous_exp.continuousAt (L.win.isOpen.mem_nhds h0)
    have h3 : ∀ᶠ z in 𝓝 (b.pos t), L.sh.log (Complex.exp z) - z ∈ ball (0 : ℂ) 1 := (hcl.sub continuousAt_id) (by
      show ball (0 : ℂ) 1 ∈ 𝓝 (L.sh.log (Complex.exp (b.pos t)) - b.pos t)
      rw [he, sub_self]; exact ball_mem_nhds _ one_pos)
    obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h3)
    refine ⟨R, hR, fun z hz => ?_⟩
    obtain ⟨r1, r2⟩ := h (mem_ball.1 hz)
    refine ⟨r1, ?_⟩
    have h4 : Complex.exp (L.sh.log (Complex.exp z)) = Complex.exp z := by
      rw [hL.over.2 _ r1]; exact sub_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : L.sh.log (Complex.exp z) - z = n * (2 * π * Complex.I) := by rw [hn]; ring
    rw [h5, mem_ball_zero_iff, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast] at r2
    have hn0 : n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_gt_three]
    rw [hn0] at h5
    simpa [sub_eq_zero] using h5
  set V := ball (b.pos t) (min R (N27_1Fin.eo / 2)) with hV
  have hVB : V ⊆ ball (b.pos t) R := ball_subset_ball (min_le_left _ _)
  have iE : InjOn Complex.exp V := fun z hz z' hz' e => by rw [← (hB z (hVB hz)).2, ← (hB z' (hVB hz')).2, e]
  have hT : PairLift V Complex.exp expTurn := by
    have := pairLift_mono (N63_2Fin.exp_lift (b.pos t) 0) (ball_subset_ball (min_le_right R _))
    simpa only [add_zero] using this
  have hdiag : ∀ z ∈ V, Tendsto (expTurn z) (𝓝[≠] z) (𝓝 z.im) := fun z hz => by
    have h1 := N27_1Q5.expTurn_cont (S := V) (a := fun _ : ℂ => z) (b := fun w => w) continuousOn_const continuousOn_id fun w hw =>
      N27_1Fin.eo_im (by
        have := dist_triangle_right w z (b.pos t)
        have h1 := (mem_ball.1 hw).trans_le (min_le_right _ _)
        have h2 := (mem_ball.1 hz).trans_le (min_le_right _ _)
        rw [← dist_eq_norm]; linarith)
    have h2 := (h1.continuousAt (isOpen_ball.mem_nhds hz)).tendsto
    rw [N27_1Q5.expTurn_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  -- the times
  have hN : ∀ᶠ r in 𝓝 t, r ∈ b.I ∧ b.pos r ∈ V := by
    filter_upwards [hc, hc.self_of_nhds.2.eventually (ball_mem_nhds _ (lt_min hR (half_pos heo)))] with r h1 h2 using ⟨h1.1, h2⟩
  set I := {r | r ∈ b.I ∧ b.pos r ∈ V} with hI
  have C : Carries p.q 0 V Complex.exp expTurn (b.project 0) b I id :=
    ⟨fun r hr => hr.1, fun r hr => hr.1, strictMonoOn_id, continuousOn_id, fun r hr => ⟨hr.2, (add_zero _).symm⟩, fun r _ w _ _ => by
      show b.offset + 0 + _ = b.offset + _
      rw [add_zero]; rfl⟩
  intro σ r Φ L' α ρ S
  obtain ⟨r₀, hr₀, γ, S', hin, hg⟩ := side_carry isOpen_ball Complex.differentiable_exp.differentiableOn iE hT hdiag C hN rfl S
  have hsV₀ : MapsTo Φ (halfDisk r₀) V := fun z hz => hin (half_base hz)
  obtain ⟨r', hr', hv⟩ := hb σ r₀ _ _ _ _ S' fun z hz => (hB _ (hVB (hsV₀ hz))).1
  have hJ : Ioo (-r') r' ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (by linarith [hr'.2]) hr'.2
  have hH' : halfDisk r' ⊆ halfDisk r₀ := half_mono hr'.2
  have hJr : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith [hr₀.2]) hr₀.2
  have hHr : halfDisk r' ⊆ halfDisk r := hH'.trans (half_mono hr₀.2)
  have hsV : MapsTo Φ (halfDisk r') V := fun z hz => hsV₀ (hH' hz)
  have hα : ContinuousOn α (halfDisk r') := (diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag).mono hHr
  have hd : DifferentiableOn ℂ Φ (halfDisk r') := S.diff.mono hHr
  have hi : InjOn (Complex.exp ∘ Φ) (halfDisk r') := iE.comp (S.inj.mono (hHr.trans half_base)) hsV
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr₀.2⟩, hi, fun q hq x hx y hy hxy => ?_⟩
  have hqJ : Ioo (-q) q ⊆ Ioo (-r') r' := Ioo_subset_Ioo (by linarith [hq.2]) hq.2
  replace hx := hqJ hx
  replace hy := hqJ hy
  have h3 := hv x hx y hy hxy
  rw [lf_win hL hd hi hα (fun z hz => hB _ (hVB (hsV hz)))] at h3
  have hne : (x : ℂ) ≠ y := fun h => hxy.ne (Complex.ofReal_injective h)
  have hBr : base r₀ ⊆ base r := base_mono' hr₀.2
  rw [height_carry hT C (hg x (hJ hx)) (hg y (hJ hy)) (S.mem x (hJr (hJ hx))).2 (S.mem y (hJr (hJ hy))).2
    fun h => hne (S.inj (hBr (N62_8Fin.mem_base (hJ hx))) (hBr (N62_8Fin.mem_base (hJ hy))) h)] at h3
  refine pull_small hq.2 (Complex.differentiable_exp.comp_differentiableOn hd) hi ?_ h3
  exact ((continuousOn_const.mul hα).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hd.continuousOn))

/-- A label around a point of the logarithmic plane. -/
theorem lab_at (z₀ : ℂ) : ∃ L : Lab, L.ok ⊤ ∧ Complex.exp z₀ ∈ points L.win ∧ L.sh.log (Complex.exp z₀) = z₀ := by
  set e := Complex.exp z₀ with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hep : 0 < ‖e‖ := norm_pos_iff.2 he0
  let l : Sheet := ⟨0, fun w => Complex.log (w / e) + z₀⟩
  have hsl : ∀ w ∈ points (ballWin e ‖e‖), w / e ∈ Complex.slitPlane ∧ w ≠ 0 := fun w hw => by
    rw [N28_2Fin.points_ball, mem_ball, dist_eq_norm] at hw
    have h1 : ‖w / e - 1‖ < 1 := by
      rw [div_sub_one he0, norm_div, div_lt_one hep]; exact hw
    refine ⟨Complex.mem_slitPlane_iff.2 (Or.inl ?_), fun h => ?_⟩
    · have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
      rw [Complex.sub_re, Complex.one_re] at this; linarith
    · rw [h, zero_sub, norm_neg] at hw; exact lt_irrefl _ hw
  have hl : l.over (ballWin e ‖e‖) := by
    refine ⟨fun w hw => (((differentiableAt_id.div_const e).clog (hsl w hw).1).add_const _).differentiableWithinAt, fun w hw => ?_⟩
    show Complex.exp (Complex.log (w / e) + z₀) = w - 0
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hsl w hw).2 he0), ← he, div_mul_cancel₀ _ he0, sub_zero]
  obtain ⟨L, h1, h2, h3⟩ := exists_lab (l := l) rfl hl (by rw [N28_2Fin.points_ball]; exact mem_ball_self hep : e ∈ _) he0
  refine ⟨L, h1.mono le_top, h2, ?_⟩
  rw [← h3 h2]
  show Complex.log (e / e) + z₀ = z₀
  rw [div_self he0, Complex.log_one, zero_add]

/-- A shift of the field moves the offset. -/
theorem lbk_shift {o d : ℝ} (hc : Lbk p T (reoff b o) t) : Lbk p (shift T d) (reoff b (o + d)) t := by
  intro σ r Φ L α ρ S₀
  have S : SideChart (reoff b o) σ t r Φ L α ρ := reoff_chart S₀ o
  obtain ⟨r', hr', hi, h⟩ := hc σ r Φ L α ρ S
  refine ⟨r', hr', hi, fun q hq x hx y hy hxy => ?_⟩
  have hqr : halfDisk q ⊆ halfDisk r := half_mono (hq.2.trans hr'.2)
  have hα : ContinuousOn α (halfDisk q) := (diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag).mono hqr
  have hd : DifferentiableOn ℂ Φ (halfDisk q) := S.diff.mono hqr
  have h1 := bv_shift (c := d) (h q hq x hx y hy hxy)
  have e1 : lf p (shift T d) q α Φ = shift (lf p T q α Φ) d := by
    unfold N46_3Fin.RdX.lf
    refine N21_2.pullAdd_shift_window (by rw [cap_pts]; exact Complex.differentiable_exp.comp_differentiableOn hd)
      (by rw [cap_pts]; exact hi.mono (half_mono hq.2)) (mapsTo_univ _ _) ?_ T d
    rw [cap_pts]
    exact ((continuousOn_const.mul hα).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hd.continuousOn))
  rw [e1]
  convert h1 using 1
  unfold bankHeight reoff; ring

/-- **The heights of the walls.** -/
theorem wall_lbk {K : ℝ} (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∀ (n : ℤ) (s : ℝ),
    Lbk p (shift h.rep (n * p.r)) (ln p θ (shift h.rep (n * p.r)) 0) s := by
  have hg := hp.2.2.1
  have hk4 := N40_2Rep.sector_q_lt hp
  have hk : flowing p.q := flowing_of hg hk4
  obtain ⟨hσ, -⟩ := N40_3Fin.sigma_facts hp
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨S, h1, h2⟩ := N40_3Fin.exists_wall hg hk4 (θ + n * (p.r / p.σ))
  filter_upwards [N40_3Fin.of_plaw hg (ae_seat hg hk (N40_2Rep.planeVersion_spec hg hk4) h1), h2, N40_4Fin.ae_origin_line hp θ,
    N40_3Fin.of_plaw hg (fine_smp hg hk4 h1), N40_3Fin.of_plaw hg (live_smp hg hk4 (N40_2Rep.planeVersion_spec hg hk4) h1)] with h x1 x2 ⟨x3, x4⟩ x5 x6 s
  have hF : N29_7Fin.Fine (originRay p θ (shift h.rep (n * p.r))) := (x4 n).1 ▸ x3.addIndex n
  rw [N53_1Fin.originRay_adds hσ] at x2
  set g := shift h.rep (n * p.r) with hgd
  set γ := (originRay p θ g).sequence with hγ
  rw [x2] at x1 x5 x6
  obtain ⟨c1, c2, c3⟩ := N53_1Fin.ln_facts hF 0
  set b := ln p θ g 0 with hb
  have hl := (N53_1Fin.ln_line hF 0).line
  have hpr : (Passage.fromRay ⊤ 0 γ p (θ + n * (p.r / p.σ)) 0) = (reoff b (b.offset - n * p.r)).project 0 := by
    have e : (Passage.logLine ⊤ γ p (θ + n * (p.r / p.σ)) 0) = reoff b (b.offset - n * p.r) := by
      show (⟨_, _, _, _⟩ : Passage) = ⟨_, _, _, _⟩
      congr 1
      show -(θ + n * (p.r / p.σ)) * p.σ - _ = -θ * p.σ - _ - n * p.r
      field_simp; ring
    unfold Passage.fromRay
    rw [N29_1.around_top_zero, e]
  obtain ⟨L, hL, hx, hlog⟩ : ∃ L : Lab, L.ok ⊤ ∧ Complex.exp (b.pos s) ∈ points L.win ∧ L.sh.log (Complex.exp (b.pos s)) = b.pos s :=
    lab_at _
  have hba : Banked p.q (L.sh.field L.win p h.rep) ((reoff b (b.offset - n * p.r)).project 0) s := by
    rw [← hpr]
    refine (x1 L hL 0 s ?_ ?_).self_of_nhds.1
    · show L.sh.log (Ray.atPoint ⊤ 0 γ s) = _
      rw [x5.atPoint_eq (p := p) (θ := θ + n * (p.r / p.σ)) (j := 0) (x6 s), hpr]
      show L.sh.log (Complex.exp (b.pos s) + 0) = _
      rw [add_zero, hlog, show L.sh.z = 0 from rfl, N29_1.around_top_zero]; rfl
    · rw [hpr]
      show Complex.exp (b.pos s) + 0 ∈ _
      rwa [add_zero]
  have h3 := lbk_win (b := reoff b (b.offset - n * p.r)) hL (Eventually.of_forall fun r => ⟨by show r ∈ b.I; rw [c2]; trivial, hl.cont.continuousAt⟩) hx hlog hba
  have h4 := lbk_shift (d := n * p.r) h3
  rwa [sub_add_cancel] at h4

end IGBlueprint.Lib.N53_3Fin.Wa
