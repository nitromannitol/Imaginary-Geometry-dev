import IGBlueprint.Lib.PrintedR4ANoSelfArc
import IGBlueprint.Lib.RingStrands
import IGBlueprint.Lib.N29_13FinPas

/-!
# Finitely many disjoint passages of the continued line cross a ring

`passagesBounded_holds`: the statement `PassagesBounded`. The passages in one disc off the singular
point and on one branch of the logarithm read the regular field on one sheet. That sheet is there, up
to the period, a sample of the plane field. So every time of every passage is a time of a line of that
one field from a rational point, and `cross_le` bounds the number of disjoint passages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.RingStrands

/-- A rational disc off the origin which holds a slightly larger disc about `c`. -/
theorem exists_wide {O : Window} {c : ℂ} {r : ℝ} (hr : 0 < r) (hrc : r < ‖c‖)
    (hsub : closedBall c r ⊆ points O) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ) (r' : ℝ), 0 < (ρ : ℝ) ∧ r < r' ∧ r' < ‖c‖ ∧
      ball c r' ⊆ ball (ratC q) ρ ∧ closedBall (ratC q) ρ ⊆ points O \ {0} := by
  have h0 : closedBall c r ⊆ points O \ {0} := fun x hx => by
    refine ⟨hsub hx, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    rw [h, mem_closedBall, dist_zero_left] at hx
    exact absurd hrc (not_lt.2 hx)
  obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
    (O.isOpen.sdiff isClosed_singleton) h0
  rw [cthickening_closedBall hδ.le hr.le] at h1
  have h2 : δ + r < ‖c‖ := by
    by_contra h
    refine (h1 (show (0 : ℂ) ∈ closedBall c (δ + r) from ?_)).2 rfl
    rw [mem_closedBall, dist_zero_left]; exact not_lt.1 h
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r + δ / 2 < r + 3 * δ / 4 by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show c.re - δ / 8 < c.re + δ / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show c.im - δ / 8 < c.im + δ / 8 by linarith)
  have hre : (ratC (a, b)).re = a := by simp [ratC]
  have him : (ratC (a, b)).im = b := by simp [ratC]
  have hd : dist c (ratC (a, b)) < δ / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(c - ratC (a, b)).re| < δ / 8 := by
      rw [Complex.sub_re, hre, abs_lt]; constructor <;> linarith
    have e2 : |(c - ratC (a, b)).im| < δ / 8 := by
      rw [Complex.sub_im, him, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨(a, b), ρ, r + δ / 8, by linarith, by linarith, by linarith, fun y hy => ?_,
    fun y hy => h1 ?_⟩
  · rw [mem_ball] at hy ⊢
    exact (dist_triangle y c (ratC (a, b))).trans_lt (by linarith)
  · rw [mem_closedBall] at hy ⊢
    refine (dist_triangle y (ratC (a, b)) c).trans ?_
    rw [dist_comm (ratC (a, b)) c]
    linarith

/-- The sheet of a disc can be taken to follow a given branch of the logarithm. -/
theorem exists_sheet {q : ℚ × ℚ} {ρ : ℚ} {c : ℂ} {r' : ℝ} (hρ : 0 < (ρ : ℝ)) (hr' : 0 < r')
    (hrc : r' < ‖c‖) (hsub : ball c r' ⊆ ball (ratC q) ρ) (h0 : (0 : ℂ) ∉ ball (ratC q) ρ)
    (j : ℤ) : ∃ n : ℤ, EqOn (⟨q, ρ, n⟩ : Lab).sh.log
      (fun w => logBranch c w + (j : ℂ) * (2 * π * Complex.I)) (ball c r') := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hr'.trans hrc)
  have hcc : c ∈ ball c r' := mem_ball_self hr'
  have h1 := (discSheet_over (z := 0) hρ h0 0).2 c (by rw [points_ball]; exact hsub hcc)
  rw [show (discSheet 0 (ratC q) 0).z = 0 from rfl, sub_zero] at h1
  have h2 : Complex.exp (Complex.log c + (j : ℂ) * (2 * π * Complex.I)) = c := by
    rw [Complex.exp_add, Complex.exp_log hc0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h2.trans h1.symm)
  refine ⟨n, ?_⟩
  have hO : ballWin c r' ≤ (⟨q, ρ, n⟩ : Lab).win := by
    show points (ballWin c r') ⊆ points (ballWin (ratC q) ρ)
    rw [points_ball, points_ball]; exact hsub
  have hov : (⟨q, ρ, n⟩ : Lab).sh.over (ballWin c r') :=
    over_mono hO (discSheet_over hρ h0 n)
  have hov' : (⟨0, fun w => logBranch c w + (j : ℂ) * (2 * π * Complex.I)⟩ : Sheet).over
      (ballWin c r') := by
    have hw : ∀ w ∈ points (ballWin c r'), ‖w - c‖ ≤ r' := fun w hw => by
      rw [points_ball, mem_ball, dist_eq_norm] at hw; exact hw.le
    refine ⟨fun w hw' => ?_, fun w hw' => ?_⟩
    · have h3 : DifferentiableAt ℂ (fun w => logBranch c w) w := by
        unfold logBranch
        exact (differentiableAt_const _).add
          (DifferentiableAt.clog (by fun_prop) (branch_slit hrc (hw w hw')))
      exact (h3.add_const _).differentiableWithinAt
    · show Complex.exp (logBranch c w + (j : ℂ) * (2 * π * Complex.I)) = w - 0
      rw [Complex.exp_add, exp_logBranch hrc (hw w hw'), Complex.exp_int_mul_two_pi_mul_I,
        mul_one, sub_zero]
  have he : (⟨q, ρ, n⟩ : Lab).sh.log c = logBranch c c + (j : ℂ) * (2 * π * Complex.I) := by
    have h4 : logBranch c c = Complex.log c := by
      unfold logBranch; rw [div_self hc0, Complex.log_one, add_zero]
    rw [h4, hn]
    show Complex.log (ratC q - 0) + Complex.log ((c - 0) / (ratC q - 0)) +
        fullTurn * (n : ℤ) * Complex.I =
      Complex.log (ratC q - 0) + Complex.log ((c - 0) / (ratC q - 0)) +
        fullTurn * ((0 : ℤ) : ℝ) * Complex.I + _
    unfold fullTurn
    push_cast
    ring
  have := sheet_eqOn (l := (⟨q, ρ, n⟩ : Lab).sh)
    (l' := ⟨0, fun w => logBranch c w + (j : ℂ) * (2 * π * Complex.I)⟩) rfl hov hov'
    (by rw [points_ball]; exact (convex_ball _ _).isPreconnected)
    (x := c) (by rw [points_ball]; exact hcc) he
  rwa [points_ball] at this

/-- A line stays in a bounded set up to every time. -/
theorem ridge_bound {x : ℝ → ℂ} {a : ℂ} (hx : Ridge x a) (M : ℝ) : ∃ B, ∀ t ≤ M, ‖x t‖ ≤ B := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hx.bot.eventually (ball_mem_nhds a one_pos))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := T) (b := M)).exists_bound_of_continuousOn hx.cont.continuousOn
  refine ⟨max C (‖a‖ + 1), fun t ht => ?_⟩
  rcases le_total t T with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := mem_ball.1 (hT t h)
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (x t) a]
  · exact (hC t ⟨h, ht⟩).trans (le_max_left _ _)

/-- **Boundedly many disjoint passages cross a ring.** -/
theorem passagesBounded_holds (k α β θ : ℝ) (z u : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    PassagesBounded k α β θ z u b := by
  obtain ⟨hfit, hp, hline⟩ := strand_setup k α β θ z u hk hα hz b hb hu
  have hpk : flowing (Seed.flow k α β).q := hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.n28_2 hpk
  set φ : ℝ := θ * chi k / (sd (Seed.flow k α β).q).σ with hφ
  have hv : φ * (sd (Seed.flow k α β).q).σ = θ * chi k :=
    div_mul_cancel₀ _ (σ_ne (good hpk) hpk.2)
  have hgh := ae_gh frozen27_3 frozen27_5 IGBlueprint.n28_2 hp hpk hfit hG hF φ (Complex.exp u)
  have hcount : (dyadicSeeds ⊤ ∪ range rs).Countable := by
    refine Countable.union ?_ (countable_range rs)
    refine (countable_range fun p : ℕ × ℤ × ℤ =>
      ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1).mono ?_
    rintro w ⟨-, j, a, b, rfl⟩
    exact ⟨(j, a, b), rfl⟩
  obtain ⟨zs, hzs⟩ := hcount.exists_eq_range ⟨rs 0, Or.inr ⟨0, rfl⟩⟩
  have hQ : ∀ᵐ g ∂plaw (sd k), Gd hk hG F φ (Complex.exp u) g ∧
      Lines (fun w => ln F φ w g) (range zs) :=
    (ae_gd frozen27_3 frozen27_5 IGBlueprint.n28_2 hk hG hF φ (Complex.exp u)).and
      (ae_lines localJoin hk hF φ (countable_range zs))
  show ∀ᵐ g ∂(strandBg α β z b).law, _
  filter_upwards [hline, hgh, ae_lift hk hp hfit hQ] with h hcont h2 h3
  intro a c r hr hrc hcU j r₁ r₂ h0 h12 h2r
  change a.continuation (Seed.flow k α β) u (θ * chi k) h at hcont
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hcont.1.1
  obtain ⟨q₀, ρ, r', hρ, hrr', hr'c, hcb, hsub⟩ := exists_wide hr hrc hcU
  have h00 : (0 : ℂ) ∉ ball (ratC q₀) ρ := fun h => (hsub (ball_subset_closedBall h)).2 rfl
  obtain ⟨n, hsheet⟩ := exists_sheet hρ (hr.trans hrr') hr'c hcb h00 j
  have hLU : (⟨q₀, ρ, n⟩ : Lab).ok (strandBg α β z b).U := ⟨hρ, hsub⟩
  obtain ⟨g, ⟨hgd, hlines⟩, hfits⟩ := h3 _ hLU
  set X : ℕ → ℝ → ℂ := fun i => ln F φ (zs i) g with hX
  have hdisc : ∀ o s, GoodDisc ⊤ o s → DiscOK zs X o s := by
    intro o s _
    refine ⟨fun w => ln F φ w g, hlines, fun i hi => ?_⟩
    obtain ⟨e, he⟩ := IGBlueprint.Lib.N29_13Fin.exists_exit (hlines.ridge (zs i) ⟨i, rfl⟩) hi
    exact ⟨e, e, ⟨he.2, he.1⟩, ⟨he.2, he.1⟩, OrderIso.refl _, fun _ => rfl⟩
  have hdy : dyadicSeeds ⊤ ⊆ range zs := hzs ▸ subset_union_left
  obtain ⟨N, hN⟩ := cross_le helper_follows ⊤ zs X hdisc hdy c r₁ r₂ h0 h12 (subset_univ _)
  refine ⟨N, fun m s t hpass hsh =>
    hN m (fun i τ => a.pos (s i + τ * (t i - s i))) (fun i => ?_) (fun i i' hii => ?_)⟩
  · obtain ⟨hs0, hst, hr1, hr2, hmid, hbr⟩ := hpass i
    have hL : 0 < t i - s i := sub_pos.2 hst
    have hIoo : ∀ τ ∈ Ioo (0 : ℝ) 1, s i + τ * (t i - s i) ∈ Ioo (s i) (t i) := fun τ hτ => by
      constructor
      · linarith [mul_pos hτ.1 hL]
      · linarith [mul_lt_mul_of_pos_right hτ.2 hL]
    refine ⟨(hpc.comp (by fun_prop)).continuousOn, .inl ⟨?_, ?_⟩, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · show dist (a.pos (s i + 0 * (t i - s i))) c = r₁
      rw [zero_mul, add_zero, dist_eq_norm, hr1]
    · show dist (a.pos (s i + 1 * (t i - s i))) c = r₂
      rw [one_mul, add_sub_cancel, dist_eq_norm, hr2]
    · rw [dist_eq_norm]; exact hmid _ (hIoo τ hτ)
    · set q := s i + τ * (t i - s i) with hq
      have hqI : q ∈ Ioo (s i) (t i) := hIoo τ hτ
      have hq0 : 0 < q := hs0.trans_lt hqI.1
      have hqc : a.pos q ∈ ball c r' := by
        rw [mem_ball, dist_eq_norm]
        linarith [(hmid q hqI).2]
      have hlog : (⟨q₀, ρ, n⟩ : Lab).sh.log (Complex.exp (a.u q)) = a.u q :=
        (hsheet hqc).trans (hbr q (Ioo_subset_Icc_self hqI)).symm
      have hx : Complex.exp (a.u q) ∈ points (⟨q₀, ρ, n⟩ : Lab).win := by
        rw [Lab.points_win]; exact hcb hqc
      obtain ⟨j', v, -, -, -, ⟨ε, hε, σG, -, hfol⟩, -⟩ :=
        Fl.chart (fl_of_cont hv h2 hcont hq0) hLU hgd hfits hx hlog one_pos
      obtain ⟨i₀, hi₀⟩ : rs j' ∈ range zs := hzs ▸ Or.inr ⟨j', rfl⟩
      have hridge : Ridge (ln F φ (rs j') g) (rs j') := hlines.ridge _ ⟨i₀, hi₀⟩
      obtain ⟨B, hB⟩ := ridge_bound hridge (σG (q + ε))
      obtain ⟨M, hM⟩ := exists_nat_gt (max B ‖rs j'‖)
      have hM0 : (0 : ℝ) < M := (norm_nonneg _).trans_lt ((le_max_right _ _).trans_lt hM)
      have hgood : GoodDisc ⊤ 0 (M : ℝ) := by
        refine ⟨⟨0, 0, by simp⟩, ⟨M, by simp⟩, hM0, ?_, subset_univ _⟩
        refine (isCompact_closedBall (0 : ℂ) (6 * M)).of_isClosed_subset isClosed_closure ?_
        rw [points_ball]; exact closure_ball_subset_closedBall
      have hmem : rs j' ∈ ball (0 : ℂ) (4 * M) := by
        rw [mem_ball_zero_iff]; linarith [(le_max_right B ‖rs j'‖).trans_lt hM]
      obtain ⟨T, hT⟩ := IGBlueprint.Lib.N29_13Fin.exists_exit hridge hmem
      have hMT : σG (q + ε) < T := by
        by_contra hcon
        refine hT.2 ?_
        rw [mem_ball_zero_iff]
        linarith [hB T (not_lt.1 hcon), (le_max_left B ‖rs j'‖).trans_lt hM]
      have hmap : ∀ y ∈ Icc (τ - ε / (t i - s i)) (τ + ε / (t i - s i)),
          s i + y * (t i - s i) ∈ Icc (q - ε) (q + ε) := by
        intro y hy
        have e : ε / (t i - s i) * (t i - s i) = ε := div_mul_cancel₀ _ hL.ne'
        have h4 := mul_le_mul_of_nonneg_right hy.1 hL.le
        have h5 := mul_le_mul_of_nonneg_right hy.2 hL.le
        rw [sub_mul, e] at h4
        rw [add_mul, e] at h5
        constructor <;> linarith
      have hXi : X i₀ = ln F φ (rs j') g := by simp only [hX, hi₀]
      have hεL : 0 < ε / (t i - s i) := div_pos hε hL
      refine ⟨τ - ε / (t i - s i), τ + ε / (t i - s i), by linarith, by linarith, 0, M, hgood, i₀,
        by rw [hi₀]; exact hmem, T, by rw [hXi]; exact ⟨hT.2, hT.1⟩,
        fun y => σG (s i + y * (t i - s i)), ⟨?_, ?_, ?_⟩, fun y hy => ?_⟩
      · exact hfol.cont.comp (by fun_prop : Continuous fun y => s i + y * (t i - s i)).continuousOn
          hmap
      · intro y hy y' hy' hyy
        refine hfol.mono (hmap y hy) (hmap y' hy') ?_
        linarith [mul_lt_mul_of_pos_right hyy hL]
      · intro y hy
        rw [hXi]
        exact hfol.pos _ (hmap y hy)
      · exact (hfol.mono.monotoneOn (hmap y hy) (right_mem_Icc.2 (by linarith))
          (hmap y hy).2).trans_lt hMT
  · rintro ⟨x, hx, y, hy, v, hv', σ, hσ, hf⟩
    have hL : 0 < t i - s i := sub_pos.2 (hpass i).2.1
    have hL' : 0 < t i' - s i' := sub_pos.2 (hpass i').2.1
    have hin : ∀ (m₀ : Fin m) (w : ℝ), w ∈ Ioo (0 : ℝ) 1 →
        s m₀ + w * (t m₀ - s m₀) ∈ Ioo (s m₀) (t m₀) := fun m₀ w hw => by
      have h := sub_pos.2 (hpass m₀).2.1
      constructor
      · linarith [mul_pos hw.1 h]
      · linarith [mul_lt_mul_of_pos_right hw.2 h]
    have hmap : ∀ e ∈ Icc (s i + x * (t i - s i)) (s i + v * (t i - s i)),
        (e - s i) / (t i - s i) ∈ Icc x v := by
      intro e he
      rw [mem_Icc, le_div_iff₀ hL, div_le_iff₀ hL]
      constructor <;> linarith [he.1, he.2]
    have hback : ∀ e, s i + (e - s i) / (t i - s i) * (t i - s i) = e := fun e => by
      rw [div_mul_cancel₀ _ hL.ne']; ring
    refine hsh i i' hii _ (hin i x hx) _ (hin i' y hy) ⟨s i + v * (t i - s i), ?_,
      fun e => s i' + σ ((e - s i) / (t i - s i)) * (t i' - s i'), ?_, ?_, ?_, ?_⟩
    · linarith [mul_lt_mul_of_pos_right hv' hL]
    · show s i' + σ ((s i + x * (t i - s i) - s i) / (t i - s i)) * (t i' - s i') = _
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hL.ne', hσ]
    · exact continuousOn_const.add
        ((hf.cont.comp (by fun_prop : Continuous fun e => (e - s i) / (t i - s i)).continuousOn
          hmap).mul continuousOn_const)
    · intro e he e' he' hee
      have h1 := hf.mono (hmap e he) (hmap e' he')
        (div_lt_div_of_pos_right (by linarith : e - s i < e' - s i) hL)
      linarith [mul_lt_mul_of_pos_right h1 hL']
    · intro e he
      have h1 := hf.pos _ (hmap e he)
      simp only [hback] at h1
      exact h1

end IGBlueprint.PrintedIV.R4A
