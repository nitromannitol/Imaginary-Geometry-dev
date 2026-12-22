import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N4_6PullCongr

/-! # Node 27.5, exit light: the field of a tested opening at an arbitrary seed

The correction subtracted by `fromExit` is the insertion singularity of the lifted logarithm of
the physical point, minus `χ` times a continuous argument of the derivative of the chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N21_3 N29_1 N5_3LiftDivide

/-- The physical chart of a tested opening at the cut `s`. -/
def exitChart (e : PlaneRay) (s : ℝ) (o : Opening) : ℂ → ℂ := localCoord (e.inv s) ∘ o.f

/-- The lifted logarithm of the physical point, in the coordinates of the nest. -/
def exitLog (e : PlaneRay) (s : ℝ) (o : Opening) (N : Nest) (w : ℂ) : ℂ :=
  logAt D (diskB s (e.inv s)) 0 0 (o.f w) + s - Real.log ‖o.f w‖ -
    Opening.sameBranch N o.f o.a.w w * I

/-- The argument of the derivative of the physical chart. -/
def exitArg (e : PlaneRay) (s : ℝ) (o : Opening) (N : Nest) (w : ℂ) : ℝ :=
  N25_6.exteriorPhase e s (exitChart e s o w) - 2 * Opening.sameBranch N o.f o.a.w w +
    Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w

theorem exit_outer_subset {N : Nest} (hN : N.valid) : points N.outer.inside ⊆ H := fun _ hz =>
  N4_1.inside_le_hWin hN.2.2.1 hz

theorem exit_norm_poleImage {o : Opening} (hv : o.valid) : ‖o.poleImage‖ = 1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hz0 : o.z ≠ 0 := fun he => by simp [he] at hz
  unfold Opening.poleImage
  rw [norm_div, norm_mul, norm_star, cis, Complex.norm_exp_ofReal_mul_I, one_mul,
    div_self (norm_ne_zero_iff.2 hz0)]

/-- The opening map sends the half plane into the disk. -/
theorem exit_f_mem {o : Opening} (hv : o.valid) {w : ℂ} (hw : w ∈ H) : o.f w ∈ D := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hw' : 0 < w.im := hw
  have hne : w - star o.z ≠ 0 := fun h => by
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hlt : ‖w - o.z‖ < ‖w - star o.z‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
    simp [Complex.normSq_apply]
    nlinarith [mul_pos hz hw']
  show o.f w ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff]
  unfold Opening.f
  rw [norm_div, norm_mul, exit_norm_poleImage hv, one_mul, div_lt_one (norm_pos_iff.2 hne)]
  exact hlt

theorem exit_f_puncDisc {o : Opening} {N : Nest} (hu : o.usable N) {w : ℂ}
    (hw : w ∈ points N.outer.inside) : o.f w ∈ (puncDisc : Set ℂ) := by
  have h := (N25_6.opening_sameBranch_specs o N hu).1.2.2 w (subset_closure hw)
  exact ⟨exit_f_mem hu.1 (exit_outer_subset hu.2.1 hw), h.1⟩

theorem exit_chart_mem {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest}
    (hu : o.usable N) {w : ℂ} (hw : w ∈ points N.outer.inside) :
    exitChart e s o w ∈ e.exterior s := by
  rw [← exterior_eq hf]
  exact ⟨o.f w, exit_f_puncDisc hu hw, rfl⟩

theorem exit_jCoord {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest}
    (hu : o.usable N) {w : ℂ} (hw : w ∈ points N.outer.inside) :
    e.jCoord s (exitChart e s o w) = o.f w :=
  jCoord_chart hf (exit_f_puncDisc hu hw)

/-- The centred logarithm is the logarithm of the disk radial function. -/
theorem exit_extQ_eq {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z ∈ D) :
    extQ e s z = logAt D (diskB s (e.inv s)) 0 0 z := by
  have h0 := zero_mem_trace e s
  obtain ⟨hld, hl0, hle⟩ := logAt_diskB hf h0
  have hQ := extLog_Q_spec hf
  have hE : DifferentiableOn ℂ (extQ e s) D :=
    differentiableOn_extDisc hf hQ.1 hQ.2.1
  set h : ℂ → ℂ := fun x => extQ e s x - logAt D (diskB s (e.inv s)) 0 0 x with hh
  have h00 : h 0 = 0 := by
    simp only [hh, hl0, sub_zero]
    exact extDisc_zero _
  have hexp : ∀ x ∈ D, Complex.exp (h x) = 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, h00, Complex.exp_zero]
    have hp : x ∈ (puncDisc : Set ℂ) := ⟨hx, hx0⟩
    have hxe : chart (e.inv s) x ∈ e.exterior s := chart_mem_exterior hf hp
    have h1 : Complex.exp (extQ e s x) = diskB s (e.inv s) x := by
      rw [extQ, extDisc_of_ne _ hx0, hQ.2.2 _ hxe, jCoord_chart hf hp, diskB_of_ne hx0,
        Real.exp_neg]
      change chart (e.inv s) x * x / (Real.exp s : ℂ) =
        (((Real.exp s)⁻¹ : ℝ) : ℂ) * x * chart (e.inv s) x
      push_cast
      ring
    simp only [hh, Complex.exp_sub, h1, hle x hx]
    exact div_self (diskB_ne_zero hf h0 hx)
  have hc := eqOn_of_exp_const (S := D) (convex_ball (0 : ℂ) 1).isPreconnected
    (hE.continuousOn.sub hld.continuousOn) hexp (zero_mem_D) z hz
  change h z = h 0 at hc
  rw [h00] at hc
  exact sub_eq_zero.1 hc

theorem exit_exp_log {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest}
    (hu : o.usable N) {w : ℂ} (hw : w ∈ points N.outer.inside) :
    Complex.exp (exitLog e s o N w) = exitChart e s o w := by
  have h0 := zero_mem_trace e s
  have hp := exit_f_puncDisc hu hw
  have harg := (N25_6.opening_sameBranch_specs o N hu).1.2.2 w (subset_closure hw)
  have hn : (‖o.f w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp.2)
  have hδ : Complex.exp ((Opening.sameBranch N o.f o.a.w w : ℂ) * I) =
      o.f w / (‖o.f w‖ : ℂ) := by
    rw [eq_div_iff hn, mul_comm]
    exact harg.2.symm
  have hr : Complex.exp ((Real.log ‖o.f w‖ : ℝ) : ℂ) = (‖o.f w‖ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp.2)]
  unfold exitLog exitChart
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    (logAt_diskB hf h0).2.2 _ hp.1, hr, hδ, diskB_of_ne hp.2, Real.exp_neg,
    ← Complex.ofReal_exp]
  have hes : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  change (((Real.exp s)⁻¹ : ℝ) : ℂ) * o.f w * chart (e.inv s) (o.f w) * (Real.exp s : ℂ) /
    (‖o.f w‖ : ℂ) / (o.f w / (‖o.f w‖ : ℂ)) = chart (e.inv s) (o.f w)
  have hfw : o.f w ≠ 0 := hp.2
  push_cast at hes ⊢
  field_simp

theorem exit_strength {p : Seed} (hp : p.good) {e : PlaneRay} {s : ℝ} {o : Opening}
    (ho : o.a = e.lifted p.ρ s) : o.a.strength p.q = p.a := by
  have hs := Real.sqrt_pos.2 hp.1
  have h1 : o.a.strength p.q = chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) := by
    rw [ho]
    unfold CircleWord.strength PlaneRay.lifted CircleWord.total CircleWord.reciprocal
    change chi p.q + (2 + (∑ _i : Fin 1, p.ρ)) / (2 * Real.sqrt p.q) = _
    rw [Fin.sum_univ_one]
  have h2 : p.a = chi p.q + p.r / fullTurn := by
    unfold Seed.a Seed.A Seed.σ
    ring
  have h3 : p.r / fullTurn = (2 + p.ρ) / (2 * Real.sqrt p.q) := by
    change (p.ρ + 2) * (π / Real.sqrt p.q) / (2 * π) = _
    field_simp
    ring
  rw [h1, h2, h3]

/-- The correction of `fromExit` in terms of the lifted logarithm and the derivative argument. -/
theorem exit_correction {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {p : Seed} (hp : p.good)
    {o : Opening} {N : Nest} (ho : o.a = e.lifted p.ρ s) (hu : o.usable N) {w : ℂ}
    (hw : w ∈ points N.outer.inside) :
    o.windowTerm N p.q p.b w - e.chartTerm p s (exitChart e s o w) =
      -p.A * (exitLog e s o N w).im - p.b * (exitLog e s o N w).re -
        chi p.q * exitArg e s o N w := by
  have hfp := exit_f_puncDisc hu hw
  have hQ : e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (exitChart e s o w) =
      logAt D (diskB s (e.inv s)) 0 0 (o.f w) := by
    rw [← exit_extQ_eq hf hfp.1, extQ, extDisc_of_ne _ hfp.2]
    rfl
  have him : (exitLog e s o N w).im =
      (logAt D (diskB s (e.inv s)) 0 0 (o.f w)).im - Opening.sameBranch N o.f o.a.w w := by
    unfold exitLog
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, add_zero, sub_zero]
  have hre : (exitLog e s o N w).re =
      (logAt D (diskB s (e.inv s)) 0 0 (o.f w)).re + s - Real.log ‖o.f w‖ := by
    unfold exitLog
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, sub_zero]
  have ha : p.a = 2 * chi p.q + p.A := rfl
  unfold Opening.windowTerm exitArg N25_6.exteriorPhase PlaneRay.chartTerm
  dsimp only
  rw [exit_strength hp ho, him, hre, hQ, ha]
  simp only [Seed.σ]
  ring

theorem exit_field {U : Window} {x : ExitPair U} {s : ℝ} {e : PlaneRay}
    (he : x.1.absolute s = e) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {p : Seed} (hp : p.good) {o : Opening} {N : Nest} (ho : o.a = e.lifted p.ρ s)
    (hu : o.usable N) :
    (o.fromExit N p s x).2 =
      pullAdd N.middle.inside (exitChart e s o)
        (fun w => -p.A * (exitLog e s o N w).im - p.b * (exitLog e s o N w).re -
          chi p.q * exitArg e s o N w) x.2 := by
  rw [N25_6.fromExit_field_absolute he]
  refine N4_6FieldRead.pullAdd_congr_on x.2 (fun _ _ => rfl) fun w hw => ?_
  exact exit_correction hf hp ho hu (N4_1.middle_subset_outer hu.2.1 hw)

/-- The derivative argument of the physical chart is continuous on any open part of the nest. -/
theorem exit_lift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest}
    (hu : o.usable N) {W : Set ℂ} (hW : IsOpen W) (hWN : W ⊆ points N.outer.inside) :
    DifferentiableOn ℂ (exitChart e s o) W ∧ Lift W (exitChart e s o) (exitArg e s o N) := by
  have hspec := N25_6.opening_sameBranch_specs o N hu
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hfd : DifferentiableOn ℂ o.f W := by
    intro w hw
    have hwH : 0 < w.im := exit_outer_subset hu.2.1 (hWN hw)
    have hne : w - star o.z ≠ 0 := fun h => by
      have he := congrArg Complex.im h
      simp at he
      linarith
    have h1 : DifferentiableAt ℂ (fun v => o.poleImage * (v - o.z) / (v - star o.z)) w := by
      refine DifferentiableAt.fun_div ?_ ?_ hne
      · fun_prop
      · fun_prop
    exact h1.differentiableWithinAt
  have hmaps : MapsTo (exitChart e s o) W (e.exterior s) := fun w hw =>
    exit_chart_mem hf hu (hWN hw)
  have hPd : DifferentiableOn ℂ (exitChart e s o) W :=
    (isConformalBijection_chart hf).1.comp hfd fun w hw => exit_f_puncDisc hu (hWN hw)
  have hcl : W ⊆ closure (points N.outer.inside) := hWN.trans subset_closure
  have hδ := hspec.1.1.mono hcl
  have hθ := hspec.2.1.mono hcl
  refine ⟨hPd, ((N25_6.continuousOn_exteriorPhase hf).comp hPd.continuousOn hmaps |>.sub
    (hδ.const_mul 2)).add hθ, fun w hw => ?_⟩
  have hB := N25_6.exteriorPhase_arg hf (hmaps hw)
  have hD : ArgOf (Opening.sameBranch N o.f o.a.w w) (e.jCoord s (exitChart e s o w)) := by
    rw [exit_jCoord hf hu (hWN hw)]
    exact hspec.1.2.2 w (hcl hw)
  have hjf : (fun w => e.jCoord s (exitChart e s o w)) =ᶠ[𝓝 w] o.f := by
    filter_upwards [hW.mem_nhds hw] with v hv
    exact exit_jCoord hf hu (hWN hv)
  have hT : ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w)
      (deriv (fun w => e.jCoord s (exitChart e s o w)) w) := by
    rw [hjf.deriv_eq]
    exact hspec.2.2.2 w (hcl hw)
  have hch := (hasDerivAt_jCoord hf (hmaps hw)).comp w
    ((hPd.differentiableAt (hW.mem_nhds hw)).hasDerivAt)
  have hchain : deriv (fun w => e.jCoord s (exitChart e s o w)) w =
      deriv (e.jCoord s) (exitChart e s o w) * deriv (exitChart e s o) w :=
    hch.deriv.trans
      (congrArg (· * deriv (exitChart e s o) w) (hasDerivAt_jCoord hf (hmaps hw)).deriv.symm)
  have h := N4_5X.argOf_mul (argOf_quotient hB (N4_5X.argOf_mul hD hD)) hT
  have hj : deriv (e.jCoord s) (exitChart e s o w) ≠ 0 := fun hz0 =>
    hT.1 (by rw [hchain, hz0, zero_mul])
  rw [hchain] at h
  have hval : (e.jCoord s (exitChart e s o w)) ^ 2 / deriv (e.jCoord s) (exitChart e s o w) /
      (e.jCoord s (exitChart e s o w) * e.jCoord s (exitChart e s o w)) *
      (deriv (e.jCoord s) (exitChart e s o w) * deriv (exitChart e s o) w) =
      deriv (exitChart e s o) w := by
    have := hD.1
    field_simp
  rw [hval] at h
  convert h using 1
  unfold exitArg
  ring

/-- At the tip of the nest the lifted logarithm is the logarithm of the tip at time `s`. -/
theorem exit_tendsto_log {e : PlaneRay} {s : ℝ} (ht : e.atTip s) (hη : e.η s ≠ 0)
    {o : Opening} {N : Nest} {p : Seed} (ho : o.a = e.lifted p.ρ s) (hu : o.usable N) :
    Tendsto (exitLog e s o N) (𝓝[points N.outer.inside] 0) (𝓝 (e.tipLog s)) := by
  have h0 := zero_mem_trace e s
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := ht.1
  have haw : o.a.w = -e.U s := by
    rw [ho]
    rfl
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hz0 : o.z ≠ 0 := fun he => by simp [he] at hz
  set ξ : ℂ := cis (-e.U s) with hξdef
  have hξ : ‖ξ‖ = 1 := by
    rw [hξdef, cis, Complex.norm_exp_ofReal_mul_I]
  have hinv : e.inv s (pt ξ) = pt (e.η s) := by
    have h := ht.2
    unfold cpt PlaneRay.w at h
    rwa [cis_neg_fracTurn] at h
  have hξc : pt ξ ∈ closure disc := by
    have : ξ ∈ closure D := by
      rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball (0 : ℂ) one_ne_zero,
        mem_closedBall_zero_iff, hξ]
    exact map_mem_closure OnePoint.continuous_coe this fun z hz => pt_mem_disc hz
  obtain ⟨L, hL, -⟩ := tendsto_logAt_diskB hf h0 hξ hη hinv
    (hf.1.2 (pt ξ) hξc)
  have hfat : ContinuousAt o.f 0 := by
    have hne : (0 : ℂ) - star o.z ≠ 0 := by
      rw [zero_sub, neg_ne_zero]
      exact star_ne_zero.2 hz0
    unfold Opening.f
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hne
  have hf0 : o.f 0 = ξ := by
    have hsz : star o.z ≠ 0 := star_ne_zero.2 hz0
    unfold Opening.f Opening.poleImage
    rw [hξdef, ← haw, zero_sub, zero_sub]
    field_simp
  have hfl : Tendsto o.f (𝓝[points N.outer.inside] 0) (𝓝[D] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hf0 ▸ hfat.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact exit_f_mem hu.1 (exit_outer_subset hu.2.1 hw)
  have hspec := (N25_6.opening_sameBranch_specs o N hu).1
  have h00 : (0 : ℂ) ∈ closure (points N.outer.inside) := by
    simpa using N4_1.cap_real_mem_closure hu.2.1.2.2.1
      (show (0 : ℝ) ∈ N.outer.flat from
        ⟨hu.2.1.2.2.1.1.le, hu.2.1.2.2.1.2.1.le⟩)
  have hδ : Tendsto (fun w => (Opening.sameBranch N o.f o.a.w w : ℂ))
      (𝓝[points N.outer.inside] 0) (𝓝 (o.a.w : ℂ)) := by
    have h := (hspec.1 0 h00).mono subset_closure
    have h' : Tendsto (Opening.sameBranch N o.f o.a.w) (𝓝[points N.outer.inside] 0)
        (𝓝 o.a.w) := by
      simpa only [hspec.2.1] using h.tendsto
    exact (Complex.continuous_ofReal.tendsto _).comp h'
  have hlog : Tendsto (fun w => ((Real.log ‖o.f w‖ : ℝ) : ℂ))
      (𝓝[points N.outer.inside] 0) (𝓝 0) := by
    have h1 : Tendsto (fun w => ‖o.f w‖) (𝓝[points N.outer.inside] 0) (𝓝 1) := by
      have := (hf0 ▸ hfat.tendsto.mono_left
        (nhdsWithin_le_nhds (s := points N.outer.inside))).norm
      rwa [hξ] at this
    have h2 := h1.log one_ne_zero
    rw [Real.log_one] at h2
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  have hsum := (((hL.comp hfl).add_const (s : ℂ)).sub hlog).sub (hδ.mul_const I)
  have hlim : limUnder (𝓝[D] ξ) (logAt D (diskB s (e.inv s)) 0 0) = L := by
    haveI : NeBot (𝓝[D] ξ) := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball (0 : ℂ) one_ne_zero,
        mem_closedBall_zero_iff, hξ]
    exact hL.limUnder_eq
  have htip : e.tipLog s = L + s - 0 - (o.a.w : ℂ) * I := by
    rw [tipLog_eq, ← hξdef, hlim, haw]
    push_cast
    ring
  rw [htip]
  exact hsum

end IGBlueprint.Lib.N27_5
