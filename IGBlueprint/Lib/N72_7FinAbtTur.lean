import IGBlueprint.Lib.N72_7FinAbtCht

/-!
# Node 72.7, `AbtField`: the passage field in the chart, with its turns

`turn_one`, `turn_two`: with the calibrated argument the two numbers of full turns of `Abf.field_id` are `0` and `-1`. `field_full`: the passage field on the whole half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverLog_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (mE passageField)
open IGBlueprint.Lib.N72_0Fin.Ltc (Us norm_inv pts_Us dom_sub)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq padd_cont)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_eq_arg)
open IGBlueprint.Lib.N72_7Fin.Abf

variable {W : Angle} {v : ℝ≥0} {p : ConeProfile} {x : DiskPair} {y ρ : ℝ} {f : SphereMap}

/-- The logarithm of the derivative at the centre. -/
theorem ld_zero (hA : AllGen W) : logDeriv D (radialInv W v) (-(v : ℝ)) 0 = ((-(v:ℝ) : ℝ) : ℂ) := by
  have hn := norm_inv (T := v) hA
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf hn
  have hd : DifferentiableOn ℂ (radialInv W v) D := hd
  have hb : InjOn (radialInv W v) D := hb.injOn
  have hne : ∀ w ∈ D, deriv (radialInv W v) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb hw
  have h0 : deriv (radialInv W v) 0 = Complex.exp ((-(v:ℝ) : ℝ) : ℂ) := hn.2.2.trans (Complex.ofReal_exp _)
  exact (N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0).2.1

theorem lr_zero (hA : AllGen W) : logRatio D (radialInv W v) (-(v : ℝ)) 0 = ((-(v:ℝ) : ℝ) : ℂ) := by
  have h := ls_zero (v := v) hA
  unfold ls at h
  rw [← ld_zero hA]; exact (sub_eq_zero.1 h).symm

/-- The two choices of the logarithm agree. -/
theorem log_eq (hA : AllGen W) : ∀ ζ ∈ D, radialCoverLog W v ζ = logRatio D (radialInv W v) (-(v : ℝ)) ζ := by
  obtain ⟨c1, c2, c3⟩ := radialCoverLog_spec hA.cont (hA.gen0 v)
  obtain ⟨⟨l1, l2⟩, -⟩ := logs (v := v) hA
  have hn := norm_inv (T := v) hA
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h0 : deriv (radialInv W v) 0 = Complex.exp ((-(v:ℝ) : ℝ) : ℂ) := hn.2.2.trans (Complex.ofReal_exp _)
  intro ζ hζ
  have h := N51_3Fin.log_const (M := D) (convex_ball _ _).isPreconnected (F := fun ζ => radialCoverLog W v ζ - logRatio D (radialInv W v) (-(v : ℝ)) ζ)
    ((c1.mono subset_closure).sub l1.continuousOn) (fun z hz => by
      rw [Complex.exp_sub, c3 z (subset_closure hz)]
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0, hz0, lr_zero hA, h0, div_self (Complex.exp_ne_zero _)]
      · rw [ite_eq_right hz0, ← l2 z hz hz0, div_self (Complex.exp_ne_zero _)]) hζ h00
  simp only [c2, lr_zero hA] at h
  push_cast at h
  rw [sub_self] at h
  exact sub_eq_zero.1 h

/-- The lifted chart by the logarithm. -/
theorem cov_log (hA : AllGen W) {ξ : ℂ} (h : ξ ∈ H) : Complex.I * radialCoverInv W v ξ =
    logRatio D (radialInv W v) (-(v : ℝ)) (Complex.exp (Complex.I * ξ)) + Complex.I * ξ := by
  rw [← log_eq hA _ (exp_D h)]
  unfold radialCoverInv
  linear_combination (-(radialCoverLog W v (Complex.exp (Complex.I * ξ)))) * Complex.I_mul_I

/-- The chart hypothesis: `f` is `z ↦ -1/F (y + ρ mu z)`. -/
def Cht (W : Angle) (v : ℝ≥0) (y ρ : ℝ) (f : SphereMap) : Prop := ∀ z : ℂ, 0 ≤ z.im → radialCoverInv W v (yy y ρ z) ∈ H ∧ f (pt z) = pt (-(radialCoverInv W v (yy y ρ z))⁻¹)

theorem Cht.loc (h : Cht W v y ρ f) {z : ℂ} (hz : z ∈ H) : localCoord f z = -(radialCoverInv W v (yy y ρ z))⁻¹ := congrArg value (h z (up_sub hz)).2

theorem Cht.turn (h : Cht W v y ρ f) {z : ℂ} (hz : z ∈ H) : coverTurn (localCoord f z) = Complex.I * radialCoverInv W v (yy y ρ z) := by
  have := ne_of_H (h z (up_sub hz)).1
  rw [h.loc hz]; unfold coverTurn; field_simp

/-- **The first number of turns is zero.** -/
theorem turn_one (hA : AllGen W) (hρ : 0 < ρ) (h : Cht W v y ρ f) {z : ℂ} (hz : z ∈ H) :
    coverTurn (localCoord f z) = logRatio D (radialInv W v) (-(v:ℝ)) (ph y ρ z) + Complex.I * (y + ρ * mu z) := by
  rw [h.turn hz, cov_log hA (yy_H hρ hz)]; rfl

/-- The argument of `-1/w`. -/
theorem arg_ninv {w : ℂ} (hw : w ∈ H) : (-w⁻¹).arg = π - ar0 w := by
  have hw' : 0 < w.im := hw
  have h0 := ne_of_H hw
  have h1 : w.arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2; exact hw'.ne' this
  have h2 : (w⁻¹).im < 0 := by
    rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.2 hw') (Complex.normSq_pos.2 h0)
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, Complex.arg_inv, ite_eq_right h1, ar0_eq_arg hw'.le h0]; ring

/-- **The second number of turns is minus one.** -/
theorem turn_two (hA : AllGen W) (hρ : 0 < ρ) (h : Cht W v y ρ f) {z : ℂ} (hz : z ∈ H) :
    π / 2 - 2 * (localCoord f z).arg + (coverTurn (localCoord f z)).im + aa W v y ρ z =
      (logDeriv D (radialInv W v) (-(v:ℝ)) (ph y ρ z)).im + ta y ρ z - 2 * π := by
  have e1 := congrArg Complex.im (turn_one hA hρ h hz)
  rw [Complex.add_im] at e1
  have e2 : (Complex.I * ((y:ℂ) + ρ * mu z)).im = y + ρ * (mu z).re := by simp
  rw [e2] at e1
  have e3 : th W v (yy y ρ z) = (logDeriv D (radialInv W v) (-(v:ℝ)) (ph y ρ z)).im - (logRatio D (radialInv W v) (-(v:ℝ)) (ph y ρ z)).im := by
    unfold th ls; rw [Complex.sub_im]; rfl
  rw [e1, h.loc hz, arg_ninv (h z (up_sub hz)).1]
  unfold aa ta
  rw [e3]; ring

/-- **The passage field in the chart.** -/
theorem field_full (hK : 0 < p.K) (hA : AllGen x.1.W) (h : Near p x v y ρ f) (hπ : ρ ≤ π) (hc : Cht x.1.W v y ρ f) :
    passageField p x f (aa x.1.W v y ρ) =
      pullAdd hWin (ph y ρ) (ad p y ρ 0 (-1)) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) := by
  have hN := norm_inv (T := v) hA
  obtain ⟨⟨l1, -⟩, l2, -⟩ := logs_spec hN
  have l1 : DifferentiableOn ℂ (logRatio D (x.1.inv v) (-(v:ℝ))) D := l1
  have l2 : DifferentiableOn ℂ (logDeriv D (x.1.inv v) (-(v:ℝ))) D := l2
  obtain ⟨i1, i2⟩ := N46_3Fin.chart_conf hN
  have i1 : DifferentiableOn ℂ (x.1.inv v) D := i1
  have i3 : InjOn (x.1.inv v) D := i2.injOn
  have i4 : MapsTo (x.1.inv v) D D := fun z hz => by
    have h1 : x.1.inv v z ∈ points (Us x.1.W v) := i2.mapsTo hz
    rw [pts_Us hA] at h1; exact dom_sub hA h1
  have hD : points dWin = D := N46_1Noise.dpts
  have hφ : MapsTo (ph y ρ) H D := fun z hz => ph_D h.pos hz
  set C : ℂ → ℝ := fun z => p.circular.strength p.K * (logRatio D (x.1.inv v) (-(v:ℝ)) z).im - chi p.K * (logDeriv D (x.1.inv v) (-(v:ℝ)) z).im +
    -p.b * (logRatio D (x.1.inv v) (-(v:ℝ)) z).re with hC
  have cC : ContinuousOn C (points dWin) := by
    rw [hD]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l2.continuousOn))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn l1.continuousOn))
  rw [← hD] at i1 i3
  have i4' : MapsTo (x.1.inv v) (points dWin) (points dWin) := by rw [hD]; exact i4
  have cN : ContinuousOn (fun z => -C z) (points dWin) := cC.neg
  have e1 : -(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) = pullAdd dWin (x.1.inv v) (fun z => -C z) (-x.2) := by
    have h1 := N34_5FinDsk.pull_neg (h := x.2) i1 i3 i4' cN
    simp only [neg_neg] at h1
    exact h1.symm
  have hφ' : MapsTo (ph y ρ) (points hWin) (points dWin) := fun z hz => by rw [hD]; exact hφ hz
  have cad : ContinuousOn (ad p y ρ 0 (-1)) (points hWin) := by
    have cmu : ContinuousOn mu (points hWin) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hz)
    exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul (ta_lift h.pos).1)
  rw [e1, N4_6FieldCompose.pullAdd_comp i1 i3 i4' cN ph_diff (ph_inj h.pos hπ) hφ' cad, passage_eq]
  refine N14_1.pullAdd_congrOn (fun z hz => Near.val h hz) (fun z hz => ?_) _
  have h1 : coverTurn (localCoord f z) = logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z) + Complex.I * (y + ρ * mu z) := turn_one hA h.pos hc hz
  have h2 : π / 2 - 2 * (localCoord f z).arg + (coverTurn (localCoord f z)).im + aa x.1.W v y ρ z =
      (logDeriv D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).im + ta y ρ z - 2 * π := turn_two hA h.pos hc hz
  have h3 : (coverTurn (localCoord f z)).im = (logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).im + (y + ρ * (mu z).re) := by rw [h1]; simp
  have h4 : (coverTurn (localCoord f z)).re = (logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).re - ρ * (mu z).im := by rw [h1]; simp; ring
  show padd p f (aa x.1.W v y ρ) z = -C (ph y ρ z) + ad p y ρ 0 (-1) z
  unfold padd ad
  simp only [hC]
  rw [h2, h3, h4, N72_5Fin.chi_dual' hK]
  push_cast
  ring

end IGBlueprint.Lib.N72_7Fin.Abt
