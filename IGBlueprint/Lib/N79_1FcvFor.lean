import IGBlueprint.Lib.N79_1FcvAsm
import IGBlueprint.Lib.N79_1FbiArc
import IGBlueprint.Lib.N79_1FbiCov
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N66_3FinArc

/-!
# `HeightStep` of 79.1, part 4: the two means in the cover

`line_eq`: `lineMean` at a point of the outside, in the cover of the first line at the time 1 and of the second line at the time `a`. `surv_eq`: the survivor mean in the
cover of the disc. `argz`: the argument of the derivative of the inverse cover map of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fbi
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N79_1F
open RadSew

/-! ### The lines -/

/-- The chart term in the cover. -/
theorem chartTerm_cover {e : PlaneRay} (hg : e.generated) (p : Seed) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    e.chartTerm p s (cexp (Psi e s y)) = (p.A + p.σ) * ((Psi e s y).im + y.re) + p.b * ((Psi e s y).re - y.im) + p.σ * Lam e s (y, y) - π * p.σ / 2 := by
  obtain ⟨h1, h2⟩ := N29_8Fin.logs_cover hg s hy
  unfold PlaneRay.chartTerm
  rw [h2]
  simp only
  rw [h1]
  have h3 : (Psi e s y - s + I * y).im = (Psi e s y).im + y.re := by simp
  have h4 : (Psi e s y - s + I * y).re = (Psi e s y).re - s - y.im := by simp; ring
  rw [h3, h4]
  unfold Seed.a
  ring

variable {p : PairParameters} {v : ℝ} {k : Smp p}

/-- The slope of the singular part. -/
def slo (p : PairParameters) : ℝ := (ps p).A + (ps p).σ

theorem slo_eq (p : PairParameters) : slo p = (ps p).r / (2 * π) := by unfold slo Seed.A fullTurn; ring

/-- **The mean of the second line in the covers.** -/
theorem line_eq (hq : 0 < p.q) (h1 : (one p k).generated) (h2 : (two p k).generated) {i j : ℤ} {a x : ℝ} {ζ G z : ℂ} (hch : chart p v k z = cexp (Psi (one p k) 1 ζ)) (hζ : 0 < ζ.im) (hG : 0 < G.im)
    (hx : ζ.re = x + off p v k) (he : Psi (two p k) a G = deck (-(j - i)) (Psi (one p k) 1 ζ)) :
    lineMean p v k i j a z = ((two p k).lifted (ps p).ρ a).harmonic (ps p).q (ps p).C (cexp (I * G)) +
      slo p * (G.re - x) + (ps p).σ * (Lam (two p k) a (G, G) - Lam (one p k) 1 (ζ, ζ)) := by
  have hz : cexp (Psi (one p k) 1 ζ) = cexp (Psi (two p k) a G) := by rw [he, N29_5Fin.exp_deck]
  obtain ⟨m1, m2⟩ := N29_8Fin.ext_Psi h2 a hG
  have hm : ((two p k).addIndex j).mean (ps p) a (cexp (Psi (two p k) a G)) =
      ((two p k).lifted (ps p).ρ a).harmonic (ps p).q (ps p).C (cexp (I * G)) + (two p k).chartTerm (ps p) a (cexp (Psi (two p k) a G)) + j * (ps p).r := by
    have : ((two p k).addIndex j).mean (ps p) a (cexp (Psi (two p k) a G)) = ((two p k).addIndex j).extMean (ps p) a (cexp (Psi (two p k) a G)) := if_pos m1
    rw [this, N26_1Fin.extMean_addIndex _ _ (p := ps p) hq]
    unfold PlaneRay.extMean
    rw [m2]
  have hb : (ps p).b = 0 := rfl
  have hct : (one p k).chartTerm (ps p) 1 (cexp (Psi (two p k) a G)) = _ := hz ▸ chartTerm_cover h1 (ps p) 1 hζ
  unfold lineMean
  rw [hch, hz, hm, hct, chartTerm_cover h2 (ps p) a hG, hb, he, hx, off_eq p v k i, show ∀ (m : ℤ) (w : ℂ), (deck m w).im = w.im + 2 * π * m from fun m w => by simp [deck, fullTurn]]
  have hs := slo_eq p
  unfold slo at hs ⊢
  rw [hs]
  push_cast
  field_simp
  ring

/-! ### The path -/

variable {W : Angle} {t : ℝ≥0}

/-- The logarithm of the derivative of the chart, along the trajectory which ends at `w`. -/
def dv (W : Angle) (t : ℝ≥0) (w : ℂ) : ℂ := ∫ u in (0 : ℝ)..t, N21_1Pair.radialDerivFactor (traj W t w u * cis (-W u.toNNReal))

theorem dv_eq (hW : Continuous W) {w : ℂ} (hw : w ∈ D) : IGBlueprint.logDeriv (radialDomain W t) (radialMap W t) t (radialInv W t w) = dv W t w := by
  have hcW := contW hW t
  obtain ⟨hdom, hmap⟩ := radialInv_spec hcW hw
  obtain ⟨h1, h2⟩ := traj_spec hcW hw
  have hfac : ∀ u ∈ uIcc (0 : ℝ) t, N21_1Pair.radialImageFactor W u (radialInv W t w) = traj W t w u * cis (-W u.toNNReal) := fun u hu => by
    rw [uIcc_of_le t.coe_nonneg] at hu
    unfold N21_1Pair.radialImageFactor
    rw [radialInv_eq_of_solOn hcW hw h2 h1, N21_3.radialMap_toNNReal (diskSol_of_solOn h2) hu]
  rw [N21_1Pair.radialMap_logDeriv_integral hcW hdom]
  exact intervalIntegral.integral_congr fun u hu => congrArg N21_1Pair.radialDerivFactor (hfac u hu)

theorem dv_spec (hW : Continuous W) : ContinuousOn (dv W t) D ∧ dv W t 0 = ((t : ℝ) : ℂ) ∧ ∀ w ∈ D, cexp (-dv W t w) = deriv (radialInv W t) w := by
  have hcW := contW hW t
  obtain ⟨a1, a2, a3⟩ := N21_1Pair.radialMap_logDeriv_spec hcW
  have hd := radialInv_differentiableOn hcW
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · refine (a1.continuousOn.comp hd.continuousOn fun w hw => (radialInv_spec hcW hw).1).congr fun w hw => ?_
    exact (dv_eq hW hw).symm
  · rw [← dv_eq hW (mem_ball_self one_pos), radialInv_zero hcW, a2]
  · obtain ⟨b1, b2⟩ := radialInv_spec hcW hw
    rw [← dv_eq hW hw, Complex.exp_neg, a3 _ b1]
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdm : DifferentiableAt ℂ (radialMap W t) (radialInv W t w) := by
      refine differentiableAt_of_deriv_ne_zero ?_
      rw [← a3 _ b1]; exact Complex.exp_ne_zero _
    have h2 := (hdm.hasDerivAt.comp w h1).congr_of_eventuallyEq (f₁ := id)
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u hu => (radialInv_spec hcW hu).2.symm)
    exact inv_eq_of_mul_eq_one_right (h2.unique (hasDerivAt_id w))

/-- The argument of the derivative of the inverse cover map. -/
def argz (W : Angle) (t : ℝ≥0) (x : ℂ) : ℝ := (trajInt W t (cexp (I * x))).im - (dv W t (cexp (I * x))).im

theorem cover_eq (hW : Continuous W) (hg : diskGenerated W t) {x : ℂ} (hx : x ∈ H) :
    radialCoverInv W t x = x + I * trajInt W t (cexp (I * x)) := by
  unfold N23_1.radialCoverInv
  rw [coverLog_eq hW hg _ (N23_1Fin.exp_mem_D_iff.2 hx)]
  ring

theorem cover_re (hW : Continuous W) (hg : diskGenerated W t) {x : ℂ} (hx : x ∈ H) :
    (radialCoverInv W t x).re = x.re - (trajInt W t (cexp (I * x))).im := by
  rw [cover_eq hW hg hx]; simp; ring

theorem argz_cont (hW : Continuous W) : ContinuousOn (argz W t) H := by
  have he : ContinuousOn (fun x : ℂ => cexp (I * x)) H := by fun_prop
  have hm : MapsTo (fun x : ℂ => cexp (I * x)) H D := fun x hx => N23_1Fin.exp_mem_D_iff.2 hx
  exact (Complex.continuous_im.comp_continuousOn ((trajInt_continuousOn (contW hW t)).comp he hm)).sub
    (Complex.continuous_im.comp_continuousOn ((dv_spec hW).1.comp he hm))

theorem argz_arg (hW : Continuous W) (hg : diskGenerated W t) {x : ℂ} (hx : x ∈ H) : ArgOf (argz W t x) (deriv (radialCoverInv W t) x) := by
  have hcW := contW hW t
  obtain ⟨-, hd, -, -, -, he, -⟩ := radialCoverInv_spec hW hg
  have hw : cexp (I * x) ∈ D := N23_1Fin.exp_mem_D_iff.2 hx
  have h1 := (hd.differentiableAt (H_open.mem_nhds hx)).hasDerivAt
  have h2 := (h1.const_mul I).cexp
  have h3 : HasDerivAt (fun x : ℂ => cexp (I * x)) (cexp (I * x) * I) x := by simpa using ((hasDerivAt_id x).const_mul I).cexp
  have h4 := (((radialInv_differentiableOn hcW).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.comp x h3).congr_of_eventuallyEq
    (f₁ := fun x => cexp (I * radialCoverInv W t x)) (eventuallyEq_of_mem (H_open.mem_nhds hx) fun u hu => he u (le_of_lt hu))
  have h5 := h2.unique h4
  have hinv : cexp (I * radialCoverInv W t x) = cexp (I * x) * cexp (-trajInt W t (cexp (I * x))) := by
    rw [cover_eq hW hg hx, ← Complex.exp_add]
    congr 1
    linear_combination (trajInt W t (cexp (I * x))) * Complex.I_mul_I
  rw [hinv, ← (dv_spec hW).2.2 _ hw] at h5
  have h6 : deriv (radialCoverInv W t) x = cexp (trajInt W t (cexp (I * x)) - dv W t (cexp (I * x))) := by
    have e1 := Complex.exp_ne_zero (I * x)
    have h7 : cexp (-trajInt W t (cexp (I * x))) * deriv (radialCoverInv W t) x = cexp (-dv W t (cexp (I * x))) := by
      have h8 : (cexp (I * x) * I) * (cexp (-trajInt W t (cexp (I * x))) * deriv (radialCoverInv W t) x) = (cexp (I * x) * I) * cexp (-dv W t (cexp (I * x))) := by
        linear_combination h5
      exact mul_left_cancel₀ (mul_ne_zero e1 I_ne_zero) h8
    rw [show trajInt W t (cexp (I * x)) - dv W t (cexp (I * x)) = trajInt W t (cexp (I * x)) + -dv W t (cexp (I * x)) by ring, Complex.exp_add, ← h7,
      ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [h6]
  have := N66_3Fin.argExp (trajInt W t (cexp (I * x)) - dv W t (cexp (I * x)))
  rwa [Complex.sub_im] at this

theorem argz_high (hW : Continuous W) : ∃ R > 0, ∀ x : ℂ, R ≤ x.im → |argz W t x| < 1 := by
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hc : ContinuousAt (fun w => (trajInt W t w).im - (dv W t w).im) 0 :=
    (Complex.continuous_im.continuousAt.comp ((trajInt_continuousOn (contW hW t)).continuousAt (isOpen_ball.mem_nhds h0))).sub
      (Complex.continuous_im.continuousAt.comp ((dv_spec hW).1.continuousAt (isOpen_ball.mem_nhds h0)))
  have hz : (trajInt W t 0).im - (dv W t 0).im = 0 := by rw [trajInt_zero (contW hW t), (dv_spec hW).2.1, sub_self]
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨max 1 (1 - Real.log r), lt_max_of_lt_left one_pos, fun x hx => ?_⟩
  have h1 := hb (show dist (cexp (I * x)) 0 < r by
    rw [dist_zero_right, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]
    have : (I * x).re = -x.im := by simp
    rw [this]; linarith [(le_max_right 1 (1 - Real.log r)).trans hx])
  rw [hz, Real.dist_eq, sub_zero] at h1
  exact h1

/-- **The survivor mean in the cover.** -/
theorem surv_eq {r : Radial} (hW : Continuous r.W) (hg : diskGenerated r.W t) (w v α β q C : ℝ) {x : ℂ} (hx : x ∈ H) :
    r.survivorMean (forceWord w v α β) q 0 C t (r.inv t (cexp (I * x))) =
      (wrd (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) α β).harmonic q C (cexp (I * x)) +
        (2 + (α + 2 + β)) / (2 * Real.sqrt q) * (x.re - (radialCoverInv r.W t x).re) + chi q * argz r.W t x := by
  rw [mean_inv hW _ q C t (N23_1Fin.exp_mem_D_iff.2 hx), cut_wrd, cover_re hW hg hx]
  have : (forceWord w v α β).strength q = chi q + (2 + (α + 2 + β)) / (2 * Real.sqrt q) := wrd_strength q v v w v α β
  rw [this]
  unfold argz dv
  ring

end IGBlueprint.Lib.N79_1Fcv
