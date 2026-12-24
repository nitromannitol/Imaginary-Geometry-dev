import IGBlueprint.Lib.N72_7FinFnrDefs
import IGBlueprint.Lib.N72_7FinFnrLap
import IGBlueprint.Lib.N72_5FinFeq

/-!
# Node 72.7, `NearStep`: the field

`pass_eq`: the passage field in the chart of the picture is the field after the collision in turns, if the argument of the chart is the one of the two real logarithms.
This is where the sheet comes from: another choice of the argument, by a full turn, gives another height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em)
open IGBlueprint.Lib.N72_5Fin (passageField pa_rule chi_dual')
open IGBlueprint.Lib.N4_6FieldCompose (integrable_mul_test)
open QuantumZipper (H Hbar)

theorem pa_minus {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) {b : ℂ → ℝ}
    (hb : ContinuousOn b (points V)) (h : Fld U) : -(pullAdd V f b h) = pullAdd V f (fun z => -b z) (-h) := by
  obtain ⟨P, hP⟩ := pa_rule hd hi hm
  refine N25_2.fld_ext fun φ => ?_
  rw [hP (fun z => -b z) hb.neg]
  show -(pullAdd V f b h φ) = -(h (P φ)) + _
  rw [hP b hb]
  have : (∫ z, -b z * φ z) = -∫ z, b z * φ z := by rw [← integral_neg]; congr 1; funext z; ring
  rw [this]; ring

variable {W : Angle} {T : ℝ≥0}

/-- The logarithm of the point, from the lifted chart. -/
theorem turn_em (g : AllGen W) {z : ℂ} (hz : z ∈ H) : coverTurn (Fm W T z) = Complex.I * (W T + 2 * π * z) + lr W T (om W T z) := by
  have h1 : coverTurn (Fm W T z) = Complex.I * N72_3Fin.Lap.em W T z := by
    unfold coverTurn Fm
    rw [div_neg, div_inv_eq_mul]; ring
  have h2 : Complex.exp (Complex.I * (W T + 2 * π * z)) = om W T z := by
    unfold om cis; rw [← Complex.exp_add]; congr 1; ring
  have h3 : N72_3Fin.Lap.em W T z = (W T + 2 * π * z) - Complex.I * N23_1.radialCoverLog W T (om W T z) := by
    unfold N72_3Fin.Lap.em N23_1.radialCoverInv; rw [h2]
  rw [h1, h3, ← N45_1Fin.logRatio_cover g T (om_mem hz)]
  show _ = _ + logRatio D (radialInv W T) (-(T : ℝ)) (om W T z)
  linear_combination -(logRatio D (radialInv W T) (-(T : ℝ)) (om W T z)) * Complex.I_sq

/-- **The passage field in the chart of the picture.** -/
theorem pass_eq {p : ConeProfile} (hK : 0 < p.K) {x : DiskPair} (g : AllGen x.1.W) {f : SphereMap} {a e : ℂ → ℝ} {ζ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ζ H)
    (h2 : InjOn (fun y => om x.1.W T (ζ y)) H) (h3 : MapsTo ζ H H) (he : ContinuousOn e H)
    (hG : ∀ y ∈ H, localCoord f y = Fm x.1.W T (ζ y)) (hF : ∀ y ∈ H, localCoord (coneProjection ∘ f) y = radialInv x.1.W T (om x.1.W T (ζ y)))
    (ha : ∀ y ∈ H, a y = 2 * (Fm x.1.W T (ζ y)).arg + mm x.1.W T (ζ y) + e y) :
    passageField p x f a = rootField p (x.1.W T) (x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) T x.2) ζ e := by
  have g0 := g.gen0 T
  have q0 : points hWin = H := N72_5Fin.ptsH
  have q1 : points dWin = D := N33_1Fin.points_dWin
  have qi : InjOn (radialInv x.1.W T) (points dWin) := by rw [q1]; exact g0.2.2.1.injOn
  have qd : DifferentiableOn ℂ (radialInv x.1.W T) (points dWin) := by rw [q1]; exact g0.2.1
  have qm : MapsTo (radialInv x.1.W T) (points dWin) (points dWin) := by
    rw [q1]; intro z hz
    exact RadSew.radialDomain_subset_D (g0.2.2.1.mapsTo hz)
  set S := p.circular.strength p.K with hS
  set ρ : ℂ → ℝ := fun z => S * (lr x.1.W T z).im - chi p.K * (ld x.1.W T z).im + -p.b * (lr x.1.W T z).re with hρ
  have c1 := (lr_spec (T := T) g).1.continuousOn
  have c2 := (ld_spec (T := T) g).1.continuousOn
  have hρc : ContinuousOn ρ (points dWin) := by
    rw [q1]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1)).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))
  have e1 : x.1.rechart S (chi p.K) (-p.b) T x.2 = pullAdd dWin (radialInv x.1.W T) ρ x.2 := rfl
  have hζ := h1.continuousOn
  have hcc : ContinuousOn (fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + S) * (x.1.W T + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y) H :=
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hζ))))).sub
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζ)))).sub (continuousOn_const.mul he)
  have hcom := N4_6FieldCompose.pullAdd_comp (W := hWin) qd qi qm hρc.neg (g := fun y => om x.1.W T (ζ y)) (by rw [q0]; exact om_diff.comp_differentiableOn h1) (by rw [q0]; exact h2)
    (by rw [q0, q1]; exact fun y hy => om_mem (h3 hy)) (b := fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + S) * (x.1.W T + 2 * π * (ζ y).re) - p.b * (2 * π * (ζ y).im) - chi (dual p.K) * e y)
    (by rw [q0]; exact hcc) (-x.2)
  unfold rootField
  rw [e1, pa_minus qd qi qm hρc]
  refine Eq.trans ?_ hcom.symm
  unfold passageField
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · rw [q0] at hy; exact hF y hy
  · rw [q0] at hy
    have k1 := turn_em (T := T) g (h3 hy)
    have k2 : (coverTurn (Fm x.1.W T (ζ y))).im = x.1.W T + 2 * π * (ζ y).re + (lr x.1.W T (om x.1.W T (ζ y))).im := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    have k3 : (coverTurn (Fm x.1.W T (ζ y))).re = -(2 * π * (ζ y).im) + (lr x.1.W T (om x.1.W T (ζ y))).re := by
      rw [k1]; simp [Complex.mul_re, Complex.mul_im]
    dsimp only
    rw [hG y hy, ha y hy, k2, k3, hρ]
    unfold mm period
    rw [Complex.sub_im]
    dsimp only [Pi.neg_apply]
    have k4 := chi_dual' hK
    rw [show chi p.K = -chi (dual p.K) by rw [k4, neg_neg]]
    ring

end IGBlueprint.Lib.N72_7Fin.Fnr
