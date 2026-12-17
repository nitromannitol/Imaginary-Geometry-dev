import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N29_1Aligned

set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- Changing the initial driver on a fixed reciprocal opening changes the regular correction
by a constant linear in the driver. -/
theorem correction_of_fixed_opening (w v ρ q b : ℝ) (z : ℂ) (R x : ℝ)
    (hR : 0 < R) (hz : 8 * R < z.im) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (3 * R)) :
    (PlaneTurn.before w v ρ z R x).correction q b u =
      (PlaneTurn.before 0 0 ρ z R x).correction q b u + (2 + ρ) / (2 * Real.sqrt q) * w := by
  let o := PlaneTurn.before w v ρ z R x
  let o₀ := PlaneTurn.before 0 0 ρ z R x
  let B := ball (0 : ℂ) (3 * R)
  let a := (w : ℂ) * Complex.I
  have hB : IsPreconnected B := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ B := mem_ball_self (by positivity)
  have hrot : o.f = fun t => Complex.exp a * o₀.f t := by
    funext t
    change (PlaneTurn.before w v ρ z R x).f t = Complex.exp a * (PlaneTurn.before 0 0 ρ z R x).f t
    rw [PlaneTurn.f_apply, PlaneTurn.f_apply]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    dsimp only [a]
    ring
  have hdrot : deriv o.f = fun t => Complex.exp a * deriv o₀.f t := by
    rw [hrot, deriv_const_mul_field']
  have hn : ‖deriv o.f 0‖ = ‖deriv o₀.f 0‖ := by
    rw [hdrot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨⟨g, hg⟩, ⟨d, hd⟩⟩ := PlaneTurn.logsExist 0 0 ρ z R x hR hz
  have hg₀ : EqOn o₀.lift g B := PlaneTurn.logAt_unique hB h0 hg
  have hd₀ : EqOn o₀.dlift d B := PlaneTurn.logAt_unique hB h0 hd
  have hg' : DifferentiableOn ℂ (fun t => g t + a) B ∧ g 0 + a = (o.a.w : ℂ) * Complex.I ∧
      ∀ t ∈ B, Complex.exp (g t + a) = o.f t := by
    refine ⟨hg.1.add_const _, ?_, fun t ht => ?_⟩
    · rw [hg.2.1]
      simp [o, a, PlaneTurn.before, CircleWord.reciprocal]
    · rw [Complex.exp_add, hg.2.2 t ht, hrot, mul_comm]
  have hd' : DifferentiableOn ℂ (fun t => d t + a) B ∧
      d 0 + a = (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * Complex.I ∧
      ∀ t ∈ B, Complex.exp (d t + a) = deriv o.f t := by
    refine ⟨hd.1.add_const _, ?_, fun t ht => ?_⟩
    · have hd0' : d 0 = (Real.log ‖deriv o₀.f 0‖ : ℂ) + ((π : ℂ) / 2) * Complex.I := by
        have hd0 := hd.2.1
        change d 0 = (Real.log ‖deriv o₀.f 0‖ : ℂ) +
          (((0 : ℝ) : ℂ) + (π : ℂ) / 2) * Complex.I at hd0
        simpa only [Complex.ofReal_zero, zero_add] using hd0
      rw [hd0', hn]
      change _ + (w : ℂ) * Complex.I = _ + ((w : ℂ) + (π : ℂ) / 2) * Complex.I
      ring
    · rw [Complex.exp_add, hd.2.2 t ht, hdrot, mul_comm]
  have hg_w : EqOn o.lift (fun t => g t + a) B := PlaneTurn.logAt_unique hB h0 hg'
  have hd_w : EqOn o.dlift (fun t => d t + a) B := PlaneTurn.logAt_unique hB h0 hd'
  have hstrength : o.a.strength q = chi q + (2 + ρ) / (2 * Real.sqrt q) := by
    unfold CircleWord.strength
    rw [PlaneTurn.total_reciprocal]
  have hstrength₀ : o₀.a.strength q = chi q + (2 + ρ) / (2 * Real.sqrt q) := by
    unfold CircleWord.strength
    rw [PlaneTurn.total_reciprocal]
  change o.correction q b u = o₀.correction q b u + _
  rw [Opening.correction, Opening.correction, hg_w hu, hd_w hu, hg₀ hu, hd₀ hu, hstrength, hstrength₀]
  simp [a, Complex.mul_im, Complex.mul_re]
  ring

/-- The actual first chart change in the alignment test is Borel on generated rays. -/
theorem measurable_exterior_pullback (p : Seed) :
    Measurable (fun y : PlaneField × {e : PlaneRay // e.generated} =>
      pullAdd punctured (localCoord (y.2.1.inv 0))
        (fun w => -y.2.1.chartTerm p 0 (localCoord (y.2.1.inv 0) w)) y.1) := by
  obtain ⟨F, G, hF, hG, he⟩ := exists_measurable_exteriorChartCorrection p
  refine measurable_pullAdd_chartFamily (Ω := {e : PlaneRay // e.generated}) (U := ⊤) (V := punctured)
    (fun e => localCoord (e.1.inv 0)) (fun e w => -e.1.chartTerm p 0 (localCoord (e.1.inv 0) w))
    (fun e => ?_) (fun e => ?_) (fun _ => mapsTo_univ _ _)
    (fun w hw => ?_) (fun e => ?_) (fun w hw => ?_)
  · rw [PlaneTurn.points_punctured]
    exact (N21_3.isConformalBijection_chart (N24_5Ray.atTip_of_generated e.2 0).1).1
  · rw [PlaneTurn.points_punctured]
    exact (N21_3.isConformalBijection_chart (N24_5Ray.atTip_of_generated e.2 0).1).2.injOn
  · have eh : (fun e : {e : PlaneRay // e.generated} => localCoord (e.1.inv 0) w) = fun e => F e.1 w :=
      funext fun e => ((he e.1 e.2).1 hw).symm
    rw [eh]
    exact ((measurable_pi_apply w).comp hF).comp measurable_subtype_coe
  · have hf := (N24_5Ray.atTip_of_generated e.2 0).1
    rw [PlaneTurn.points_punctured]
    have hc := N21_3.isConformalBijection_chart hf
    exact ((PlaneTurn.continuousOn_chartTerm hf p).comp hc.1.continuousOn hc.2.mapsTo).neg
  · have eh : (fun e : {e : PlaneRay // e.generated} => -e.1.chartTerm p 0 (localCoord (e.1.inv 0) w)) =
          fun e => G e.1 w := funext fun e => ((he e.1 e.2).2 hw).symm
    rw [eh]
    exact ((measurable_pi_apply w).comp hG).comp measurable_subtype_coe

/-- The actual second chart change in the alignment test is Borel for each fixed cap and target. -/
theorem measurable_inner_pullback_fixed (p : Seed) (z : ℂ) (R x : ℝ)
    (hR : 0 < R) (hz : 8 * R < z.im) :
    Measurable (fun y : Fld punctured × (ℝ × ℝ) =>
      let o := PlaneTurn.before y.2.1 y.2.2 p.ρ z R x
      pullAdd (hCap (2 * R)) o.f (o.correction p.q p.b) y.1) := by
  let o := fun a : ℝ × ℝ => PlaneTurn.before a.1 a.2 p.ρ z R x
  have hgeom (a : ℝ × ℝ) := PlaneTurn.opening_chart a.1 a.2 p.ρ z R x hR hz
  have hsub : points (hCap (2 * R)) ⊆ ball (0 : ℂ) (3 * R) := by
    intro y hy
    exact mem_ball_zero_iff.2 ((PlaneTurn.mem_of_points_hCap hy).2.trans (by linarith))
  refine measurable_pullAdd_chartFamily (fun a => (o a).f) (fun a => (o a).correction p.q p.b)
    (fun a => (hgeom a).1) (fun a => (hgeom a).2.1) (fun a => (hgeom a).2.2) (fun u _ => ?_)
    (fun a => (PlaneTurn.continuousOn_correction a.1 a.2 p.ρ z R x hR hz p.q p.b).mono hsub)
    (fun u hu => ?_)
  · simp only [o, PlaneTurn.f_apply]
    exact ((((Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul_const _)).mul_const _).div_const _).mul_const _).div_const _
  · have he : (fun a => (o a).correction p.q p.b u) = fun a : ℝ × ℝ =>
        (PlaneTurn.before 0 0 p.ρ z R x).correction p.q p.b u +
        (2 + p.ρ) / (2 * Real.sqrt p.q) * a.1 :=
      funext fun a => correction_of_fixed_opening a.1 a.2 p.ρ p.q p.b z R x hR hz (hsub hu)
    rw [he]
    exact measurable_const.add (measurable_fst.const_mul _)

end IGBlueprint.Lib.N29_2
