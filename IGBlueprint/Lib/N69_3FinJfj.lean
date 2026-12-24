import IGBlueprint.Lib.N69_3FinJfi

/-!
# Node 69.3, `JunctStep`: the field at the closing of a copy and at the source of the next one

**`end_field`**: the closing, in the chart `chF`. **`start_field`**, `start_field_last`: the source, in the charts `chG` and `chI`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip sigma_H)
open IGBlueprint.Lib.N33_1FinBd (coord_target)
open IGBlueprint.Lib.N62_6Fin.QC (chF chG chI cap_H)
open IGBlueprint.Lib.N69_2Fin (gapV clsV turnV ofV alp Rm_coord Rm_mob mob_conf alp_lift)

variable {a : Arrival} {i : ℕ} {s : Side} {W r : ℝ}

theorem ne_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have : 0 < z.im := hz
  rw [h] at this; exact lt_irrefl _ this

theorem add_H {z : ℂ} (hz : z ∈ H) (x : ℝ) : z + (x : ℂ) ∈ H := (N27_3K4.add_mem x).2 hz

/-- The map of a copy, seen from a side, in coordinates. -/
theorem sgR_mid (hi : i ≠ a.index.natAbs) (hg : gapV a i ≠ 0) {w : ℂ} (hw : w ∈ H) (hW : s.sign * gapV a i = -W) :
    sgR s (localCoord (Rm a i)) w = (-W : ℂ) * w / (-W + w) + ((s.sign * srcV a i : ℝ) : ℂ) := by
  cases s
  · have e : gapV a i = W := by have : (-1:ℝ) * gapV a i = -W := hW; linarith
    show -star (localCoord (Rm a i) (-star w)) = _
    rw [Rm_coord hg (sigma_H hw), ite_eq_right hi, coord_target (sigma_H hw), e]
    have c1 : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
    rw [star_add, star_div₀, star_mul', star_add, star_neg, star_star, c1, c1, show Side.left.sign = (-1:ℝ) from rfl]
    have h1 : (W:ℂ) + -w ≠ 0 := fun h => ne_of_H (add_H hw (-W)) (by push_cast; linear_combination -h)
    have h2 : (-W:ℂ) + w ≠ 0 := fun h => h1 (by linear_combination -h)
    push_cast; field_simp; ring
  · have e : gapV a i = -W := by have : (1:ℝ) * gapV a i = -W := hW; linarith
    show localCoord (Rm a i) w = _
    rw [Rm_coord hg hw, ite_eq_right hi, coord_target hw, e, show Side.right.sign = (1:ℝ) from rfl, one_mul]
    push_cast; rfl

/-- The argument of a copy, seen from a side: `w - W` is a negative multiple of an inverse. -/
theorem sgA_mid (hi : i ≠ a.index.natAbs) (hW0 : 0 < W) (hW : s.sign * gapV a i = -W) {w z : ℂ} (hz : z ∈ H) {c : ℝ} (hc : 0 < c)
    (hw : -(W:ℂ) + w = (c:ℂ) * -z⁻¹) : sgA s (alp a i) w = 2 * z.arg + s.sign * (2 * π * turnV a i) := by
  have hJ : -z⁻¹ ∈ H := N67_1Fin.inv_up hz
  cases s
  · have e : gapV a i = W := by have : (-1:ℝ) * gapV a i = -W := hW; linarith
    show -((if i = a.index.natAbs then 0 else -2 * ((-star w + (gapV a i:ℂ)).arg - if gapV a i < 0 then π else 0)) + fullTurn * turnV a i) = _
    rw [ite_eq_right hi, e, ite_eq_right (not_lt.2 hW0.le)]
    have h1 : -star w + (W:ℂ) = (c:ℂ) * conj (z⁻¹) := by
      have h2 := congrArg (fun x : ℂ => -conj x) hw
      simp only [map_add, map_neg, map_mul, Complex.conj_ofReal] at h2
      show -conj w + (W:ℂ) = _
      linear_combination h2
    have h3 : (conj (z⁻¹)).arg = z.arg := by
      have h4 := N64_3Fin.arg_neg_inv hz
      rw [Complex.arg_conj, Complex.arg_inv]
      have h5 : z.arg ≠ π := fun h => by
        have := Complex.arg_eq_pi_iff.1 h
        exact absurd this.2 (ne_of_gt (show 0 < z.im from hz))
      rw [ite_eq_right h5]
      have h6 : -z.arg ≠ π := fun h => by
        have h7 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 (le_of_lt (show 0 < z.im from hz))
        linarith [Real.pi_pos]
      rw [ite_eq_right h6, neg_neg]
    rw [h1, Complex.arg_real_mul _ hc, h3]
    show _ = 2 * z.arg + -1 * _
    unfold fullTurn; ring
  · have e : gapV a i = -W := by have : (1:ℝ) * gapV a i = -W := hW; linarith
    show (if i = a.index.natAbs then 0 else -2 * ((w + (gapV a i:ℂ)).arg - if gapV a i < 0 then π else 0)) + fullTurn * turnV a i = _
    rw [ite_eq_right hi, e, ite_eq_left (neg_lt_zero.2 hW0), show w + ((-W : ℝ) : ℂ) = (c:ℂ) * -z⁻¹ by rw [← hw]; push_cast; ring,
      Complex.arg_real_mul _ hc, N64_3Fin.arg_neg_inv hz]
    show _ = 2 * z.arg + 1 * _
    unfold fullTurn; ring

/-- The coordinate of the chart at the closing. -/
theorem chF_coord (hW : 0 < W) {z : ℂ} (hz : z ∈ H) : (chF W).coord z = W + (W * W : ℝ) * -z⁻¹ := by
  have h1 : z + -(W:ℂ) ∈ H := by have := add_H hz (-W); push_cast at this; exact this
  show localCoord (targetMap W) (z + -(W:ℂ)) = _
  rw [coord_target h1, show (W:ℂ) + (z + -W) = z by ring]
  have := ne_of_H hz
  push_cast; field_simp; try ring

theorem chG_coord {z : ℂ} (hz : z ∈ H) : (chG W).coord z = W + (W * W : ℝ) * -(z + (W:ℂ))⁻¹ := by
  show localCoord (targetMap W) z = _
  have := ne_of_H (add_H hz W)
  have h2 : (W:ℂ) + z ≠ 0 := by rwa [add_comm]
  rw [coord_target hz]
  push_cast; field_simp; ring

theorem chF_props (hW : 0 < W) : DifferentiableOn ℂ (chF W).coord H ∧ InjOn (chF W).coord H ∧ MapsTo (chF W).coord H H ∧ ContinuousOn (chF W).arg H := by
  have hm : MapsTo (fun z : ℂ => z + -(W:ℂ)) H H := fun z hz => N62_6Fin.QC.sub_mem hz W
  exact ⟨(N44_2Fin.psi_diff W).comp (differentiableOn_id.add_const _) hm, fun a ha b hb e => add_right_cancel (N44_2Fin.psi_injOn hW.ne' (hm ha) (hm hb) e),
    fun z hz => N44_2Fin.psi_H hW.ne' (hm hz), (N62_6Fin.QC.chF_lift hW).1⟩

/-- **The closing of the copy `i`.** -/
theorem end_field (hi : i ≠ a.index.natAbs) (hW0 : 0 < W) (hW : s.sign * gapV a i = -W) (c : ℝ) :
    (chF W).pull a.k r (sgF s (shift (ofV a i) c)) =
      shift (moveField (hCap r) ((s.sign * clsV a : ℝ) : ℂ) 0 (sgF s a.unzipped)) (s.sign * (c - a.θ * chi a.k) - chi a.k * (2 * π * (1 + s.sign * turnV a i))) := by
  have hg : gapV a i ≠ 0 := fun h => by rw [h, mul_zero] at hW; linarith
  obtain ⟨p1, p2, p3, p4⟩ := chF_props hW0
  rw [copy_field hg]
  refine chart_field (sgR_conf s (mob_conf (Rm_mob hg))) (sgA_cont s (alp_lift hg).1) p1 p2 p3 p4 (fun z hz => ?_) (fun z hz => ?_) _
  · have h0 := ne_of_H hz
    have hW1 : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW0.ne'
    rw [sgR_mid hi hg (p3 hz) hW, chF_coord hW0 hz]
    have e : s.sign * clsV a = s.sign * srcV a i - W := by have : gapV a i = clsV a - srcV a i := rfl; rw [this] at hW; linarith
    rw [e, show -(W:ℂ) + (W + ((W * W : ℝ) : ℂ) * -z⁻¹) = ((W * W : ℝ) : ℂ) * -z⁻¹ by ring]
    push_cast
    have h4 : (-(W:ℂ)) * (W + W * W * -z⁻¹) / (W * W * -z⁻¹) = z - W := by field_simp; ring
    rw [h4]; ring
  · rw [sgA_mid hi hW0 hW hz (mul_pos hW0 hW0) (by rw [chF_coord hW0 hz]; ring)]
    show _ + (2 * π - 2 * z.arg) = _
    ring

/-- **The source of the copy `i`**, not the last one. -/
theorem start_field (hi : i ≠ a.index.natAbs) (hW0 : 0 < W) (hW : s.sign * gapV a i = -W) (c : ℝ) :
    (chG W).pull a.k r (sgF s (shift (ofV a i) c)) =
      shift (moveField (hCap r) ((s.sign * srcV a i : ℝ) : ℂ) 0 (sgF s a.unzipped)) (s.sign * (c - a.θ * chi a.k) - chi a.k * (2 * π * (s.sign * turnV a i))) := by
  have hg : gapV a i ≠ 0 := fun h => by rw [h, mul_zero] at hW; linarith
  rw [copy_field hg]
  refine chart_field (E := chG W) (sgR_conf s (mob_conf (Rm_mob hg))) (sgA_cont s (alp_lift hg).1) (N44_2Fin.psi_diff W) (N44_2Fin.psi_injOn hW0.ne')
    (fun z hz => N44_2Fin.psi_H hW0.ne' hz) (N62_6Fin.QC.cont_targ W) (fun z hz => ?_) (fun z hz => ?_) _
  · have h0 := ne_of_H (add_H hz W)
    have hW1 : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW0.ne'
    have hm : (chG W).coord z ∈ H := N44_2Fin.psi_H hW0.ne' hz
    rw [sgR_mid hi hg hm hW, chG_coord hz, show -(W:ℂ) + (W + ((W * W : ℝ) : ℂ) * -(z + (W:ℂ))⁻¹) = ((W * W : ℝ) : ℂ) * -(z + (W:ℂ))⁻¹ by ring]
    push_cast
    have h4 : (-(W:ℂ)) * (W + W * W * -(z + (W:ℂ))⁻¹) / (W * W * -(z + (W:ℂ))⁻¹) = z := by field_simp; ring
    rw [h4]
  · rw [sgA_mid hi hW0 hW (add_H hz W) (mul_pos hW0 hW0) (by rw [chG_coord hz]; ring)]
    show _ + -2 * ((z + (W:ℂ)).arg - if W < 0 then π else 0) = _
    rw [ite_eq_right (not_lt.2 hW0.le)]; ring

/-- **The source of the last copy.** -/
theorem start_field_last (hi : i = a.index.natAbs) (hg : gapV a i ≠ 0) (c : ℝ) :
    chI.pull a.k r (sgF s (shift (ofV a i) c)) =
      shift (moveField (hCap r) ((s.sign * srcV a i : ℝ) : ℂ) 0 (sgF s a.unzipped)) (s.sign * (c - a.θ * chi a.k) - chi a.k * (2 * π * (s.sign * turnV a i))) := by
  rw [copy_field hg]
  have e : EqOn chI.coord (fun z => z) H := fun z _ => rfl
  refine chart_field (sgR_conf s (mob_conf (Rm_mob hg))) (sgA_cont s (alp_lift hg).1) (differentiableOn_id.congr e) (fun _ _ _ _ h => h)
    (fun z hz => hz) continuousOn_const (fun z hz => ?_) (fun z hz => ?_) _
  · show sgR s (localCoord (Rm a i)) z = _
    cases s
    · show -star (localCoord (Rm a i) (-star z)) = _
      rw [Rm_coord hg (sigma_H hz), ite_eq_left hi, neg_add_eq_sub, star_sub, star_star, show star (srcV a i : ℂ) = _ from Complex.conj_ofReal _,
        show Side.left.sign = (-1:ℝ) from rfl]
      push_cast; ring
    · show localCoord (Rm a i) z = _
      rw [Rm_coord hg hz, ite_eq_left hi, show Side.right.sign = (1:ℝ) from rfl, one_mul]
  · show sgA s (alp a i) z + 0 = _
    cases s
    · show -((if i = a.index.natAbs then 0 else _) + fullTurn * turnV a i) + 0 = 2 * π * (-1 * _)
      rw [ite_eq_left hi]; unfold fullTurn; ring
    · show (if i = a.index.natAbs then 0 else _) + fullTurn * turnV a i + 0 = 2 * π * (1 * _)
      rw [ite_eq_left hi]; unfold fullTurn; ring

end IGBlueprint.Lib.N69_3Fin
