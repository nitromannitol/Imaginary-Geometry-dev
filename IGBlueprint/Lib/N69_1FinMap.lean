import IGBlueprint.Lib.N57_2FinFld

/-!
# Node 69.1: the logarithmic plane of the target and the cover

The cover `coverOut u` maps the half-plane onto the half-plane without the point `z = -1/u`. `Mm u` is its lift to the logarithmic plane about `z`:
`coverOut u (Mm u ζ) = z + exp ζ`, on all `ζ` with `z + exp ζ` in the half-plane. `lg u` is the inverse of `Mm u`. Both maps are explicit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (gi cq)
open IGBlueprint.Lib.N33_1Fin (dh)

variable {u v ζ : ℂ}

/-- The image of the target. -/
def ctr (u : ℂ) : ℂ := -u⁻¹
/-- Twice its height. -/
def two (u : ℂ) : ℂ := ((2 * (ctr u).im : ℝ) : ℂ) * Complex.I
/-- The logarithmic coordinate of a point of the cover. -/
def lg (u v : ℂ) : ℂ := coverTurn v + Complex.log (two u / (1 - Complex.exp (coverTurn v)))
/-- The inverse map. -/
def Mm (u ζ : ℂ) : ℂ := -Complex.I / (ζ - Complex.log (two u + Complex.exp ζ))
/-- The points over the half-plane. -/
def Om (u : ℂ) : Set ℂ := {ζ | ctr u + Complex.exp ζ ∈ H}

theorem ctr_mem (hu : u ∈ H) : ctr u ∈ H := N57_2Fin.neg_inv_mem hu

theorem two_im (hu : u ∈ H) : 0 < (two u).im := by
  have : 0 < (ctr u).im := ctr_mem hu
  simp [two, this]

theorem two_re : (two u).re = 0 := by simp [two]

theorem om_open : IsOpen (Om u) := by
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  exact ho.preimage (by fun_prop)

theorem om_left {ζ : ℂ} (h : ζ.re < Real.log (ctr u).im) (hu : u ∈ H) : ζ ∈ Om u := by
  have h0 : 0 < (ctr u).im := ctr_mem hu
  show 0 < (ctr u + Complex.exp ζ).im
  have h1 : ‖Complex.exp ζ‖ < (ctr u).im := by
    rw [Complex.norm_exp, ← Real.exp_log h0]; exact Real.exp_lt_exp.2 h
  have h2 := (abs_le.1 (Complex.abs_im_le_norm (Complex.exp ζ))).1
  rw [Complex.add_im]; linarith

theorem om_deck (n : ℤ) : deck n ζ ∈ Om u ↔ ζ ∈ Om u := by
  have h : Complex.exp (deck n ζ) = Complex.exp ζ := by
    have := Complex.exp_periodic.int_mul n ζ
    rw [← this]; congr 1; unfold deck fullTurn; push_cast; ring
  show ctr u + Complex.exp (deck n ζ) ∈ H ↔ _
  rw [h]; rfl

/-- The cover turn of a point of the half-plane. -/
theorem turn_re (hv : v ∈ H) : (coverTurn v).re < 0 := by
  have h0 : 0 < v.im := hv
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 fun h => by rw [h] at h0; exact lt_irrefl _ h0
  have : (coverTurn v).re = -(v.im / Complex.normSq v) := by
    unfold coverTurn
    rw [Complex.div_re]; simp; ring
  rw [this]; exact neg_neg_of_pos (div_pos h0 hn)

theorem turn_inv {w : ℂ} (hw : w.re < 0) : -Complex.I / w ∈ H ∧ coverTurn (-Complex.I / w) = w := by
  have h0 : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl (0 : ℝ) hw
  constructor
  · show 0 < (-Complex.I / w).im
    rw [Complex.div_im]
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 h0
    simp
    exact div_pos (neg_pos.2 hw) hn
  · unfold coverTurn
    field_simp

theorem coverTurn_eq (hv : v ≠ 0) : -Complex.I / coverTurn v = v := by
  unfold coverTurn
  field_simp

theorem exp_small (hv : v ∈ H) : ‖Complex.exp (coverTurn v)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]; exact turn_re hv

theorem one_ne (hv : v ∈ H) : 0 < (1 - Complex.exp (coverTurn v)).re ∧ 1 - Complex.exp (coverTurn v) ≠ 0 := by
  have h := N57_2Fin.re_one_sub (exp_small hv)
  exact ⟨h, fun e => by rw [e] at h; exact lt_irrefl (0 : ℝ) h⟩

theorem two_eq (u : ℂ) : two u = ctr u - star (ctr u) := by
  unfold two
  have := Complex.sub_conj (ctr u)
  rw [show star (ctr u) = (starRingEnd ℂ) (ctr u) from rfl, this]

theorem two_ne (hu : u ∈ H) : two u ≠ 0 := fun h => by
  have := two_im hu; rw [h] at this; exact lt_irrefl (0 : ℝ) this

/-- **The cover in the coordinate.** -/
theorem over_turn (hu : u ∈ H) (hv : v ∈ H) :
    coverOut u (pt v) = pt (ctr u + two u * Complex.exp (coverTurn v) / (1 - Complex.exp (coverTurn v))) := by
  have h0 : u ≠ 0 := N59_2Fin.ne_zero_of_H hu
  have hs : star u ≠ 0 := star_ne_zero.2 h0
  have hv' : -v⁻¹ ∈ H := N57_2Fin.neg_inv_mem hv
  obtain ⟨-, h1⟩ := one_ne hv
  have e1 : Complex.I * -v⁻¹ = coverTurn v := by unfold coverTurn; ring
  have hq := mem_ball_zero_iff.1 (N57_2Fin.cq_mem (v := u) hv')
  have h2 : 1 - cq u (-v⁻¹) ≠ 0 := fun h => by have := N57_2Fin.re_one_sub hq; rw [h] at this; exact lt_irrefl _ this
  rw [N57_2Fin.coverOut_pt hu hv]
  congr 1
  have h3 := N59_2Fin.star_mul_cis u
  have e2 : gi u v = u * (1 - Complex.exp (coverTurn v)) / (1 - cq u (-v⁻¹)) := by
    unfold gi dh
    congr 1
    unfold cq
    rw [e1]
    linear_combination (-Complex.exp (coverTurn v)) * h3
  rw [e2, inv_div, two_eq]
  unfold ctr
  rw [show star (-u⁻¹) = -(star u)⁻¹ by simp]
  unfold cq
  rw [e1]
  set E := Complex.exp (coverTurn v)
  have h4 : cis (2 * u.arg) = u / star u := by rw [eq_div_iff hs]; exact h3
  rw [h4]
  field_simp
  ring

theorem exp_lg (hu : u ∈ H) (hv : v ∈ H) : Complex.exp (lg u v) = two u * Complex.exp (coverTurn v) / (1 - Complex.exp (coverTurn v)) := by
  unfold lg
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero (two_ne hu) (one_ne hv).2)]
  ring

/-- **The coordinate.** -/
theorem over_lg (hu : u ∈ H) (hv : v ∈ H) : coverOut u (pt v) = pt (ctr u + Complex.exp (lg u v)) := by
  rw [over_turn hu hv, exp_lg hu hv]

theorem mm_lg (hu : u ∈ H) (hv : v ∈ H) : lg u v ∈ Om u ∧ Mm u (lg u v) = v := by
  obtain ⟨-, h1⟩ := one_ne hv
  constructor
  · show ctr u + Complex.exp (lg u v) ∈ H
    have h2 := over_lg hu hv
    rw [N57_2Fin.coverOut_pt hu hv] at h2
    rw [← OnePoint.coe_injective h2]
    exact N57_2Fin.neg_inv_mem (N57_2Fin.gi_mem hu hv)
  · unfold Mm
    have h2 : two u + Complex.exp (lg u v) = two u / (1 - Complex.exp (coverTurn v)) := by
      rw [exp_lg hu hv]; field_simp; ring
    rw [h2]
    unfold lg
    rw [add_sub_cancel_right]
    exact coverTurn_eq (N59_2Fin.ne_zero_of_H hv)

theorem om_facts (hu : u ∈ H) (hζ : ζ ∈ Om u) : 0 < (two u + Complex.exp ζ).im ∧ ‖Complex.exp ζ‖ < ‖two u + Complex.exp ζ‖ := by
  have h1 : 0 < (ctr u).im + (Complex.exp ζ).im := hζ
  have h2 : 0 < (ctr u).im := ctr_mem hu
  have h3 : (two u).im = 2 * (ctr u).im := by simp [two]
  have h4 := two_re (u := u)
  refine ⟨by rw [Complex.add_im, h3]; linarith, ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, h3, h4]
  nlinarith

theorem mm_turn (hu : u ∈ H) (hζ : ζ ∈ Om u) : (ζ - Complex.log (two u + Complex.exp ζ)).re < 0 := by
  obtain ⟨h1, h2⟩ := om_facts hu hζ
  have h0 : two u + Complex.exp ζ ≠ 0 := fun h => by rw [h] at h1; exact lt_irrefl (0 : ℝ) h1
  rw [Complex.sub_re, Complex.log_re, sub_neg, Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0), ← Complex.norm_exp]
  exact h2

theorem lg_mm (hu : u ∈ H) (hζ : ζ ∈ Om u) : Mm u ζ ∈ H ∧ lg u (Mm u ζ) = ζ := by
  obtain ⟨h1, h2⟩ := om_facts hu hζ
  have h0 : two u + Complex.exp ζ ≠ 0 := fun h => by rw [h] at h1; exact lt_irrefl (0 : ℝ) h1
  obtain ⟨h3, h4⟩ := turn_inv (mm_turn hu hζ)
  refine ⟨h3, ?_⟩
  unfold lg Mm
  rw [h4, Complex.exp_sub, Complex.exp_log h0]
  have h5 : two u / (1 - Complex.exp ζ / (two u + Complex.exp ζ)) = two u + Complex.exp ζ := by
    have h6 := two_ne hu
    rw [show 1 - Complex.exp ζ / (two u + Complex.exp ζ) = two u / (two u + Complex.exp ζ) by field_simp; ring]
    field_simp
  rw [h5]; ring

theorem over_mm (hu : u ∈ H) (hζ : ζ ∈ Om u) : coverOut u (pt (Mm u ζ)) = pt (ctr u + Complex.exp ζ) := by
  obtain ⟨h1, h2⟩ := lg_mm hu hζ
  rw [over_lg hu h1, h2]

theorem mm_inj (hu : u ∈ H) : InjOn (Mm u) (Om u) := fun x hx y hy e => by
  rw [← (lg_mm hu hx).2, ← (lg_mm hu hy).2, e]

theorem lg_inj (hu : u ∈ H) : InjOn (lg u) H := fun x hx y hy e => by
  rw [← (mm_lg hu hx).2, ← (mm_lg hu hy).2, e]

theorem mm_diff (hu : u ∈ H) : DifferentiableOn ℂ (Mm u) (Om u) := by
  intro ζ hζ
  obtain ⟨h1, -⟩ := om_facts hu hζ
  have h2 := mm_turn hu hζ
  have h3 : ζ - Complex.log (two u + Complex.exp ζ) ≠ 0 := fun h => by rw [h] at h2; exact lt_irrefl (0 : ℝ) h2
  have h4 : two u + Complex.exp ζ ∈ Complex.slitPlane := Or.inr h1.ne'
  have h5 : DifferentiableAt ℂ (fun ζ => two u + Complex.exp ζ) ζ := by fun_prop
  exact ((differentiableAt_const _).div (differentiableAt_id.sub (h5.clog h4)) h3).differentiableWithinAt

theorem lg_diff (hu : u ∈ H) : DifferentiableOn ℂ (lg u) H := by
  intro v hv
  obtain ⟨h1, h2⟩ := one_ne hv
  have h3 : v ≠ 0 := N59_2Fin.ne_zero_of_H hv
  have h4 : two u / (1 - Complex.exp (coverTurn v)) ∈ Complex.slitPlane := by
    refine Or.inr (ne_of_gt ?_)
    rw [Complex.div_im, two_re]
    have h5 := two_im hu
    have h6 : 0 < Complex.normSq (1 - Complex.exp (coverTurn v)) := Complex.normSq_pos.2 h2
    simp only [zero_mul, zero_div, sub_zero]
    positivity
  have h7 : DifferentiableAt ℂ coverTurn v := (differentiableAt_const _).div differentiableAt_id h3
  exact (h7.add (((differentiableAt_const _).div ((differentiableAt_const _).sub h7.cexp) h2).clog h4)).differentiableWithinAt

/-- **Far to the left the map tends to the target.** -/
theorem mm_small (hu : u ∈ H) {ε : ℝ} (hε : 0 < ε) : ∃ b : ℝ, ∀ ζ : ℂ, ζ.re < b → ζ ∈ Om u ∧ ‖Mm u ζ‖ < ε := by
  have h1 : two u + 0 ∈ Complex.slitPlane := by rw [add_zero]; exact Or.inr (two_im hu).ne'
  have h2 : ContinuousAt (fun y : ℂ => Complex.log (two u + y)) 0 :=
    ContinuousAt.clog (continuousAt_const.add continuousAt_id) h1
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 h2 1 one_pos
  set C := ‖Complex.log (two u + 0)‖ + 1 with hC
  refine ⟨min (min (Real.log δ) (Real.log (ctr u).im)) (-(C + 1 / ε)), fun ζ hζ => ?_⟩
  have a1 := hζ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := hζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := hζ.trans_le (min_le_right _ _)
  refine ⟨om_left a2 hu, ?_⟩
  have h4 : ‖Complex.exp ζ‖ < δ := by
    rw [Complex.norm_exp, ← Real.exp_log hδ]; exact Real.exp_lt_exp.2 a1
  have h5 := h3 (show dist (Complex.exp ζ) 0 < δ by rwa [dist_zero_right])
  rw [dist_eq_norm] at h5
  have h6 : ‖Complex.log (two u + Complex.exp ζ)‖ < C := by
    have := norm_sub_norm_le (Complex.log (two u + Complex.exp ζ)) (Complex.log (two u + 0))
    rw [hC]; linarith
  have h7 : 1 / ε < ‖ζ - Complex.log (two u + Complex.exp ζ)‖ := by
    have b1 := norm_sub_norm_le ζ (Complex.log (two u + Complex.exp ζ))
    have b2 := (abs_le.1 (Complex.abs_re_le_norm ζ)).1
    linarith
  unfold Mm
  rw [norm_div, norm_neg, Complex.norm_I]
  have h8 : 0 < ‖ζ - Complex.log (two u + Complex.exp ζ)‖ := (by positivity : (0:ℝ) < 1 / ε).trans h7
  rw [div_lt_iff₀ h8]
  rw [div_lt_iff₀ hε] at h7
  linarith

/-- Near the target the coordinate is far to the left. -/
theorem lg_small (hu : u ∈ H) (b : ℝ) : ∃ ε > 0, ∀ v ∈ H, coverOut u (pt v) ∈ pt '' Metric.ball (ctr u) ε → (lg u v).re < b := by
  refine ⟨Real.exp b, Real.exp_pos b, fun v hv h => ?_⟩
  obtain ⟨y, hy, e⟩ := h
  rw [over_lg hu hv] at e
  rw [OnePoint.coe_injective e, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp] at hy
  exact Real.exp_lt_exp.1 hy

end IGBlueprint.Lib.N69_1Fin
