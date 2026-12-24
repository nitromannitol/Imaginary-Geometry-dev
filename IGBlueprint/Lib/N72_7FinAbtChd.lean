import IGBlueprint.Lib.N72_7FinAbtTrk
import IGBlueprint.Lib.N72_7FinAbfMap

/-!
# Node 72.7, `AbvTurn`: the joint turn of the chart of a half disc

`jm`: the argument of `(ζ' - ζ)/(z' - z)` for `z = ζ/(1+ζ²)`. `tn F J y ρ z' z`: the argument of the quotient of the increments of the chart
`z ↦ -1/F (y + ρ mu z)`; `tn_lift`, `tn_cont`; `kap_tn`: at a real point it is `kap` without the argument of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne up_sub plate_ne)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_mem ar0_cont argMul argDiv argInv)
open IGBlueprint.Lib.N72_5Fin (mE mE_open sE sE_eq)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_mem mu_sE mu_cont mu_lt mu_real)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {J : ℂ → ℂ → ℝ} {y ρ : ℝ}

theorem mu_H {z : ℂ} (hz : z ∈ H) : mu z ∈ H ∧ ‖mu z‖ < 1 := ⟨(mE_open hz).1, (mE_open hz).2.1⟩

/-- The three numbers are off the slit. -/
theorem slit_one {ζ : ℂ} (h1 : ‖ζ‖ ≤ 1) (h2 : 1 + ζ ^ 2 ≠ 0) : 0 < (1 + ζ ^ 2).re := by
  have h3 : ‖ζ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm (ζ ^ 2)).trans h3)).1
  rw [Complex.add_re, Complex.one_re]
  refine lt_of_le_of_ne (by linarith) fun e => h2 ?_
  have h5 : (ζ ^ 2).re = -1 := by linarith
  have h6 := Complex.sq_norm (ζ ^ 2)
  rw [Complex.normSq_apply, h5] at h6
  have h7 : (ζ ^ 2).im = 0 := by nlinarith [norm_nonneg (ζ ^ 2), mul_self_nonneg (ζ ^ 2).im]
  exact Complex.ext (by rw [Complex.add_re, h5]; simp) (by rw [Complex.add_im, h7]; simp)

theorem slit_two {ζ ζ' : ℂ} (h1 : ‖ζ'‖ ≤ 1) (h2 : ‖ζ‖ < 1) : 0 < (1 - ζ' * ζ).re := by
  have h3 : ‖ζ' * ζ‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg ζ, norm_nonneg ζ']
  rw [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h3)).2]

/-- The joint turn of `mu`. -/
def jm (z' z : ℂ) : ℝ := (1 + mu z' ^ 2).arg + (1 + mu z ^ 2).arg - (1 - mu z' * mu z).arg

theorem jm_bound {z' z : ℂ} (hz' : 0 ≤ z'.im) (hz : z ∈ H) :
    |(1 + mu z' ^ 2).arg| < π / 2 ∧ |(1 + mu z ^ 2).arg| < π / 2 ∧ |(1 - mu z' * mu z).arg| < π / 2 :=
  ⟨Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (slit_one (mu_mem hz').2 (mu_sE hz').2)),
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (slit_one (mu_H hz).2.le (mu_sE (up_sub hz)).2)),
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (slit_two (mu_mem hz').2 (mu_H hz).2))⟩

theorem mu_sub {z' z : ℂ} (hz' : 0 ≤ z'.im) (hz : z ∈ H) :
    (z' - z) * ((1 + mu z' ^ 2) * (1 + mu z ^ 2) / (1 - mu z' * mu z)) = mu z' - mu z := by
  obtain ⟨a1, a2⟩ := mu_sE hz'
  obtain ⟨b1, b2⟩ := mu_sE (up_sub hz)
  have c : 1 - mu z' * mu z ≠ 0 := fun e => by
    have := slit_two (mu_mem hz').2 (mu_H hz).2
    rw [e] at this; exact lt_irrefl _ this
  rw [sE_eq, div_eq_iff a2] at a1
  rw [sE_eq, div_eq_iff b2] at b1
  rw [mul_div_assoc', div_eq_iff c]
  linear_combination (-(1 + mu z ^ 2)) * a1 + (1 + mu z' ^ 2) * b1

/-- The argument of an increment of `mu`. -/
theorem jm_lift {z' z : ℂ} (hz' : 0 ≤ z'.im) (hz : z ∈ H) {b : ℝ} (hb : ArgOf b (z' - z)) : ArgOf (b + jm z' z) (mu z' - mu z) := by
  have c : 1 - mu z' * mu z ≠ 0 := fun e => by
    have := slit_two (mu_mem hz').2 (mu_H hz).2
    rw [e] at this; exact lt_irrefl _ this
  have h := argMul hb (argDiv (argMul (N27_1Fin.argOf_arg (mu_sE hz').2) (N27_1Fin.argOf_arg (mu_sE (up_sub hz)).2)) (N27_1Fin.argOf_arg c))
  rw [mu_sub hz' hz] at h; exact h

theorem arg_within {X : Type*} [TopologicalSpace X] {g : X → ℂ} {S : Set X} {x : X} (h : ContinuousWithinAt g S x) (hs : 0 < (g x).re) :
    ContinuousWithinAt (fun x => (g x).arg) S x := (Complex.continuousAt_arg (Or.inl hs)).comp_continuousWithinAt h

theorem jm_cont : ContinuousOn (fun q : ℂ × ℂ => jm q.1 q.2) ({z | 0 ≤ z.im} ×ˢ H) := by
  have c1 : ContinuousOn (fun q : ℂ × ℂ => mu q.1) ({z | 0 ≤ z.im} ×ˢ H) := mu_cont.comp continuousOn_fst fun q hq => hq.1
  have c2 : ContinuousOn (fun q : ℂ × ℂ => mu q.2) ({z | 0 ≤ z.im} ×ˢ H) := mu_cont.comp continuousOn_snd fun q hq => up_sub hq.2
  intro q hq
  have d1 : ContinuousWithinAt (fun q : ℂ × ℂ => 1 + mu q.1 ^ 2) ({z | 0 ≤ z.im} ×ˢ H) q := (continuousOn_const.add (c1.pow 2)) q hq
  have d2 : ContinuousWithinAt (fun q : ℂ × ℂ => 1 + mu q.2 ^ 2) ({z | 0 ≤ z.im} ×ˢ H) q := (continuousOn_const.add (c2.pow 2)) q hq
  have d3 : ContinuousWithinAt (fun q : ℂ × ℂ => 1 - mu q.1 * mu q.2) ({z | 0 ≤ z.im} ×ˢ H) q := (continuousOn_const.sub (c1.mul c2)) q hq
  have a1 := arg_within d1 (slit_one (mu_mem hq.1).2 (mu_sE hq.1).2)
  have a2 := arg_within d2 (slit_one (mu_H hq.2).2.le (mu_sE (up_sub hq.2)).2)
  have a3 := arg_within d3 (slit_two (mu_mem hq.1).2 (mu_H hq.2).2)
  exact (a1.add a2).sub a3

/-! ### The chart -/

/-- The coordinate in the half-plane of the angles. -/
def yy (y ρ : ℝ) (z : ℂ) : ℂ := (y : ℂ) + ρ * mu z

theorem yy_im (z : ℂ) : (yy y ρ z).im = ρ * (mu z).im := by unfold yy; simp

theorem yy_up (hρ : 0 < ρ) {z : ℂ} (hz : 0 ≤ z.im) : yy y ρ z ∈ Hbar := by
  show 0 ≤ (yy y ρ z).im
  rw [yy_im]; exact mul_nonneg hρ.le (mu_mem hz).1

theorem yy_H (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) : yy y ρ z ∈ H := by
  show 0 < (yy y ρ z).im
  rw [yy_im]; exact mul_pos hρ (mu_H hz).1

theorem yy_sub (z' z : ℂ) : yy y ρ z' - yy y ρ z = ρ * (mu z' - mu z) := by unfold yy; ring

theorem yy_cont : ContinuousOn (yy y ρ) {z | 0 ≤ z.im} := continuousOn_const.add (continuousOn_const.mul mu_cont)

theorem yy_inj (hρ : 0 < ρ) {z' z : ℂ} (hz' : 0 ≤ z'.im) (hz : 0 ≤ z.im) (h : yy y ρ z' = yy y ρ z) : z' = z := by
  have h1 : mu z' = mu z := by
    have := yy_sub (y := y) (ρ := ρ) z' z
    rw [h, sub_self] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (Complex.ofReal_ne_zero.2 hρ.ne'))
  rw [← (mu_sE hz').1, ← (mu_sE hz).1, h1]

/-- **The joint turn of the chart** `z ↦ -1/F (y + ρ mu z)`. -/
def tn (F : ℂ → ℂ) (J : ℂ → ℂ → ℝ) (y ρ : ℝ) (z' z : ℂ) : ℝ :=
  J (yy y ρ z') (yy y ρ z) - ar0 (F (yy y ρ z')) - ar0 (F (yy y ρ z)) + jm z' z

theorem tn_lift (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w)) (hρ : 0 < ρ) {z' z : ℂ} (hz' : 0 ≤ z'.im) (hz : z ∈ H)
    (h1 : F (yy y ρ z') ≠ 0) (h2 : F (yy y ρ z) ≠ 0) {b : ℝ} (hb : ArgOf b (z' - z)) :
    ArgOf (tn F J y ρ z' z + b) (-(F (yy y ρ z'))⁻¹ - -(F (yy y ρ z))⁻¹) := by
  have hne : yy y ρ z' ≠ yy y ρ z := fun e => hb.1 (sub_eq_zero.2 (yy_inj hρ hz' (up_sub hz) e))
  have e1 := argMul (argMul (argDiv (argDiv (j2 _ (yy_up (y := y) hρ hz') _ (yy_H (y := y) hρ hz)) (ar0_argOf h1)) (ar0_argOf h2)) (jm_lift hz' hz hb)) (N27_1Fin.argOf_arg (Complex.ofReal_ne_zero.2 hρ.ne'))
  rw [Complex.arg_ofReal_of_nonneg hρ.le, add_zero] at e1
  unfold tn
  convert e1 using 1
  · ring
  · rw [mul_assoc, mul_comm (mu z' - mu z), ← yy_sub, dd_ne hne]
    have h3 := sub_ne_zero.2 hne.symm
    field_simp; ring

/-- The set where the chart is a point of the open half-plane. -/
theorem tn_cont (h : Plate F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (hρ : 0 < ρ) (h1 : ∀ z : ℂ, 0 ≤ z.im → F (yy y ρ z) ∈ H) :
    ContinuousOn (fun q : ℂ × ℂ => tn F J y ρ q.1 q.2) ({z | 0 ≤ z.im} ×ˢ H) := by
  have c1 : ContinuousOn (fun q : ℂ × ℂ => yy y ρ q.1) ({z | 0 ≤ z.im} ×ˢ H) := yy_cont.comp continuousOn_fst fun q hq => hq.1
  have c2 : ContinuousOn (fun q : ℂ × ℂ => yy y ρ q.2) ({z | 0 ≤ z.im} ×ˢ H) := yy_cont.comp continuousOn_snd fun q hq => up_sub hq.2
  have c3 : ContinuousOn (fun z => ar0 (F (yy y ρ z))) {z | 0 ≤ z.im} := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := ar0) (ar0_cont (le_of_lt (show 0 < (F (yy y ρ z)).im from h1 z hz)) (ne_of_H (h1 z hz)))
      ((h.cont.comp yy_cont fun z hz => yy_up hρ hz) z hz)
  exact (((j1.comp (c1.prodMk c2) fun q hq => ⟨yy_up hρ hq.1, yy_H hρ hq.2⟩).sub (c3.comp continuousOn_fst fun q hq => hq.1)).sub
    (c3.comp continuousOn_snd fun q hq => up_sub hq.2)).add jm_cont

/-- **At a real point.** -/
theorem kap_tn (hρ : 0 < ρ) {s : ℝ} (hs : |s| < 1 / 2) {z : ℂ} (hz : z ∈ H) :
    kap F J (yy y ρ s) (yy y ρ z) = tn F J y ρ s z + (ar0 (z - s) + π) := by
  have hs0 : 0 ≤ (s : ℂ).im := by simp
  have hzi : 0 < z.im := hz
  have e : ar0 (yy y ρ z - yy y ρ s) = jm s z + ar0 (z - s) := by
    have m1 : z - s ∈ H := by show 0 < (z - s).im; simpa using hzi
    have m2 : yy y ρ z - yy y ρ s ∈ H := by
      show 0 < (yy y ρ z - yy y ρ s).im
      rw [Complex.sub_im, yy_im, yy_im, (mu_real hs).1, mul_zero, sub_zero]
      exact mul_pos hρ (mu_H hz).1
    have a1 := jm_lift hs0 hz (arg_neg (ar0_argOf (ne_of_H m1)) |> fun h => by rwa [neg_sub] at h)
    have a2 := argMul (N27_1Fin.argOf_arg (Complex.ofReal_ne_zero.2 hρ.ne')) a1
    rw [Complex.arg_ofReal_of_nonneg hρ.le, zero_add, ← yy_sub] at a2
    have a3 := arg_neg (ar0_argOf (ne_of_H m2))
    rw [neg_sub] at a3
    have pos : ∀ {w : ℂ}, w ∈ H → 0 < ar0 w ∧ ar0 w < π := fun {w} hw => by
      rw [N47_2FinLaw.ar0_eq_arg (le_of_lt (show 0 < w.im from hw)) (ne_of_H hw)]
      have h0 := Complex.arg_nonneg_iff.2 (le_of_lt (show 0 < w.im from hw))
      refine ⟨lt_of_le_of_ne h0 fun e => absurd (Complex.arg_eq_zero_iff.1 e.symm).2 (ne_of_gt (show 0 < w.im from hw)), lt_of_le_of_ne (Complex.arg_le_pi _) fun e =>
        absurd (Complex.arg_eq_pi_iff.1 e).2 (ne_of_gt (show 0 < w.im from hw))⟩
    obtain ⟨b1, b2, b3⟩ := jm_bound hs0 hz
    have b1' : (1 + mu s ^ 2).arg = 0 := by
      obtain ⟨h1, h2⟩ := mu_real hs
      have h3 : mu s = ((mu s).re : ℂ) := Complex.ext rfl (by simp [h1])
      rw [h3, show (1 + ((mu s).re : ℂ) ^ 2) = ((1 + (mu s).re ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.arg_ofReal_of_nonneg (by positivity)
    have p1 := pos m1
    have p2 := pos m2
    have := N29_1.arg_close_eq a3 a2 (by
      have b2' := abs_lt.1 b2
      have b3' := abs_lt.1 b3
      have e : jm s z = (1 + mu z ^ 2).arg - (1 - mu s * mu z).arg := by unfold jm; rw [b1']; ring
      rw [e]; unfold fullTurn
      rw [abs_lt]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, b2'.1, b2'.2, b3'.1, b3'.2])
    linarith
  unfold kap tn
  rw [e]; ring

end IGBlueprint.Lib.N72_7Fin.Abt
