import IGBlueprint.Lib.N31_1FinMStm
import IGBlueprint.Lib.N27_1Q13Map
import IGBlueprint.Lib.N27_1FinPL

/-!
# Node 31.1, piece M: the chart of a window at a bank

The window is the image of the half disc of radius `2 a` at `y₀` under the cover chart `ph e q y₀`, `a ≤ 1`. It need not
be small. `ph_inj_half`: the chart is injective inside, because the window is shorter than one period. `exists_lift`:
the divided differences of the chart have a continuous argument inside, with the values `Ar` on the diagonal. `lift_agree`: in a
small half disc at a bank point of the window this argument is `Ar`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Tp)
open IGBlueprint.Lib.N27_1Q13 (modelU modelU_open modelU_convex zero_modelU argOf_pos_mul)

variable {e : PlaneRay} {q y₀ a x r : ℝ} {T : ℝ → ℝ} {d : Side}

theorem ph_move (e : PlaneRay) (q y v : ℝ) (w : ℂ) : ph e q (y + v) w = ph e q y (v + w) := by
  unfold ph; congr 2; push_cast; ring

theorem ar_move (e : PlaneRay) (q y v : ℝ) (z w : ℂ) : Ar e q (y + v) z w = Ar e q y (v + z) (v + w) := by
  unfold Ar
  rw [show (((y + v : ℝ) : ℂ) + z) = (y : ℂ) + (v + z) by push_cast; ring,
    show (((y + v : ℝ) : ℂ) + w) = (y : ℂ) + (v + w) by push_cast; ring]

/-- **The chart is injective in a window shorter than one period.** -/
theorem ph_inj_half (he : N29_7Fin.Fine e) (ha : a ≤ 1) : InjOn (ph e q y₀) (halfDisk (2 * a)) := by
  intro z hz w hw h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := N29_7Fin.Psi_period e q ((y₀ : ℂ) + w) (-n)
  have h2 : 0 < ((y₀ : ℂ) + w + 2 * π * ((-n : ℤ) : ℂ)).im := by
    have := up_half (y₀ := y₀) hw
    have h3 : (2 * π * ((-n : ℤ) : ℂ)) = ((2 * π * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h3, Complex.add_im, Complex.ofReal_im, add_zero]; exact this
  have h4 : (y₀ : ℂ) + z = (y₀ : ℂ) + w + 2 * π * ((-n : ℤ) : ℂ) := by
    refine N29_7Fin.Psi_inj he.gen q (up_half hz) h2 ?_
    rw [h1, hn]; push_cast; ring
  have h5 : z = w + ((2 * π * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast; push_cast at h4; linear_combination h4
  have h6 : z.re - w.re = 2 * π * ((-n : ℤ) : ℝ) := by
    rw [h5, Complex.add_re, Complex.ofReal_re]; ring
  have h7 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.2))
  have h8 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2))
  have h9 : |((-n : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_gt_three, h7.1, h7.2, h8.1, h8.2]
  have h10 : (-n : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
  rw [h5, h10]; simp

theorem diag_cont (he : N29_7Fin.Fine e) : ContinuousOn (fun w => Ar e q y₀ w w) H := by
  have h1 : ContinuousOn (fun w : ℂ => Lam e q ((y₀ : ℂ) + w, (y₀ : ℂ) + w)) H :=
    (N29_7Fin.Lam_spec he.gen q).cont.comp (f := fun w : ℂ => ((y₀ : ℂ) + w, (y₀ : ℂ) + w)) (by fun_prop)
      fun w hw => by
        have : 0 < ((y₀ : ℂ) + w).im := by simpa using (show 0 < w.im from hw)
        exact Or.inl ⟨this, this⟩
  have h2 : ContinuousOn (fun w : ℂ => Psi e q ((y₀ : ℂ) + w)) H :=
    (N29_7Fin.Psi_diff he.gen q).continuousOn.comp (by fun_prop) fun w hw => by
      show 0 < ((y₀ : ℂ) + w).im
      simpa using (show 0 < w.im from hw)
  exact h1.add (N27_1Q5.expTurn_cont h2 h2 fun w _ => by simpa using Real.pi_pos)

/-- The model half disc in the window. -/
theorem seat_in (ha : 0 < a) {u : ℂ} (hu : u ∈ halfDisk 2) : (a : ℂ) * u ∈ halfDisk (2 * a) := by
  refine ⟨?_, ?_⟩
  · show 0 < ((a : ℂ) * u).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha hu.1
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have := mem_ball_zero_iff.1 hu.2
    nlinarith

/-- The chart of the window in the coordinate of the model, seen from its seed. -/
def wmap (e : PlaneRay) (q y₀ a : ℝ) (u : ℂ) : ℂ := ph e q y₀ (a * (u + I)) - ph e q y₀ (a * I)

theorem wmap_diff (he : N29_7Fin.Fine e) (ha : 0 < a) : DifferentiableOn ℂ (wmap e q y₀ a) modelU :=
  ((Loc.ph_diff (r := 2 * a) he).comp (f := fun u : ℂ => (a : ℂ) * (u + I)) (by fun_prop)
    fun _ hu => seat_in ha hu).sub_const _

theorem wmap_inj (he : N29_7Fin.Fine e) (ha : 0 < a) (ha1 : a ≤ 1) : InjOn (wmap e q y₀ a) modelU := fun u hu v hv h => by
  have h1 := ph_inj_half he ha1 (seat_in ha hu) (seat_in ha hv) (sub_left_injective h)
  exact add_right_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h1)

theorem wmap_deriv (he : N29_7Fin.Fine e) (ha : 0 < a) {u : ℂ} (hu : u ∈ modelU) :
    deriv (wmap e q y₀ a) u = a * deriv (ph e q y₀) (a * (u + I)) := by
  have h1 : HasDerivAt (fun u : ℂ => (a : ℂ) * (u + I)) (a : ℂ) u := by
    simpa using ((hasDerivAt_id u).add_const I).const_mul (a : ℂ)
  have h2 := ((Loc.ph_diff (y₀ := y₀) (t := q) (r := 2 * a) he).differentiableAt
    ((N26_2.isOpen_halfDisk (2 * a)).mem_nhds (seat_in ha hu))).hasDerivAt
  rw [mul_comm]
  exact ((HasDerivAt.comp u h2 h1).sub_const _).deriv

/-- **A continuous argument of the divided differences in the window.** -/
theorem exists_lift (he : N29_7Fin.Fine e) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ A : ℂ → ℂ → ℝ,
    ContinuousOn (Function.uncurry A) (modelU ×ˢ modelU) ∧
    (∀ u ∈ modelU, ∀ v ∈ modelU, ArgOf (A u v) (N4_2.dd (wmap e q y₀ a) u v)) ∧
    ∀ u ∈ modelU, A u u = Ar e q y₀ (a * (u + I)) (a * (u + I)) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_pair modelU_open modelU_convex ⟨0, zero_modelU⟩ (wmap_diff (q := q) (y₀ := y₀) he ha)
    (wmap_inj he ha ha1) (a := fun u => Ar e q y₀ (a * (u + I)) (a * (u + I)))
    ((diag_cont he).comp (f := fun u : ℂ => (a : ℂ) * (u + I)) (by fun_prop) fun u hu => (seat_in ha hu).1)
    (fun u hu => by rw [wmap_deriv he ha hu]; exact argOf_pos_mul ha (Loc.ar_diag he (seat_in ha hu)))
  exact ⟨fun u v => A (u, v), h1, fun u hu v hv => h2 (u, v) ⟨hu, hv⟩, h3⟩

/-- **Near a bank point the argument is `Ar`.** -/
theorem lift_agree (he : N29_7Fin.Fine e) (ha : 0 < a) {A : ℂ → ℂ → ℝ}
    (hA : ContinuousOn (Function.uncurry A) (modelU ×ˢ modelU))
    (hA1 : ∀ u ∈ modelU, ∀ v ∈ modelU, ArgOf (A u v) (N4_2.dd (wmap e q y₀ a) u v))
    (hA2 : ∀ u ∈ modelU, A u u = Ar e q y₀ (a * (u + I)) (a * (u + I))) {c : ℝ} (hL : Loc d e q (y₀ + c) r T)
    {u v : ℂ} (hu : u ∈ modelU) (hv : v ∈ modelU) (hu' : (a : ℂ) * (u + I) - c ∈ halfDisk r)
    (hv' : (a : ℂ) * (v + I) - c ∈ halfDisk r) :
    A u v = Ar e q (y₀ + c) (a * (u + I) - c) (a * (v + I) - c) := by
  set W : Set ℂ := {u | u ∈ modelU ∧ (a : ℂ) * (u + I) - c ∈ halfDisk r} with hW
  have hWc : Convex ℝ W := by
    have h1 : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    refine modelU_convex.inter fun u hu v hv s t hs ht hst => ?_
    have h2 := h1 hu hv hs ht hst
    show (a : ℂ) * (s • u + t • v + I) - c ∈ halfDisk r
    convert h2 using 1
    have h3 : (s : ℂ) + t = 1 := by exact_mod_cast hst
    simp only [Complex.real_smul]
    linear_combination ((a : ℂ) * I - c) * (-h3)
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hshift : ∀ w : ℂ, ((c : ℂ) + ((a : ℂ) * (w + I) - c)) = a * (w + I) := fun w => by ring
  have hcont : ContinuousOn (fun p : ℂ × ℂ => A p.1 p.2 -
      Ar e q (y₀ + c) (a * (p.1 + I) - c) (a * (p.2 + I) - c)) (W ×ˢ W) := by
    refine (hA.mono (prod_mono (fun u hu => hu.1) fun u hu => hu.1)).sub ?_
    refine (hL.ar_cont he).comp (f := fun p : ℂ × ℂ => ((a : ℂ) * (p.1 + I) - c, (a : ℂ) * (p.2 + I) - c))
      (by fun_prop) fun p hp => ⟨half_hdk hp.1.2, half_hdk hp.2.2, fun _ => hp.1.2.1⟩
  have hint : ∀ p ∈ W ×ˢ W, ∃ j : ℤ, A p.1 p.2 -
      Ar e q (y₀ + c) (a * (p.1 + I) - c) (a * (p.2 + I) - c) = j * fullTurn := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine argOf_diff (hA1 u hu.1 v hv.1) ?_
    unfold N4_2.dd
    split_ifs with h
    · subst h
      rw [wmap_deriv he ha hu.1, ar_move, hshift]
      exact argOf_pos_mul ha (Loc.ar_diag he (seat_in ha hu.1))
    · have h1 : (a : ℂ) * (u + I) - c ≠ (a : ℂ) * (v + I) - c := fun h2 =>
        h (add_right_cancel (mul_left_cancel₀ hne (sub_left_injective h2)))
      have h2 := argOf_pos_mul ha (hL.ar_arg he (half_hdk hu.2) (half_hdk hv.2) h1)
      rw [ph_move, ph_move, hshift, hshift] at h2
      convert h2 using 1
      unfold wmap
      have e1 : u - v ≠ 0 := sub_ne_zero.2 h
      have e2 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      rw [show ((a : ℂ) * (v + I) - c - (a * (u + I) - c)) = a * (v - u) by ring]
      field_simp
      ring
  have h1 := N29_1.connected_turn_constant (hWc.prod hWc).isPreconnected hcont hint
    (x := (u, v)) (y := (u, u)) ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ ⟨⟨hu, hu'⟩, ⟨hu, hu'⟩⟩
  simp only at h1
  rw [hA2 u hu, ar_move e q y₀ c (a * (u + I) - c) (a * (u + I) - c), hshift, sub_self] at h1
  exact sub_eq_zero.1 h1

end IGBlueprint.Lib.N31_1Fin
