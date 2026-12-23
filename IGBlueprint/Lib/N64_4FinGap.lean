import IGBlueprint.Lib.N64_4FinOrd
import IGBlueprint.Lib.N63_2FinRec
import IGBlueprint.Lib.N59_2FinCovA

/-!
# Node 64.4: the gap at a contact of an arm

`Arm.arriving`: the incoming height at a contact. `coverArgument_real`: the argument of the cover at a real point. `gap_eq`: their sum.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

variable {A : Curve} {k t x : ℝ} {e : Side}

/-- **The incoming height at a contact.** -/
theorem Arm.arriving (h : Arm A) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x) (hex : 0 < e.sign * x) {u : ℝ} (hu : u ∈ Ico 0 t) :
    (boundaryPassage k 0 A).arriving k u t .left = arriveHeight k (e.select 1 0) .left := by
  have hX : A.run '' Ico 0 1 ⊆ closure half \ {pole} := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨h.sub (mem_run ⟨hs.1, hs.2.le⟩), h.ne_pole hs⟩
  have hp := fun s hs => N63_2Fin.pole_free hX (s := s) hs
  have hc : ContinuousOn (value ∘ A.run) (Ico 0 1) := fun s hs => by
    have h1 := (N17_2Window.continuous_run A).continuousAt (x := s)
    rw [ContinuousAt, hp s hs] at h1
    have h3 : ContinuousAt value (pt (value (A.run s))) := OnePoint.continuousAt_coe.2 continuousAt_id
    exact (h3.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hinj : InjOn (value ∘ A.run) (Ico 0 1) := fun s hs s' hs' he =>
    h.simple ⟨hs.1, hs.2.le⟩ ⟨hs'.1, hs'.2.le⟩ (by rw [hp s hs, hp s' hs']; exact congrArg pt he)
  have hv0 : value (A.run 0) = 0 := by rw [h.run_zero]; rfl
  have hvt : value (A.run t) = (x : ℂ) := by rw [hx]; rfl
  have him : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ ((value ∘ A.run) s).im := fun s hs => h.im_nonneg ⟨hs.1, hs.2.le⟩
  have hs := Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ =>
    liftedSecants (Ico 0 1) (value ∘ A.run) a ∧ ∀ s ∈ Ioo (0 : ℝ) 1, a 0 s = ((value ∘ A.run) s - (value ∘ A.run) 0).arg)
    (N27_4Fin.exists_secants hc hinj fun s hs => by
      show 0 ≤ ((value ∘ A.run) s - value (A.run 0)).im
      rw [hv0, sub_zero]; exact him s hs)
  set b := boundaryPassage k 0 A
  have hsec : liftedSecants (Ico 0 1) b.pos b.arg := hs.1
  have hct : b.approach u t = b.approach 0 t := by
    have hp : ∀ w ∈ Ico 0 t, (w, t) ∈ secantDomain (Ico 0 1) := fun w hw => ⟨⟨hw.1, hw.2.trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hw.2⟩
    refine N27_4Fin.half_const (e := .left) isPreconnected_Ico
      (hsec.1.comp (f := fun w : ℝ => (w, t)) (by fun_prop) hp) (fun w hw => hsec.2 _ (hp w hw)) (fun w hw => ?_) hu ⟨le_rfl, ht.1⟩
    have h1 : 0 ≤ (b.pos w).im := him w ⟨hw.1, hw.2.trans ht.2⟩
    have h2 : b.pos t = (x:ℂ) := hvt
    rw [h2, N27_4Fin.sign_left', Complex.sub_im, Complex.ofReal_im]
    linarith
  have ha : b.arg 0 t = (x : ℂ).arg := by
    have e0 : ((value ∘ A.run) t - (value ∘ A.run) 0).arg = (x : ℂ).arg := by
      rw [Function.comp_apply, Function.comp_apply, hv0, hvt, sub_zero]
    exact (hs.2 t ht).trans e0
  have e2 : b.approach 0 t = 2 * (x : ℂ).arg := by
    unfold Passage.approach
    rw [ha, show b.pos t = (x:ℂ) from hvt, show b.pos 0 = 0 from hv0, sub_zero]
    have e3 : Flattening.halfArg .left (x : ℂ) = -(x : ℂ).arg := by
      show -(star (x : ℂ)).arg = _
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [e3]; ring
  have e4 : b.offset = 0 := by show -(0:ℝ) * chi k = 0; ring
  show straightValue k (Side.opp .left) b.offset (b.approach u t - Side.select .left π 0) = _
  rw [hct, e2, e4]
  unfold straightValue arriveHeight period
  cases e
  · have h2 : x < 0 := by simp only [Side.sign] at hex; linarith
    rw [Complex.arg_ofReal_of_neg h2]
    simp only [Side.opp, Side.select, reduceCtorEq, ite_true, ite_false]; push_cast; ring
  · have h2 : 0 ≤ x := by simp only [Side.sign] at hex; linarith
    rw [Complex.arg_ofReal_of_nonneg h2]
    simp only [Side.opp, Side.select, reduceCtorEq, ite_true, ite_false]; push_cast; ring

theorem coverTurn_eq (hx : x ≠ 0) : coverTurn (x:ℂ) = ((2 * π * coverLap x : ℝ) : ℂ) * Complex.I := by
  unfold coverTurn coverLap fullTurn
  have h1 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have h2 : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The principal argument of `1 - exp (φ i)`. -/
theorem arg_one_sub {φ : ℝ} (h : φ ∈ Ioo 0 (2 * π)) : (1 - Complex.exp ((φ:ℂ) * Complex.I)).arg = φ/2 - π/2 := by
  have h1 : 0 < Real.sin (φ/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have h2 : 1 - Complex.exp ((φ:ℂ) * Complex.I) = ((2 * Real.sin (φ/2) : ℝ) : ℂ) * (Complex.cos ((φ/2 - π/2 : ℝ):ℂ) + Complex.sin ((φ/2 - π/2 : ℝ):ℂ) * Complex.I) := by
    have e1 : Real.cos (φ/2 - π/2) = Real.sin (φ/2) := Real.cos_sub_pi_div_two _
    have e2 : Real.sin (φ/2 - π/2) = -Real.cos (φ/2) := Real.sin_sub_pi_div_two _
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, e1, e2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show φ = 2 * (φ/2) by ring, Real.cos_two_mul, Real.sin_two_mul, show 2 * (φ/2)/2 = φ/2 by ring]
    have e3 := Real.sin_sq_add_cos_sq (φ/2)
    generalize Real.sin (φ/2) = S at *
    generalize Real.cos (φ/2) = C at *
    refine Complex.ext ?_ ?_
    · simp [pow_two]; nlinarith
    · simp [pow_two]
  rw [h2, Complex.arg_mul_cos_add_sin_mul_I (by linarith) ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩]

/-- **The argument of the cover at a real point.** -/
theorem coverArgument_real (hx : x ≠ 0) (hn : ∀ n : ℤ, coverLap x ≠ n) :
    coverArgument (x:ℂ) = 2 * π - 2 * (x:ℂ).arg + 2 * π * ⌊coverLap x⌋ := by
  have hpi := Real.two_pi_pos
  set l := coverLap x
  have h1 : 2 * π * (l - ⌊l⌋) ∈ Ioo 0 (2 * π) := by
    have a1 : 0 < l - ⌊l⌋ := lt_of_le_of_ne (sub_nonneg.2 (Int.floor_le l)) fun e => hn _ (sub_eq_zero.1 e.symm)
    have a2 : l - ⌊l⌋ < 1 := by linarith [Int.lt_floor_add_one l]
    exact ⟨mul_pos hpi a1, by nlinarith⟩
  have h2 : Complex.exp (coverTurn (x:ℂ)) = Complex.exp (((2 * π * (l - ⌊l⌋) : ℝ) : ℂ) * Complex.I) := by
    rw [coverTurn_eq hx, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨⌊l⌋, by push_cast; ring⟩
  unfold coverArgument
  rw [h2, arg_one_sub h1, coverTurn_eq hx]
  have h3 : (((2 * π * coverLap x : ℝ) : ℂ) * Complex.I).im = 2 * π * l := by simp [l]
  rw [h3]; ring

/-- **The gap.** -/
theorem gap_eq (h : Arm A) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x) {r : Side} (hex : 0 < r.sign * x) (hn : ∀ n : ℤ, coverLap x ≠ n) {u : ℝ}
    (hu : u ∈ Ico 0 t) : (boundaryPassage k 0 A).arriving k u t .left + chi k * coverArgument (value (A.run t)) - nativeHeight k (e.θ + π) .right =
      (1 + ⌊coverLap x⌋ - e.select (1/2) 0) * period k := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hex
  rw [h.arriving ht hx hex hu, hx, show value (realPt x) = (x:ℂ) from rfl, coverArgument_real hx0 hn]
  unfold arriveHeight nativeHeight period Side.θ
  cases r
  · have h2 : x < 0 := by simp only [Side.sign] at hex; linarith
    rw [Complex.arg_ofReal_of_neg h2]
    cases e <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] <;> push_cast <;> ring
  · have h2 : 0 ≤ x := by simp only [Side.sign] at hex; linarith
    rw [Complex.arg_ofReal_of_nonneg h2]
    cases e <;> simp only [Side.sign, Side.select, reduceCtorEq, ite_true, ite_false] <;> push_cast <;> ring

end IGBlueprint.Lib.N64_4Fin
