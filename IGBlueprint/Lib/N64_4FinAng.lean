import IGBlueprint.Lib.N64_4FinLog
import IGBlueprint.Lib.N62_7FinWnd
import IGBlueprint.Lib.N62_7FinFac

/-!
# Node 64.4: the angle of the outer boundary of a slit, seen from the seed

`exists_angle`: the logarithm of the slit chart, in the coordinate with the seam at infinity, is `0` at the pole and has a strictly increasing
imaginary part along the outer boundary from the right corner to the left corner, where it makes one turn. `yo`: this coordinate.
`real_class`: only the outer boundary goes to the boundary of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ}

theorem translate_back (p : ℂ) (q : Sph) : translate (-p) (translate p q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w => show translate (-p) (translate p (pt w)) = pt w; rw [translate_pt, translate_pt]; congr 1; ring

theorem translate_forth (p : ℂ) (q : Sph) : translate p (translate (-p) q) = q := by
  have := translate_back (-p) q; rwa [neg_neg] at this

theorem qm_inj (p : ℝ) {y y' : ℂ} (h : qm p y = qm p y') : y = y' := by
  have h1 := congrArg exchange (congrArg (translate (-(p:ℂ))) h)
  unfold qm at h1
  rw [translate_back, translate_back, N3_2.exchange_exchange, N3_2.exchange_exchange] at h1
  exact pt_inj h1

/-- Different points of the outer boundary have different values. -/
theorem outer_inj (S : Slit A z x e p) {y y' : ℝ} (hy : y ∈ Ico (yc p e .right) (yc p e .left)) (hy' : y' ∈ Ico (yc p e .right) (yc p e .left))
    (h : ph A z p (y : ℂ) = ph A z p (y' : ℂ)) : y = y' :=
  Complex.ofReal_injective (qm_inj p ((geomStep A z x e p S).2.2 .left .left (outer S hy) (outer S hy')
    (bb_inj S.seed (S.mapsTo (outer S hy).1) (S.mapsTo (outer S hy').1) h)))

/-- The sign of the imaginary part of the Möbius coordinate at a real point. -/
theorem bb_im_neg (hz : z ∈ H) {X : ℝ} (hX : z.re < X) : (bb z (realPt X)).im < 0 := by
  show (((X : ℂ) - z)/((X : ℂ) - star z)).im < 0
  have h1 : (X : ℂ) - star z ≠ 0 := sub_star_ne hz (w := (X:ℂ)) (by simp)
  have h2 := Complex.normSq_pos.2 h1
  have h3 : (0:ℝ) < z.im := hz
  have e1 : (star z).re = z.re := rfl
  have e2 : (star z).im = -z.im := rfl
  rw [Complex.div_im, ← sub_div, div_lt_iff₀ h2, zero_mul]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, e1, e2]
  nlinarith [mul_pos (show 0 < X - z.re by linarith) h3]

/-- Far on the right side of the slit the values are far on the right. -/
theorem late_right (S : Slit A z x e p) : ∀ᶠ y : ℝ in 𝓝[<] (0:ℝ), ∃ X : ℝ, z.re < X ∧ A.hydroChart (qm p (y : ℂ)) = realPt X := by
  have hc : Continuous fun y : ℝ => A.hydroChart (qm p (y : ℂ)) :=
    S.contF.comp_continuous ((qm_cont p).comp Complex.continuous_ofReal) fun y => qm_mem p (ofReal_mem_Hc y)
  set R := |x| + |z.re|
  have hK : IsClosed (pt '' closedBall (0:ℂ) R) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h0 : (fun y : ℝ => A.hydroChart (qm p (y : ℂ))) 0 ∈ (pt '' closedBall (0:ℂ) R)ᶜ := by
    simp only [Complex.ofReal_zero, qm_zero, S.f_pole]
    rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
  have h1 := nhdsWithin_le_nhds (s := Iio (0:ℝ)) (hc.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds h0))
  have h2 : Ioo (yc p e .right) 0 ∈ 𝓝[<] (0:ℝ) := Ioo_mem_nhdsLT (yc_sign S).1
  filter_upwards [h1, h2] with y hy1 hy2
  have hr : 0 < e .right - p := sub_pos.2 S.mid.2
  have hy3 : e .right < -y⁻¹ + p := by
    have h3 : -(e .right - p)⁻¹ < y := hy2.1
    have h4 : (e .right - p) < (-y)⁻¹ := (lt_inv_comm₀ (by linarith [hy2.2]) hr).1 (by linarith)
    rw [inv_neg] at h4; linarith
  have hy1 : A.hydroChart (qm p (y : ℂ)) ∉ pt '' closedBall (0:ℂ) R := hy1
  rw [qm_real p hy2.2.ne] at hy1 ⊢
  obtain ⟨-, h5⟩ := S.out_real (v := -y⁻¹ + p) fun h => absurd h.2 (not_le.2 hy3)
  have h6 := S.re_out.2 hy3
  set X := (hf A ((-y⁻¹ + p : ℝ) : ℂ)).re
  have h7 : A.hydroChart (realPt (-y⁻¹ + p)) = realPt X := by rw [S.f_real, h5]; rfl
  refine ⟨X, ?_, h7⟩
  rw [h7] at hy1
  have h8 : R < |X| := by
    by_contra hn
    exact hy1 ⟨X, by rw [mem_closedBall_zero_iff, Complex.norm_real]; exact not_lt.1 hn, rfl⟩
  have h9 := neg_abs_le x
  have h10 := le_abs_self z.re
  have h11 := abs_nonneg x
  rcases abs_cases X with ⟨h, -⟩ | ⟨h, -⟩
  · simp only [R] at h8; linarith
  · simp only [R] at h8; linarith [abs_nonneg z.re]

/-- **The angle along the outer boundary.** -/
theorem exists_angle (S : Slit A z x e p) (hT : LogLift z A T) : ∃ Λ : ℂ → ℂ, ContinuousOn Λ Hc ∧ (∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y) ∧
    Λ 0 = 0 ∧ StrictMonoOn (fun y : ℝ => (Λ y).im) (Icc (yc p e .right) (yc p e .left)) ∧ Λ (yc p e .left) = Λ (yc p e .right) + 2 * π * Complex.I ∧
    ∀ y ∈ Icc (yc p e .right) (yc p e .left), (Λ (y : ℂ)).re = 0 := by
  obtain ⟨Λ₁, h1, h2⟩ := exists_log_ph S hT
  have hp0 : ph A z p 0 = 1 := by unfold ph; rw [qm_zero, S.f_pole, bb_pole]
  have h0m : (0:ℂ) ∈ Hc := by have := ofReal_mem_Hc 0; rwa [Complex.ofReal_zero] at this
  have he0 : Complex.exp (Λ₁ 0) = 1 := (h2 0 h0m).trans hp0
  let Λ : ℂ → ℂ := fun y => Λ₁ y - Λ₁ 0
  have hc : ContinuousOn Λ Hc := h1.sub continuousOn_const
  have hΛ : ∀ y ∈ Hc, Complex.exp (Λ y) = ph A z p y := fun y hy => by
    show Complex.exp (Λ₁ y - Λ₁ 0) = _
    rw [Complex.exp_sub, he0, div_one, h2 y hy]
  have hΛ0 : Λ 0 = 0 := sub_self _
  obtain ⟨n, hn, hw⟩ := wind S hc hΛ
  set a := yc p e .right
  set b := yc p e .left
  have hab : a < b := (yc_sign S).1.trans (yc_sign S).2
  have hre : ∀ y ∈ Icc a b, (Λ (y:ℂ)).re = 0 := fun y hy => by
    have h := norm_outer S hy
    rwa [← hΛ _ (ofReal_mem_Hc y), Complex.norm_exp, Real.exp_eq_one_iff] at h
  set t : ℝ → ℝ := fun y => (Λ (y:ℂ)).im
  have ht : ContinuousOn t (Icc a b) := Complex.continuous_im.comp_continuousOn
    (hc.comp Complex.continuous_ofReal.continuousOn fun y _ => ofReal_mem_Hc y)
  have hval : ∀ y ∈ Icc a b, Λ (y:ℂ) = (t y : ℝ) * Complex.I := fun y hy =>
    Complex.ext (by simp [hre y hy]) (by simp [t])
  have hbad : ∀ y ∈ Ico a b, ∀ y' ∈ Ico a b, ∀ m : ℤ, t y = t y' + m * (2 * π) → y = y' := by
    intro y hy y' hy' m h
    refine outer_inj S hy hy' ?_
    rw [← hΛ _ (ofReal_mem_Hc y), ← hΛ _ (ofReal_mem_Hc y'), hval y (Ico_subset_Icc_self hy), hval y' (Ico_subset_Icc_self hy'), h,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  have htn : t b = t a + n * (2 * π) := by
    have := congrArg Complex.im hw
    simpa [t] using this
  have hpi := Real.two_pi_pos
  have ha' : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hnab : t b ≠ t a := fun h => by
    rcases hn with rfl | rfl <;> push_cast at htn <;> linarith
  have hinj : InjOn t (Icc a b) := by
    have key : ∀ y ∈ Ico a b, t y ≠ t b := fun y hy h => by
      have h3 := hbad y hy a ha' n (h.trans htn)
      rw [h3] at h; exact hnab h.symm
    intro y hy y' hy' h
    rcases hy.2.eq_or_lt with h3 | h3 <;> rcases hy'.2.eq_or_lt with h4 | h4
    · rw [h3, h4]
    · rw [h3] at h; exact absurd h.symm (key y' ⟨hy'.1, h4⟩)
    · rw [h4] at h; exact absurd h (key y ⟨hy.1, h3⟩)
    · exact hbad y ⟨hy.1, h3⟩ y' ⟨hy'.1, h4⟩ 0 (by rw [h]; simp)
  have h0 : (0:ℝ) ∈ Icc a b := ⟨(yc_sign S).1.le, (yc_sign S).2.le⟩
  have ht0 : t 0 = 0 := by simp only [t, Complex.ofReal_zero, hΛ0, Complex.zero_im]
  -- just before the pole the angle is negative
  obtain ⟨y₀, hy₀, hneg⟩ : ∃ y ∈ Ioo a 0, t y < 0 := by
    have h3 : Ioo a 0 ∈ 𝓝[<] (0:ℝ) := Ioo_mem_nhdsLT (yc_sign S).1
    have h4 : ∀ᶠ y in 𝓝[<] (0:ℝ), t y ∈ Ioo (-π) π := by
      have h5 : Tendsto t (𝓝[<] (0:ℝ)) (𝓝 (t 0)) := by
        refine (ht 0 h0).tendsto.mono_left ?_
        rw [← nhdsWithin_Ioo_eq_nhdsLT (yc_sign S).1]
        exact nhdsWithin_mono _ fun y hy => ⟨hy.1.le, (hy.2.trans (yc_sign S).2).le⟩
      rw [ht0] at h5
      exact h5.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have h3' : ∀ᶠ y in 𝓝[<] (0:ℝ), y ∈ Ioo a 0 := h3
    obtain ⟨y, h5, h6, X, h7, h8⟩ := (h3'.and (h4.and (late_right S))).exists
    refine ⟨y, h5, ?_⟩
    have hyI : y ∈ Icc a b := ⟨h5.1.le, (h5.2.trans (yc_sign S).2).le⟩
    have h9 : (ph A z p (y : ℂ)).im < 0 := by unfold ph; rw [h8]; exact bb_im_neg S.seed h7
    rw [← hΛ _ (ofReal_mem_Hc y), hval y hyI, Complex.exp_ofReal_mul_I_im] at h9
    by_contra hn
    exact absurd h9 (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hn) h6.2.le))
  have hyI : y₀ ∈ Icc a b := ⟨hy₀.1.le, (hy₀.2.trans (yc_sign S).2).le⟩
  have hmono : StrictMonoOn t (Icc a b) := by
    rcases ht.strictMonoOn_of_injOn_Icc' hab.le hinj with h3 | h3
    · exact h3
    · have := h3 hyI h0 hy₀.2
      rw [ht0] at this; linarith
  refine ⟨Λ, hc, hΛ, hΛ0, hmono, ?_, hre⟩
  have h3 := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hn1 : n = 1 := hn.resolve_right fun h => by rw [h] at htn; push_cast at htn; linarith
  rw [hw, hn1]; push_cast; ring

/-! ### The coordinate -/

/-- The coordinate with the seam at infinity. -/
def yo (p : ℝ) (q : Sph) : ℂ := wc (translate (-(p:ℂ)) q)

theorem back_ne {q : Sph} (hq : q ≠ realPt p) : translate (-(p:ℂ)) q ≠ pt 0 := fun h => hq <| by
  rw [← translate_forth (p:ℂ) q, h, translate_pt, zero_add]; rfl

theorem qm_yo {q : Sph} (hq : q ≠ realPt p) : qm p (yo p q) = q := by
  unfold qm yo
  rw [← eq_exchange (back_ne hq), translate_forth]

theorem yo_cont {F : ℝ → Sph} {I : Set ℝ} (hF : ContinuousOn F I) (h : ∀ s ∈ I, F s ≠ realPt p) : ContinuousOn (fun s => yo p (F s)) I :=
  fun s hs => ContinuousAt.comp_continuousWithinAt (g := wc) (f := fun s => translate (-(p:ℂ)) (F s)) (continuousAt_wc (back_ne (h s hs)))
    ((N5_2.continuous_translate _).comp_continuousOn hF s hs)

theorem yo_pole (p : ℝ) : yo p pole = 0 := by unfold yo; rw [translate_pole, wc_pole]

theorem yo_pt {v : ℂ} (hv : v ≠ p) : yo p (pt v) = -(v - p)⁻¹ := by
  unfold yo; rw [translate_pt, ← sub_eq_add_neg, wc_pt (sub_ne_zero.2 hv)]

theorem yo_real {v : ℝ} (hv : v ≠ p) : yo p (realPt v) = ((-(v - p)⁻¹ : ℝ) : ℂ) := by
  rw [show realPt v = pt (v:ℂ) from rfl, yo_pt (by exact_mod_cast hv)]; push_cast; rfl

theorem yo_mem {q : Sph} (hq : q ∈ closure half) (h : q ≠ realPt p) : yo p q ∈ Hc := by
  induction q using OnePoint.rec with
  | infty => rw [show (OnePoint.infty : Sph) = pole from rfl, yo_pole]; have := ofReal_mem_Hc 0; rwa [Complex.ofReal_zero] at this
  | coe v =>
    have hv : 0 ≤ v.im := closure_half_im hq
    rw [show (OnePoint.some v : Sph) = pt v from rfl, yo_pt fun e => h (by rw [e]; rfl)]
    show 0 ≤ (-(v - p)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg hv (Complex.normSq_nonneg _)

theorem frontier_half_not {q : Sph} (h : q ∈ half) : q ∉ frontier half := fun h' => by
  rw [N17_2Far.isOpen_half.frontier_eq] at h'; exact h'.2 h

/-- **Only the outer boundary goes to the boundary.** -/
theorem real_class (S : Slit A z x e p) {q : Sph} (hq : q ∈ closure half) (h : A.hydroChart q ∈ frontier half) (hqp : q ≠ realPt p) :
    q = pole ∨ ∃ v : ℝ, q = realPt v ∧ (v ≤ e .left ∨ e .right ≤ v) := by
  induction q using OnePoint.rec with
  | infty => exact .inl rfl
  | coe v =>
    right
    have hv : 0 ≤ v.im := closure_half_im hq
    rcases hv.eq_or_lt with h0 | h0
    · refine ⟨v.re, ?_, ?_⟩
      · show pt v = pt _; congr 1; exact Complex.ext (by simp) (by simp [← h0])
      · by_contra hn
        rw [not_or, not_le, not_le] at hn
        have e1 : (OnePoint.some v : Sph) = realPt v.re := by
          show pt v = pt _; congr 1; exact Complex.ext (by simp) (by simp [← h0])
        rw [e1] at h
        have h1 := S.inner_mem (v := v.re) ⟨hn.1.le, hn.2.le⟩
        obtain ⟨s, hs, h2⟩ := h1
        rcases N17_2Far.frontier_half_cases h with h3 | ⟨r, h3⟩
        · have h4 : A.hydroChart (realPt v.re) = pole := h3
          rw [S.f_real] at h4; exact OnePoint.coe_ne_infty _ h4
        · rw [h3] at h2
          have h4 := (S.run_real hs h2).2
          rw [h4] at h3
          rcases (S.corner _).1 h3 with h5 | h5
          · exact hn.1.ne' h5
          · exact hn.2.ne h5
    · exfalso
      have h1 := S.f_pt hv
      have h2 : A.hydroChart (OnePoint.some v) ∈ half := by
        rw [show (OnePoint.some v : Sph) = pt v from rfl, h1]
        exact ⟨_, (S.ext_sub_H (S.bij.mapsTo h0)).1, rfl⟩
      exact frontier_half_not h2 h

/-- The coordinates of the outer boundary points. -/
theorem yo_outer (S : Slit A z x e p) {v : ℝ} : (v ≤ e .left → v ≠ p ∧ -(v - p)⁻¹ ∈ Ioc 0 (yc p e .left)) ∧
    (e .right ≤ v → v ≠ p ∧ -(v - p)⁻¹ ∈ Ico (yc p e .right) 0) := by
  have h1 := S.mid
  constructor
  · intro h
    have h2 : 0 < p - v := by linarith [h1.1]
    have h3 : 0 < p - e .left := by linarith [h1.1]
    have e1 : ∀ w : ℝ, -(w - p)⁻¹ = (p - w)⁻¹ := fun w => by rw [← inv_neg, neg_sub]
    refine ⟨by linarith, ?_⟩
    unfold yc
    rw [e1, e1]
    exact ⟨inv_pos.2 h2, (inv_le_inv₀ h2 h3).2 (by linarith)⟩
  · intro h
    have h2 : 0 < v - p := by linarith [h1.2]
    have h3 : 0 < e .right - p := by linarith [h1.2]
    refine ⟨by linarith, ?_, by simpa using h2⟩
    unfold yc
    exact neg_le_neg ((inv_le_inv₀ h2 h3).2 (by linarith))

end IGBlueprint.Lib.N64_4Fin
