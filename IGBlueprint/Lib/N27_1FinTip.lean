import IGBlueprint.Lib.N27_1FinArg

/-!
# Node 27.1: the exterior mean at the tip, read in the corridor

`Corr.tip_lim`: near the origin of the corridor the exterior mean minus `χ` times the argument of
the corridor has the boundary behaviour of the chordal heights `-λ`, `λ`, also at the origin itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem cis_eq_one_of_argOf {x y : ℝ} {w : ℂ} (hx : ArgOf x w) (hy : ArgOf y w) (h : |x - y| < 1) :
    x = y := by
  have h0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have h1 : cis x = cis y := mul_left_cancel₀ h0 (hx.2.symm.trans hy.2)
  have h2 : Real.cos (x - y) = 1 := by
    have h3 : cis (x - y) = 1 := by
      unfold cis at h1 ⊢
      push_cast
      rw [sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    have := congrArg Complex.re h3
    unfold cis at this
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
  have h3 := abs_lt.1 h
  have hp := Real.pi_gt_three
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
  linarith

section Tip

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

omit C L in
theorem contAt_S0 {ℓ : ℂ → ℂ} (h : DifferentiableOn ℂ ℓ (S0 δ)) {u : ℂ} (hu : u ∈ S0 δ) :
    ContinuousAt ℓ u := (h.differentiableAt ((isOpen_S0 δ).mem_nhds hu)).continuousAt

/-- The real part of the first logarithm vanishes on the base; the argument of the derivative of
the opening map is the argument of the map plus a quarter turn; the corridor map has positive
derivative. -/
theorem Corr.real_base {x : ℝ} (hx : x ∈ Ioo (-δ) δ) (h2 : |(ℓ₂ x).im - ((ℓ₁ x).im + π / 2)| < 1)
    (h3 : |(ℓ₃ x).im - 0| < 1) :
    (ℓ₁ x).re = 0 ∧ (ℓ₂ x).im = (ℓ₁ x).im + π / 2 ∧ (ℓ₃ x).im = 0 := by
  have hz := C.hz
  have hxb := C.chart.real_mem hx
  have hx0 : (x : ℂ) ∈ S0 δ := Or.inr hxb
  set y : ℝ := (hat G k₀ x).re with hy
  have hyx : hat G k₀ x = (y : ℂ) := C.chart.hat_real hx
  have e1 := L.e1 x hx0
  have e2 := L.e2 x hx0
  have e3 := L.e3 x hx0
  rw [hyx] at e1 e2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := N24_1Fin.norm_f_real hz y
    rw [← e1, Complex.norm_exp, Real.exp_eq_one_iff] at h1
    exact h1
  · have hd : (y : ℂ) - star o.z ≠ 0 := by rw [← hyx]; exact C.hat_pole hx0
    have hd' : (y : ℂ) - o.z ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    have h4 : deriv o.f y = ((2 * o.z.im / Complex.normSq ((y : ℂ) - o.z) : ℝ) : ℂ) * (o.f y * Complex.I) := by
      rw [N24_1Fin.deriv_f o hd]
      have h5 : ((Complex.normSq ((y : ℂ) - o.z) : ℝ) : ℂ) = ((y : ℂ) - o.z) * ((y : ℂ) - star o.z) := by
        rw [← Complex.mul_conj]; congr 1; simp
      have h6 : o.z - star o.z = 2 * o.z.im * Complex.I := by
        apply Complex.ext <;> simp; ring
      unfold Opening.f
      push_cast
      rw [show (starRingEnd ℂ) o.z = star o.z from rfl, h5, h6]
      field_simp
    refine cis_eq_one_of_argOf (argOf_im e2) ?_ h2
    rw [h4]
    have h7 : (0 : ℝ) < 2 * o.z.im / Complex.normSq ((y : ℂ) - o.z) :=
      div_pos (by linarith) (Complex.normSq_pos.2 hd')
    have h8 : ArgOf 0 ((2 * o.z.im / Complex.normSq ((y : ℂ) - o.z) : ℝ) : ℂ) := by
      have := argOf_of_pos (x := 0) h7
      simpa [cis] using this
    have h9 : ArgOf (π / 2) Complex.I := by
      have := argOf_of_pos (r := 1) (x := π / 2) one_pos
      have e : cis (π / 2) = Complex.I := by
        unfold cis; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
      rwa [e, Complex.ofReal_one, one_mul] at this
    have := N29_1.argOf_product h8 (N29_1.argOf_product (argOf_im e1) h9)
    simpa using this
  · obtain ⟨a, ha, hda⟩ := C.chart.hat_deriv hx
    rw [hda.deriv] at e3
    refine cis_eq_one_of_argOf (argOf_im e3) ?_ h3
    have := argOf_of_pos (x := 0) ha
    simpa [cis] using this

/-- The derivative of the first logarithm at the tip. -/
theorem Corr.deriv_log : ∃ c : ℝ, 0 < c ∧ HasDerivAt ℓ₁ (c * Complex.I) 0 := by
  have hδ := C.chart.pos
  have h00 := zero_mem_S0 hδ
  have h0 : hat G k₀ 0 = 0 := C.chart.hat_zero
  obtain ⟨a, ha, hda⟩ := C.chart.hat_deriv (x := 0) ⟨by linarith, hδ⟩
  rw [Complex.ofReal_zero] at hda
  have hd1 := (L.d1.differentiableAt ((isOpen_S0 δ).mem_nhds h00)).hasDerivAt
  have hf : HasDerivAt o.f (deriv o.f 0) (hat G k₀ 0) := by
    rw [h0]
    have := C.hat_pole h00
    rw [h0] at this
    exact (f_diffAt this).hasDerivAt
  have h1 : HasDerivAt (fun u => Complex.exp (ℓ₁ u)) (deriv o.f 0 * a) 0 :=
    (hf.comp (0 : ℂ) hda).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((isOpen_S0 δ).mem_nhds h00) fun u hu => L.e1 u hu)
  have h2 := hd1.cexp.unique h1
  have h3 : deriv o.f 0 = Complex.exp (ℓ₂ 0) := by rw [L.e2 0 h00, h0]
  have h4 : Complex.exp (ℓ₂ 0) = ((Real.exp (ℓ₂ 0).re : ℝ) : ℂ) * (Complex.exp (ℓ₁ 0) * Complex.I) := by
    have e : ℓ₂ 0 = ((ℓ₂ 0).re : ℂ) + (ℓ₁ 0 + (π / 2 : ℝ) * Complex.I) := by
      apply Complex.ext
      · simp [L.n1]
      · rw [L.n2]; simp [L.n1]
    conv_lhs => rw [e]
    rw [Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]
    congr 2
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  refine ⟨Real.exp (ℓ₂ 0).re * a, by positivity, ?_⟩
  have h5 : deriv ℓ₁ 0 = ((Real.exp (ℓ₂ 0).re * a : ℝ) : ℂ) * Complex.I := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (ℓ₁ 0))
    rw [h2, h3, h4]; push_cast; ring
  rw [← h5]; exact hd1

end Tip

/-- `1 - cis β` read as a multiple of `cis ((β - π) / 2)`. -/
theorem one_sub_cis (β : ℝ) : 1 - cis β = ((2 * Real.sin (β / 2) : ℝ) : ℂ) * cis ((β - π) / 2) := by
  have h1 : cis ((β - π) / 2) = -Complex.I * cis (β / 2) := by
    unfold cis
    rw [show (((β - π) / 2 : ℝ) : ℂ) * Complex.I = ((β / 2 : ℝ) : ℂ) * Complex.I - (π / 2 : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_sub]
    have : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
    rw [this, div_eq_mul_inv, Complex.inv_I]; ring
  have h2 : cis β = cis (β / 2) * cis (β / 2) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : cis (β / 2) = Real.cos (β / 2) + Real.sin (β / 2) * Complex.I := by
    unfold cis; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h4 : ((Real.cos (β / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (β / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (β / 2)
  rw [h1, h2, h3]
  push_cast at h4 ⊢
  linear_combination -h4 + (Complex.sin (β / 2) ^ 2) * Complex.I_sq

/-- **The boundary behaviour at the tip.** -/
theorem Corr.tip_lim {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) {o : Opening}
    {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr (e.trace τ) o s G k₀ Q δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
    (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {p : Seed} (hp : Flat p) (ho : o.a.w = -e.U τ)
    (hX : e.X τ ∈ Ioo 0 (2 * π)) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ x ∈ Ioo (-ε) ε,
      Tendsto (fun u : ℂ => e.extMean p τ (phys (e.trace τ) o (G u)) - p.σ * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u -
        (π / Real.sqrt p.q - 2 / Real.sqrt p.q * u.arg)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have h := hull_trace hg hτ
  have hδ := C.chart.pos
  have h00 := zero_mem_S0 hδ
  have hN := (isOpen_S0 δ).mem_nhds h00
  obtain ⟨c, hc, hdc⟩ := C.deriv_log L
  -- the first factor
  set ℓ : ℂ → ℂ := fun u => ℓ₁ u + e.U τ * Complex.I with hℓ
  have hℓ0 : ℓ 0 = 0 := by rw [hℓ]; simp only; rw [L.n1, ho]; push_cast; ring
  have hℓd : DifferentiableOn ℂ (fun u => Complex.exp (ℓ u)) (S0 δ) := (L.d1.add_const _).cexp
  set q : ℂ → ℂ := fun u => -dslope (fun u => Complex.exp (ℓ u)) 0 u with hq
  have hqd : DifferentiableOn ℂ q (S0 δ) := ((Complex.differentiableOn_dslope hN).2 hℓd).neg
  have hq1 : ∀ u, 1 - Complex.exp (ℓ u) = u * q u := by
    intro u
    have h1 := sub_smul_dslope (fun u => Complex.exp (ℓ u)) 0 u
    simp only [sub_zero, smul_eq_mul, hℓ0, Complex.exp_zero] at h1
    rw [hq]; simp only; linear_combination h1
  have hq0 : q 0 = -(c * Complex.I) := by
    have h1 : HasDerivAt (fun u => Complex.exp (ℓ u)) (Complex.exp (ℓ 0) * (c * Complex.I)) 0 :=
      (hdc.add_const _).cexp
    rw [hq]; simp only; rw [dslope_same, h1.deriv, hℓ0, Complex.exp_zero, one_mul]
  have hq0s : q 0 ∈ Complex.slitPlane := by
    rw [hq0]; refine Complex.mem_slitPlane_iff.2 (Or.inr ?_); simp [hc.ne']
  have hq0a : (q 0).arg = -(π / 2) := by
    rw [hq0, show -((c : ℂ) * Complex.I) = (c : ℂ) * (-Complex.I) by ring, Complex.arg_real_mul _ hc,
      Complex.arg_neg_I]
  have cq : ContinuousAt q 0 := contAt_S0 hqd h00
  -- the mark
  set v : ℂ → ℂ := fun u => 1 - Complex.exp (ℓ₁ u) * cis (e.V τ) with hv
  have c1 : ContinuousAt ℓ₁ 0 := contAt_S0 L.d1 h00
  have cv : ContinuousAt v 0 := continuousAt_const.sub (c1.cexp.mul continuousAt_const)
  have hv0 : v 0 = 1 - cis (e.X τ) := by
    rw [hv]; simp only
    rw [L.n1, ho]
    unfold cis PlaneRay.V
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hv0s : v 0 ∈ Complex.slitPlane := by
    rw [hv0]
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    unfold cis
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, sub_pos]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hX.1, Real.pi_pos]) hX.2).1 h1
    exact hX.1.ne' this
  -- the good neighbourhood
  have cim : ∀ {f : ℂ → ℂ}, ContinuousAt f 0 → ContinuousAt (fun u => (f u).im) 0 := fun hf =>
    Complex.continuous_im.continuousAt.comp hf
  have ev1 : ∀ᶠ u in 𝓝 (0 : ℂ), q u ∈ Complex.slitPlane := cq.eventually (Complex.isOpen_slitPlane.mem_nhds hq0s)
  have ev2 : ∀ᶠ u in 𝓝 (0 : ℂ), v u ∈ Complex.slitPlane := cv.eventually (Complex.isOpen_slitPlane.mem_nhds hv0s)
  have caq : ContinuousAt (fun u => (q u).arg) 0 := (Complex.continuousAt_arg hq0s).comp cq
  have near : ∀ {f : ℂ → ℝ} {a : ℝ}, ContinuousAt f 0 → f 0 = a → ∀ r > 0, ∀ᶠ u in 𝓝 (0 : ℂ), |f u - a| < r := by
    intro f a hf hfa r hr
    have := (Metric.continuousAt_iff'.1 hf) r hr
    simpa [Real.dist_eq, hfa] using this
  have ev3 := near (f := fun u => (q u).arg - (((ℓ₁ u).im + e.U τ - π) / 2)) (a := 0)
    (caq.sub ((((cim c1).add continuousAt_const).sub continuousAt_const).div_const 2))
    (by rw [hq0a, L.n1, ho]; simp; ring) 1 one_pos
  have ev4 := near (f := fun u => (ℓ₂ u).im - ((ℓ₁ u).im + π / 2)) (a := 0)
    ((cim (contAt_S0 L.d2 h00)).sub ((cim c1).add continuousAt_const))
    (by rw [L.n2, L.n1]; simp) 1 one_pos
  have ev5 := near (f := fun u => (ℓ₃ u).im) (a := 0) (cim (contAt_S0 L.d3 h00)) L.n3 1 one_pos
  have hr0 : 0 < min (min (π / 2) (e.X τ)) (2 * π - e.X τ) :=
    lt_min (lt_min (by positivity) hX.1) (by linarith [hX.2])
  have ev6 := near (f := fun u => (ℓ₁ u).im + e.U τ) (a := 0) ((cim c1).add continuousAt_const)
    (by rw [L.n1, ho]; simp) _ hr0
  have ev7 := near (f := fun u => (q u).arg) (a := -(π / 2)) caq hq0a (π / 2) (by positivity)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and ev7)))))).and
      (Filter.eventually_mem_set.2 (ball_mem_nhds (0 : ℂ) hδ)))
  refine ⟨min ε δ, lt_min hε hδ, min_le_right _ _, fun x hx => ?_⟩
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨by linarith [hx.1, min_le_left ε δ], by linarith [hx.2, min_le_left ε δ]⟩
  -- the continuous expression of the difference
  set Ψ : ℂ → ℝ := fun u => p.C + (e.U τ + p.ρ * e.V τ / 2) / Real.sqrt p.q -
    2 / Real.sqrt p.q * (q u).arg - p.ρ / Real.sqrt p.q * (v u).arg + 2 * p.σ * (ℓ₁ u).im -
    p.σ * (ℓ₂ u).im - p.σ * (ℓ₃ u).im - π / Real.sqrt p.q with hΨ
  have hball : ∀ u ∈ ball (0 : ℂ) ε, u ∈ S0 δ := fun u hu => Or.inr (hb u hu).2
  have hΨc : ContinuousAt Ψ x := by
    obtain ⟨⟨b1, b2, -⟩, -⟩ := hb x hxb
    have hxS := hball x hxb
    have d1 := contAt_S0 L.d1 hxS
    have hc' : ∀ {f : ℂ → ℂ}, ContinuousAt f (x : ℂ) → ContinuousAt (fun u => (f u).im) (x : ℂ) := fun hf =>
      Complex.continuous_im.continuousAt.comp hf
    have dq : ContinuousAt (fun u => (q u).arg) (x : ℂ) :=
      (Complex.continuousAt_arg b1).comp (contAt_S0 hqd hxS)
    have dv : ContinuousAt (fun u => (v u).arg) (x : ℂ) :=
      (Complex.continuousAt_arg b2).comp (continuousAt_const.sub (d1.cexp.mul continuousAt_const))
    exact (((((continuousAt_const.sub (continuousAt_const.mul dq)).sub (continuousAt_const.mul dv)).add
      (continuousAt_const.mul (hc' d1))).sub (continuousAt_const.mul (hc' (contAt_S0 L.d2 hxS)))).sub
        (continuousAt_const.mul (hc' (contAt_S0 L.d3 hxS)))).sub continuousAt_const
  have hΨ0 : Ψ x = 0 := by
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, -⟩, -⟩ := hb x hxb
    rw [sub_zero] at b3 b4 b5 b6
    have hxδ : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1, min_le_right ε δ], by linarith [hx.2, min_le_right ε δ]⟩
    obtain ⟨r1, r2, r3⟩ := C.real_base L hxδ b4 (by rwa [sub_zero])
    set β := (ℓ₁ x).im + e.U τ with hβ
    have hb6 := abs_lt.1 b6
    have m1 := min_le_left (min (π / 2) (e.X τ)) (2 * π - e.X τ)
    have m2 := min_le_right (min (π / 2) (e.X τ)) (2 * π - e.X τ)
    have m3 := min_le_left (π / 2) (e.X τ)
    have m4 := min_le_right (π / 2) (e.X τ)
    have hexp : Complex.exp (ℓ x) = cis β := by
      unfold cis
      congr 1
      apply Complex.ext <;> simp [hℓ, r1, hβ]
    have haq : (q x).arg = (β - π) / 2 := by
      by_cases hx0 : x = 0
      · have : β = 0 := by rw [hβ, hx0, Complex.ofReal_zero, L.n1, ho]; simp
        rw [hx0, Complex.ofReal_zero, hq0a, this]; ring
      · -- `q x` is a real multiple of `cis ((β - π) / 2)`
        have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
        have h1 : q x = ((2 * Real.sin (β / 2) / x : ℝ) : ℂ) * cis ((β - π) / 2) := by
          have h2 := hq1 x
          rw [hexp, one_sub_cis] at h2
          push_cast at h2 ⊢
          field_simp
          linear_combination -h2
        have hqx : q x ≠ 0 := Complex.slitPlane_ne_zero b1
        have h3 : (0 : ℝ) < 2 * Real.sin (β / 2) / x := by
          rcases lt_trichotomy (2 * Real.sin (β / 2) / x) 0 with h4 | h4 | h4
          · exfalso
            have h5 : q x = ((-(2 * Real.sin (β / 2) / x) : ℝ) : ℂ) * cis ((β - π) / 2 + π) := by
              rw [h1]; unfold cis; push_cast
              rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
            have h6 := argOf_of_pos (x := (β - π) / 2 + π) (neg_pos.2 h4)
            rw [← h5] at h6
            have h7 : Real.cos ((q x).arg - ((β - π) / 2)) = -1 := by
              have h8 := argOf_arg hqx
              have h9 : cis (q x).arg = cis ((β - π) / 2 + π) :=
                mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hqx) (h8.2.symm.trans h6.2)
              have h10 : cis ((q x).arg - ((β - π) / 2)) = -1 := by
                unfold cis at h9 ⊢
                push_cast at h9 ⊢
                rw [sub_mul, Complex.exp_sub, h9, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
                field_simp
              have := congrArg Complex.re h10
              unfold cis at this
              rwa [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at this
            have h8 : 0 < Real.cos ((q x).arg - ((β - π) / 2)) := by
              have h9 := abs_lt.1 b3
              refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_three]
            linarith
          · rw [h4, Complex.ofReal_zero, zero_mul] at h1; exact absurd h1 hqx
          · exact h4
        have h4 := argOf_of_pos (x := (β - π) / 2) h3
        rw [← h1] at h4
        exact cis_eq_one_of_argOf (argOf_arg hqx) h4 b3
    have hav : (v x).arg = (β + e.X τ - π) / 2 := by
      have h1 : v x = 1 - cis (β + e.X τ) := by
        rw [hv]; simp only
        congr 1
        unfold cis PlaneRay.V
        rw [← Complex.exp_add]
        congr 1
        apply Complex.ext
        · simp [r1]
        · simp [hβ]; ring
      rw [h1, N21_1.arg_one_sub_cis ⟨by linarith, by linarith⟩]; ring
    rw [hΨ]; simp only
    rw [haq, hav, r2, r3]
    have hV : e.V τ = e.U τ + e.X τ := rfl
    have hθ : (ℓ₁ x).im = β - e.U τ := by rw [hβ]; ring
    rw [hθ, hV]
    have hσ : p.σ = (p.ρ + 2) / (2 * Real.sqrt p.q) := by
      have h1 : p.r / fullTurn = p.σ := by
        have := hp.a
        unfold Seed.a Seed.A at this
        linarith
      rw [← h1]
      unfold Seed.r fullTurn
      rw [show lam p.q = π / Real.sqrt p.q from rfl]
      have := Real.pi_pos
      field_simp
    unfold Seed.C
    rw [hσ]
    by_cases hsq : Real.sqrt p.q = 0
    · rw [hsq]; simp
    · field_simp
      ring
  have hlim : Tendsto Ψ (𝓝[H] (x : ℂ)) (𝓝 0) := by
    rw [← hΨ0]; exact hΨc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)] with u hu hub
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, -⟩ := hb u hub
  have hu0 : (0 : ℝ) < u.im := hu
  have hne : u ≠ 0 := fun h => by rw [h] at hu0; simp at hu0
  have hζ := C.zet_mem L hu
  have hE := E_zet ℓ₁ u
  have ha1 : (1 - E (zet ℓ₁ u) * cis (e.U τ)).arg = u.arg + (q u).arg := by
    have h1 : 1 - E (zet ℓ₁ u) * cis (e.U τ) = u * q u := by
      rw [← hq1, hE, hℓ]; simp only; rw [Complex.exp_add]; rfl
    have h2 := Complex.arg_lt_pi_iff.2 (Or.inr hu0.ne')
    have h3 : 0 < u.arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hu0.le) fun h4 => ?_
      have := (Complex.arg_eq_zero_iff.1 h4.symm).2
      linarith
    have h4 := abs_lt.1 b7
    rw [h1, Complex.arg_mul hne (Complex.slitPlane_ne_zero b1) ⟨by linarith, by linarith⟩]
  rw [C.phys_zet L hu, extMean_eq hg hτ hp (h.F_mem (E_mem_punc hζ)), h.J_F (E_mem_punc hζ), ha1]
  unfold aC turnArg
  rw [zet_re, hΨ]; simp only
  rw [show v u = 1 - E (zet ℓ₁ u) * cis (e.V τ) by rw [hE]]
  ring

end IGBlueprint.Lib.N27_1Fin
