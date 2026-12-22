import IGBlueprint.Lib.N27_1FinArg
import IGBlueprint.Lib.N27_1FinBdv

/-!
# Node 27.3: a chart at the tip of a hull

`Tip K o G k₀ δ`: a conformal map `G` of the half-plane, flat at the origin, read in the opening `o`
of the hull `K`. This is the tip part of the corridor of node 27.1, without its wall: the logarithms
`Logs`, the argument `aC` of the derivative of the physical chart (`Tip.aC_lift`), and the boundary
behaviour of the physical chart at the tip (`Tip.tip_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

/-- A chart of the half-plane at the tip of a hull, read in the opening `o`. -/
structure Tip (K : Set ℂ) (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) : Prop where
  hull : Hull K
  hz : 0 < o.z.im
  chart : CapChart G δ k₀
  ne : ∀ u ∈ H, o.f (G u) ≠ 0
  small : ∀ u ∈ ball (0 : ℂ) δ, ‖k₀ u‖ < o.z.im

section Data

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
include C

theorem Tip.dom {u : ℂ} (hu : u ∈ S0 δ) : 0 < u.im ∨ u ∈ ball (0 : ℂ) δ := hu

theorem Tip.hat_diff : DifferentiableOn ℂ (hat G k₀) (S0 δ) := fun u hu =>
  (C.chart.analyticAt (C.dom hu)).differentiableAt.differentiableWithinAt

theorem Tip.hat_deriv_ne {u : ℂ} (hu : u ∈ S0 δ) : deriv (hat G k₀) u ≠ 0 := by
  rcases hu with h1 | h1
  · have h2 : hat G k₀ =ᶠ[𝓝 u] G := eventuallyEq_of_mem (isOpen_H.mem_nhds h1) fun w hw => hat_up hw
    rw [h2.deriv_eq]
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_H C.chart.diff C.chart.inj h1
  · have h2 : hat G k₀ =ᶠ[𝓝 u] k₀ :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds h1) fun w hw => C.chart.hat_ball hw
    rw [h2.deriv_eq]
    have hd := C.chart.flat.diff
    have hi := C.chart.flat.inj
    rw [ball_zero_cast] at hd hi
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h1

/-- The opening map is holomorphic without zeros along the corridor. -/
theorem Tip.hat_pole {u : ℂ} (hu : u ∈ S0 δ) : hat G k₀ u - star o.z ≠ 0 := by
  have hz := C.hz
  intro h
  have h1 : (hat G k₀ u).im = -o.z.im := by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  rcases hu with h2 | h2
  · have h3 : 0 < (hat G k₀ u).im := by rw [hat_up h2]; exact C.chart.maps h2
    linarith
  · have h3 := C.small u h2
    rw [← C.chart.hat_ball h2] at h3
    have h4 := Complex.abs_im_le_norm (hat G k₀ u)
    rw [h1, abs_neg, abs_of_pos hz] at h4
    linarith

theorem Tip.f_ne {u : ℂ} (hu : u ∈ S0 δ) : o.f (hat G k₀ u) ≠ 0 := by
  have hz := C.hz
  rcases hu with h2 | h2
  · rw [hat_up h2]; exact C.ne u h2
  · intro h
    have h1 := C.hat_pole (Or.inr h2)
    have h3 : hat G k₀ u = o.z := by
      unfold Opening.f at h
      rcases div_eq_zero_iff.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · have := N24_1Fin.norm_pole hz; rw [h, norm_zero] at this; norm_num at this
        · exact sub_eq_zero.1 h
      · exact absurd h h1
    have h4 := C.small u h2
    rw [← C.chart.hat_ball h2, h3] at h4
    have h5 := (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
    linarith

/-- The three normalized logarithms. -/
theorem Tip.exists_logs : ∃ ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ,
    (DifferentiableOn ℂ ℓ₁ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₁ u) = o.f (hat G k₀ u)) ∧
      ℓ₁ 0 = o.a.w * Complex.I) ∧
    (DifferentiableOn ℂ ℓ₂ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₂ u) = deriv o.f (hat G k₀ u)) ∧
      (ℓ₂ 0).im = o.a.w + π / 2) ∧
    (DifferentiableOn ℂ ℓ₃ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) ∧
      (ℓ₃ 0).im = 0) := by
  have hz := C.hz
  have hδ := C.chart.pos
  have h0 : hat G k₀ 0 = 0 := C.chart.hat_zero
  have hform : ∀ u ∈ S0 δ, deriv o.f (hat G k₀ u) =
      o.poleImage * (o.z - star o.z) / (hat G k₀ u - star o.z) ^ 2 := fun u hu =>
    N24_1Fin.deriv_f o (C.hat_pole hu)
  obtain ⟨ℓ₁, a1, a2, a3⟩ := log_S0 (g := fun u => o.f (hat G k₀ u)) hδ
    (fun u hu => ((f_diffAt (C.hat_pole hu)).comp u
      (C.chart.analyticAt (C.dom hu)).differentiableAt).differentiableWithinAt) (fun u hu => C.f_ne hu)
    (c := o.a.w * Complex.I) (by rw [h0, N24_1Fin.f_zero hz]; rfl)
  obtain ⟨ℓ₂, b1, b2, b3⟩ := log_S0 (g := fun u => o.poleImage * (o.z - star o.z) / (hat G k₀ u - star o.z) ^ 2) hδ
    (by
      have e1 : DifferentiableOn ℂ (fun u => (hat G k₀ u - star o.z) ^ 2) (S0 δ) :=
        (C.hat_diff.sub_const _).pow 2
      exact (differentiableOn_const _).div e1 fun u hu => pow_ne_zero 2 (C.hat_pole hu))
    (fun u hu => by
      refine div_ne_zero (mul_ne_zero (N24_1Fin.pole_ne_zero hz) ?_) (pow_ne_zero 2 (C.hat_pole hu))
      intro h
      have := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
      linarith)
    (c := (Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + π / 2) * Complex.I)
    (by rw [← hform 0 (zero_mem_S0 hδ), h0]; exact (N24_1Fin.deriv_f_zero o hz).symm)
  have hd : ∀ u ∈ S0 δ, AnalyticAt ℂ (hat G k₀) u := fun u hu => C.chart.analyticAt (C.dom hu)
  obtain ⟨a, ha, hda⟩ := C.chart.hat_deriv (x := 0) ⟨by linarith, hδ⟩
  rw [Complex.ofReal_zero] at hda
  obtain ⟨ℓ₃, c1, c2, c3⟩ := log_S0 (g := deriv (hat G k₀)) hδ
    (fun u hu => (hd u hu).deriv.differentiableAt.differentiableWithinAt) (fun u hu => C.hat_deriv_ne hu)
    (c := (Real.log a : ℂ)) (by rw [hda.deriv, ← Complex.ofReal_exp, Real.exp_log ha])
  refine ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a1, a2, a3⟩, ⟨b1, fun u hu => ?_, ?_⟩, c1, c2, ?_⟩
  · rw [hform u hu]; exact b2 u hu
  · rw [b3]; simp
  · rw [c3]; exact Complex.ofReal_im _

end Data

theorem Tip.logs {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ) :
    ∃ ℓ₁ ℓ₂ ℓ₃, Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃ := by
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a, b, c⟩, ⟨a', b', c'⟩, a'', b'', c''⟩ := C.exists_logs
  exact ⟨ℓ₁, ℓ₂, ℓ₃, a, b, c, a', b', c', a'', b'', c''⟩

section Lift

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

theorem Tip.zet_mem {u : ℂ} (hu : u ∈ H) : zet ℓ₁ u ∈ H := by
  have h1 : o.f (G u) ∈ D := N24_1Fin.f_mem_D C.hz (C.chart.maps hu)
  have h2 := L.e1 u (Or.inl hu)
  rw [hat_up hu] at h2
  have h3 : ‖o.f (G u)‖ < 1 := mem_ball_zero_iff.1 h1
  rw [← h2, Complex.norm_exp, Real.exp_lt_one_iff] at h3
  show 0 < (zet ℓ₁ u).im
  rw [zet_im]; linarith

theorem Tip.phys_zet {u : ℂ} (hu : u ∈ H) : phys K o (G u) = F K (E (zet ℓ₁ u)) := by
  unfold phys
  rw [E_zet, L.e1 u (Or.inl hu), hat_up hu]

omit C in
theorem Tip.zet_cont : ContinuousOn (zet ℓ₁) H :=
  (L.d1.continuousOn.mono subset_union_left).const_mul _ |>.congr fun _ _ => rfl

theorem Tip.aC_lift : Lift H (fun u => phys K o (G u)) (aC K ℓ₁ ℓ₂ ℓ₃) := by
  have hz := Tip.zet_cont L
  constructor
  · have c1 : ContinuousOn (fun u => turnArg K (zet ℓ₁ u)) H :=
      (continuousOn_turnArg C.hull).comp hz fun u hu => C.zet_mem L hu
    have c2 : ContinuousOn (fun u => (zet ℓ₁ u).re) H := Complex.continuous_re.comp_continuousOn hz
    have c3 : ContinuousOn (fun u => (ℓ₂ u).im) H :=
      Complex.continuous_im.comp_continuousOn (L.d2.continuousOn.mono subset_union_left)
    have c4 : ContinuousOn (fun u => (ℓ₃ u).im) H :=
      Complex.continuous_im.comp_continuousOn (L.d3.continuousOn.mono subset_union_left)
    exact (((c1.sub c2).sub continuousOn_const).add c3).add c4
  · intro u hu
    have hu0 : u ∈ S0 δ := Or.inl hu
    have hζ := C.zet_mem L hu
    -- derivatives of the two sides of `E (zet u) = o.f (G u)`
    have g1 : HasDerivAt G (deriv G u) u :=
      (C.chart.diff.differentiableAt (isOpen_H.mem_nhds hu)).hasDerivAt
    have hG : deriv (hat G k₀) u = deriv G u :=
      (eventuallyEq_of_mem (isOpen_H.mem_nhds hu) fun w hw => hat_up hw).deriv_eq
    have hpole := C.hat_pole hu0
    rw [hat_up hu] at hpole
    have g2 : HasDerivAt o.f (deriv o.f (G u)) (G u) := (f_diffAt hpole).hasDerivAt
    have g3 : DifferentiableAt ℂ (F K) (o.f (G u)) :=
      C.hull.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds
        (mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D C.hz (C.chart.maps hu)), C.ne u hu⟩))
    have g4 : HasDerivAt (fun u => phys K o (G u)) (deriv (F K) (o.f (G u)) * (deriv o.f (G u) * deriv G u)) u :=
      g3.hasDerivAt.comp (h := fun u => o.f (G u)) u (g2.comp u g1)
    rw [g4.deriv]
    have hE : E (zet ℓ₁ u) = o.f (G u) := by rw [E_zet, L.e1 u hu0, hat_up hu]
    -- the angular derivative
    have t1 := argOf_turnArg C.hull hζ
    have g5 : HasDerivAt (fun w => F K (E w)) (deriv (F K) (E (zet ℓ₁ u)) * (E (zet ℓ₁ u) * Complex.I)) (zet ℓ₁ u) := by
      rw [← hE] at g3
      exact g3.hasDerivAt.comp _ (E_deriv _)
    rw [g5.deriv, hE] at t1
    have hne : o.f (G u) * Complex.I ≠ 0 := mul_ne_zero (C.ne u hu) Complex.I_ne_zero
    have t2 : ArgOf (-((zet ℓ₁ u).re + π / 2)) (o.f (G u) * Complex.I)⁻¹ := by
      have e : (o.f (G u) * Complex.I)⁻¹ = Complex.exp (-(ℓ₁ u + (π / 2 : ℝ) * Complex.I)) := by
        rw [Complex.exp_neg, Complex.exp_add, L.e1 u hu0, hat_up hu]
        congr 2
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; simp
      have := N27_1Fin.argOf_im e.symm
      rw [zet_re]
      convert this using 1
      simp
    have t3 : ArgOf (ℓ₂ u).im (deriv o.f (G u)) := N27_1Fin.argOf_im (by rw [L.e2 u hu0, hat_up hu])
    have t4 : ArgOf (ℓ₃ u).im (deriv G u) := N27_1Fin.argOf_im (by rw [L.e3 u hu0, hG])
    have := N29_1.argOf_product (N29_1.argOf_product (N29_1.argOf_product t1 t2) t3) t4
    unfold aC
    have e1 : deriv (F K) (o.f (G u)) * (o.f (G u) * Complex.I) * (o.f (G u) * Complex.I)⁻¹ *
        deriv o.f (G u) * deriv G u = deriv (F K) (o.f (G u)) * (deriv o.f (G u) * deriv G u) := by
      rw [mul_assoc (deriv (F K) (o.f (G u))), mul_inv_cancel₀ hne]; ring
    rw [e1] at this
    convert this using 1
    ring

end Lift

section Phys

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
include C

theorem Tip.punc_mem {u : ℂ} (hu : u ∈ H) : o.f (G u) ∈ (N21_3.puncDisc : Set ℂ) := by
  have hz := C.hz
  have h1 : 0 < (G u).im := C.chart.maps hu
  exact mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz h1), C.ne u hu⟩

theorem Tip.f_diff : DifferentiableOn ℂ o.f H := fun w hw => by
  have hz := C.hz
  have hw' : 0 < w.im := hw
  have hd : w - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  unfold Opening.f
  fun_prop (disch := exact hd)

theorem Tip.phys_diff : DifferentiableOn ℂ (fun u => phys K o (G u)) H := by
  have h1 : DifferentiableOn ℂ (fun u => o.f (G u)) H := C.f_diff.comp C.chart.diff C.chart.maps
  exact C.hull.F_diff.comp h1 fun u hu => C.punc_mem hu

theorem Tip.phys_inj : InjOn (fun u => phys K o (G u)) H := fun u hu v hv h => by
  have hz := C.hz
  have h1 := C.hull.F_inj (C.punc_mem hu) (C.punc_mem hv) h
  have h2 : 0 < (G u).im := C.chart.maps hu
  have h3 : 0 < (G v).im := C.chart.maps hv
  have h4 : G u = G v := by
    rw [← N24_1Fin.inv_f hz h2.le, h1, N24_1Fin.inv_f hz h3.le]
  exact C.chart.inj hu hv h4

theorem Tip.phys_ext {u : ℂ} (hu : u ∈ H) : phys K o (G u) ∈ ext K := C.hull.F_mem (C.punc_mem hu)

/-- The corridor map at the tip. -/
theorem Tip.tip_tendsto {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    ∃ w ∈ K, Tendsto (fun u => phys K o (G u)) (𝓝[H] (x : ℂ)) (𝓝 w) := by
  have hz := C.hz
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) δ := C.chart.real_mem hx
  have hxS : (x : ℂ) ∈ S0 δ := Or.inr hxb
  set y := (hat G k₀ x).re with hy
  have hyx : hat G k₀ x = (y : ℂ) := C.chart.hat_real hx
  have hn : ‖o.f y‖ = 1 := N24_1Fin.norm_f_real hz y
  refine ⟨F K (o.f y), C.hull.F_circle hn, ?_⟩
  have h1 : Tendsto (hat G k₀) (𝓝 (x : ℂ)) (𝓝 (y : ℂ)) := by
    have := (C.chart.analyticAt (C.dom hxS)).continuousAt.tendsto
    rwa [hyx] at this
  have hd : (y : ℂ) - star o.z ≠ 0 := by rw [← hyx]; exact C.hat_pole hxS
  have hfc : ContinuousAt o.f (y : ℂ) := by
    unfold Opening.f
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hd)
  have h2 : Tendsto (fun u => o.f (G u)) (𝓝[H] (x : ℂ)) (𝓝[closedBall 0 1 \ {0}] (o.f y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine ((hfc.tendsto.comp h1).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show o.f (hat G k₀ u) = _
      rw [hat_up hu]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have := mem_punc.1 (C.punc_mem hu)
      exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
  have h3 := C.hull.F_cont (o.f y) ⟨mem_closedBall_zero_iff.2 hn.le, fun h => by
    rw [mem_singleton_iff] at h; rw [h, norm_zero] at hn; norm_num at hn⟩
  exact h3.tendsto.comp h2

end Phys

end IGBlueprint.Lib.N27_3Fin
