import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N29_1T
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N24_3FinMean

/-!
# Node 27.1: the log chart of a hull on the half-plane

For a reciprocal disk chart `f` with capacity `t`, `Lg t f ζ = t - iζ + b (exp (iζ))` is a
holomorphic injective logarithm of the physical chart `ζ ↦ f (exp (iζ))` on the upper half-plane.
Its divided differences have a continuous argument `M` on `H × H` (`exists_turnPair`), which lies in
`(-π, 0)` as soon as the correction `b ∘ exp (i ·)` has slope below one on the vertical rays above
the pair.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-- The boundary value of the logarithm of the disk chart, on the circle covered by the line. -/
def Lg (t : ℝ) (f : SphereMap) (ζ : ℂ) : ℂ := t - Complex.I * ζ + bdLog t f (E ζ)

/-- the correction in the interior -/
def cor (t : ℝ) (f : SphereMap) (ζ : ℂ) : ℂ := logAt D (diskB t f) 0 0 (E ζ)

theorem mem_H {ζ : ℂ} : ζ ∈ H ↔ 0 < ζ.im := Iff.rfl

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem convex_H : Convex ℝ H := (convex_Ioi (0 : ℝ)).is_linear_preimage Complex.imLm.isLinear

theorem E_mem_D {ζ : ℂ} (hζ : ζ ∈ H) : E ζ ∈ D := by
  show E ζ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_E, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hζ

section Chart

variable {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K)
include hf hK

theorem cor_diff : DifferentiableOn ℂ (cor t f) H :=
  (logAt_diskB hf hK).1.comp E_diff.differentiableOn fun _ hζ => E_mem_D hζ

theorem bdLog_interior {z : ℂ} (hz : z ∈ D) : bdLog t f z = logAt D (diskB t f) 0 0 z := by
  have h1 : Tendsto (logAt D (diskB t f) 0 0) (𝓝[D] z) (𝓝 (logAt D (diskB t f) 0 0 z)) :=
    (logAt_diskB hf hK).1.continuousOn z hz
  have : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hz)
  exact h1.limUnder_eq

theorem Lg_eq {ζ : ℂ} (hζ : ζ ∈ H) : Lg t f ζ = t - Complex.I * ζ + cor t f ζ := by
  unfold Lg cor
  rw [bdLog_interior hf hK (E_mem_D hζ)]

theorem Lg_diff : DifferentiableOn ℂ (Lg t f) H :=
  (((differentiableOn_const _).sub (differentiableOn_id.const_mul _)).add (cor_diff hf hK)).congr
    fun _ hζ => Lg_eq hf hK hζ

theorem exp_Lg {ζ : ℂ} (hζ : ζ ∈ H) : Complex.exp (Lg t f ζ) = localCoord f (E ζ) := by
  rw [Lg_eq hf hK hζ, Complex.exp_add]
  show _ * Complex.exp (logAt D (diskB t f) 0 0 (E ζ)) = _
  rw [(logAt_diskB hf hK).2.2 _ (E_mem_D hζ), diskB_of_ne (E_ne ζ), Complex.exp_sub]
  have h1 : Complex.exp (Complex.I * ζ) = E ζ := by rw [mul_comm]; rfl
  have h2 : (Real.exp (-t) : ℂ) = (Complex.exp t)⁻¹ := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg]
  rw [h1, h2]
  field_simp [E_ne ζ, Complex.exp_ne_zero (t : ℂ)]

omit hf hK in
theorem Lg_turn {ζ : ℂ} (n : ℤ) : Lg t f (ζ + n * (2 * π)) = Lg t f ζ - n * (2 * π) * Complex.I := by
  unfold Lg
  rw [E_add, E_int, mul_one]; ring

theorem Lg_inj : InjOn (Lg t f) H := by
  intro z hz w hw h
  have h1 : localCoord f (E z) = localCoord f (E w) := by
    rw [← exp_Lg hf hK hz, ← exp_Lg hf hK hw, h]
  have h2 : f (pt (E z)) = f (pt (E w)) := by
    obtain ⟨a, -, ha⟩ := rd_exists hf hK (E_mem_D hz) (E_ne z)
    obtain ⟨b, -, hb⟩ := rd_exists hf hK (E_mem_D hw) (E_ne w)
    have : a = b := by
      have h3 : value (f (pt (E z))) = value (f (pt (E w))) := h1
      rw [ha, hb] at h3; exact h3
    rw [ha, hb, this]
  have h3 : E z = E w := OnePoint.coe_injective
    (hf.1.1.2.2.1.injOn (pt_mem_disc (E_mem_D hz)) (pt_mem_disc (E_mem_D hw)) h2)
  obtain ⟨n, hn⟩ := E_eq h3
  rw [hn, Lg_turn] at h
  have h4 : (n : ℂ) * (2 * π) * Complex.I = 0 := by linear_combination -h
  have h5 : (n : ℂ) * (2 * π) = 0 := (mul_eq_zero.1 h4).resolve_right Complex.I_ne_zero
  rw [hn, h5, add_zero]

/-- The slope of the correction is small high up. -/
theorem cor_slope : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, ∀ w ∈ H, R < z.im → R < w.im →
    ‖N4_2.dd (cor t f) z w‖ ≤ 1 / 2 := by
  have hb := (logAt_diskB hf hK).1
  set b := logAt D (diskB t f) 0 0
  have hc : ContinuousOn (deriv b) (Metric.closedBall 0 (1 / 2)) :=
    (hb.deriv isOpen_D').continuousOn.mono
      (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  set R := Real.log (2 * (C + 1)) with hR
  have hR0 : 0 < R := Real.log_pos (by linarith)
  have hE : ∀ {ζ : ℂ}, R < ζ.im → ‖E ζ‖ ≤ 1 / (2 * (C + 1)) := fun {ζ} hζ => by
    rw [norm_E]
    calc Real.exp (-ζ.im) ≤ Real.exp (-R) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, hR, Real.exp_log (by linarith), one_div]
  have hd : ∀ ζ : ℂ, R < ζ.im → ‖deriv (cor t f) ζ‖ ≤ 1 / 2 := by
    intro ζ hζ
    have hζH : ζ ∈ H := hR0.trans hζ
    have h1 : HasDerivAt (cor t f) (deriv b (E ζ) * (E ζ * Complex.I)) ζ :=
      ((hb.differentiableAt (isOpen_D'.mem_nhds (E_mem_D hζH))).hasDerivAt).comp ζ (E_deriv ζ)
    have h2 : E ζ ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall_zero_iff]
      refine (hE hζ).trans ?_
      rw [one_div_le_one_div (by linarith) two_pos]; linarith
    rw [h1.deriv, norm_mul, norm_mul, Complex.norm_I, mul_one]
    calc _ ≤ C * (1 / (2 * (C + 1))) := mul_le_mul (hC _ h2) (hE hζ) (norm_nonneg _) hC0
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]; linarith
  refine ⟨R, hR0, fun z hz w hw hzR hwR => ?_⟩
  unfold N4_2.dd
  split_ifs with he
  · exact hd w hwR
  · have hconv : Convex ℝ {ζ : ℂ | R < ζ.im} :=
      (convex_Ioi R).is_linear_preimage Complex.imLm.isLinear
    have hdif : ∀ x ∈ {ζ : ℂ | R < ζ.im}, DifferentiableAt ℂ (cor t f) x := fun x hx =>
      (cor_diff hf hK).differentiableAt (isOpen_H.mem_nhds (hR0.trans hx))
    have h := hconv.norm_image_sub_le_of_norm_deriv_le hdif (fun x hx => hd x hx) hwR hzR
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 he))]
    exact h

/-- **A continuous argument of the divided differences of the log chart.** -/
theorem exists_turnPair : ∃ M : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry M) (H ×ˢ H) ∧
    (∀ z ∈ H, ∀ w ∈ H, ArgOf (M z w) (N4_2.dd (Lg t f) z w)) ∧
    ∀ z ∈ H, ∀ w ∈ H, (∀ τ : ℝ, 0 ≤ τ →
        ‖N4_2.dd (cor t f) (z + τ * Complex.I) (w + τ * Complex.I)‖ < 1) → M z w ∈ Ioo (-π) 0 := by
  have hd := Lg_diff hf hK
  have hi := Lg_inj hf hK
  have ho : IsOpen (H ×ˢ H : Set (ℂ × ℂ)) := isOpen_H.prod isOpen_H
  have hv : Convex ℝ (H ×ˢ H : Set (ℂ × ℂ)) := convex_H.prod convex_H
  have hc : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd (Lg t f) p.1 p.2) (H ×ˢ H) :=
    N4_2.continuousOn_dd isOpen_H hd
  have hn : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), N4_2.dd (Lg t f) p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    unfold N4_2.dd
    split_ifs with he
    · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_H hd hi hw
    · exact div_ne_zero (sub_ne_zero.2 (hi.ne hz hw he)) (sub_ne_zero.2 he)
  obtain ⟨R, hR0, hR⟩ := cor_slope hf hK
  let z₀ : ℂ := (R + 1 : ℝ) * Complex.I
  have hz₀ : z₀.im = R + 1 := by simp [z₀]
  have hz₀H : z₀ ∈ H := by rw [mem_H, hz₀]; linarith
  have : ContractibleSpace (H ×ˢ H : Set (ℂ × ℂ)) := hv.contractibleSpace ⟨(z₀, z₀), hz₀H, hz₀H⟩
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := (H ×ˢ H : Set (ℂ × ℂ)))
    (show SimplyConnectedSpace (H ×ˢ H : Set (ℂ × ℂ)) from inferInstance) ho hc (by
      rintro ⟨p, hp, h⟩; exact hn p hp h)
  have he' : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), Complex.exp (g p) = N4_2.dd (Lg t f) p.1 p.2 :=
    fun p hp => he hp
  have harg : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (g p).im (N4_2.dd (Lg t f) p.1 p.2) :=
    fun p hp => argOf_im (he' p hp)
  -- the divided difference is `-i` plus the divided difference of the correction
  have hsplit : ∀ z ∈ H, ∀ w ∈ H,
      N4_2.dd (Lg t f) z w = -Complex.I + N4_2.dd (cor t f) z w := by
    intro z hz w hw
    unfold N4_2.dd
    split_ifs with h
    · have h2 := ((hasDerivAt_id w).const_mul Complex.I).const_sub (t : ℂ)
      have h3 := h2.add
        ((cor_diff hf hK).differentiableAt (isOpen_H.mem_nhds hw)).hasDerivAt
      have h1 := (h3.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hw)
        (f := Lg t f) fun ζ hζ => Lg_eq hf hK hζ)).deriv
      rw [h1, mul_one]
    · rw [Lg_eq hf hK hz, Lg_eq hf hK hw]
      field_simp [sub_ne_zero.2 h]
      ring
  have hlow : ∀ z ∈ H, ∀ w ∈ H, ‖N4_2.dd (cor t f) z w‖ < 1 → (N4_2.dd (Lg t f) z w).im < 0 := by
    intro z hz w hw h
    rw [hsplit z hz w hw, Complex.add_im, Complex.neg_im, Complex.I_im]
    have := (Complex.abs_im_le_norm (N4_2.dd (cor t f) z w)).trans_lt h
    linarith [(abs_lt.1 this).2]
  have hargc : ContinuousOn Complex.arg {w : ℂ | w.im < 0} := fun w hw =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_lt hw)))).continuousWithinAt
  obtain ⟨n, hnz⟩ := argOf_diff (harg (z₀, z₀) ⟨hz₀H, hz₀H⟩) (argOf_arg (hn (z₀, z₀) ⟨hz₀H, hz₀H⟩))
  -- the high region
  let N : Set (ℂ × ℂ) := {ζ : ℂ | R < ζ.im} ×ˢ {ζ : ℂ | R < ζ.im}
  have hNH : N ⊆ H ×ˢ H := fun p hp => ⟨hR0.trans hp.1, hR0.trans hp.2⟩
  have hNc : Convex ℝ N := ((convex_Ioi R).is_linear_preimage Complex.imLm.isLinear).prod
    ((convex_Ioi R).is_linear_preimage Complex.imLm.isLinear)
  have hz₀N : (z₀, z₀) ∈ N := by
    constructor <;> · show R < z₀.im; rw [hz₀]; linarith
  have hhigh : ∀ p ∈ N, (g p).im - (N4_2.dd (Lg t f) p.1 p.2).arg = n * fullTurn := by
    intro p hp
    rw [← hnz]
    refine connected_turn_constant hNc.isPreconnected
      (d := fun p => (g p).im - (N4_2.dd (Lg t f) p.1 p.2).arg) ?_
      (fun q hq => argOf_diff (harg q (hNH hq)) (argOf_arg (hn q (hNH hq)))) hp hz₀N
    refine (Complex.continuous_im.comp_continuousOn (hg.mono hNH)).sub
      (hargc.comp (hc.mono hNH) fun q hq => ?_)
    exact hlow _ (hNH hq).1 _ (hNH hq).2
      ((hR _ (hNH hq).1 _ (hNH hq).2 hq.1 hq.2).trans_lt (by norm_num))
  refine ⟨fun z w => (g (z, w)).im - n * fullTurn, ?_, fun z hz w hw => ?_, fun z hz w hw hτ => ?_⟩
  · exact (Complex.continuous_im.comp_continuousOn hg).sub continuousOn_const
  · have h1 := (argOf_add_int_mul (x := (g (z, w)).im) (z := N4_2.dd (Lg t f) z w) (-n)).2
      (harg (z, w) ⟨hz, hw⟩)
    have e : (g (z, w)).im - n * fullTurn = (g (z, w)).im + ((-n : ℤ) : ℝ) * fullTurn := by
      push_cast; ring
    show ArgOf ((g (z, w)).im - n * fullTurn) _
    rw [e]; exact h1
  · -- move the pair up
    let c : ℝ → ℂ × ℂ := fun τ => (z + τ * Complex.I, w + τ * Complex.I)
    have hcc : Continuous c := by fun_prop
    have him : ∀ (u : ℂ) (τ : ℝ), (u + τ * Complex.I).im = u.im + τ := fun u τ => by simp
    have hcH : ∀ τ ∈ Ici (0 : ℝ), c τ ∈ H ×ˢ H := fun τ hτ' => by
      have h1 : 0 < z.im := hz
      have h2 : 0 < w.im := hw
      have h3 : 0 ≤ τ := hτ'
      constructor <;> · rw [mem_H, him]; linarith
    have hT : c (R + 1) ∈ N := by
      have h1 : 0 < z.im := hz
      have h2 : 0 < w.im := hw
      constructor
      · show R < (z + ((R + 1 : ℝ) : ℂ) * Complex.I).im
        rw [him]; linarith
      · show R < (w + ((R + 1 : ℝ) : ℂ) * Complex.I).im
        rw [him]; linarith
    have h := connected_turn_constant (U := Ici (0 : ℝ)) isPreconnected_Ici
      (d := fun τ => (g (c τ)).im - (N4_2.dd (Lg t f) (c τ).1 (c τ).2).arg) (by
        refine (Complex.continuous_im.comp_continuousOn (hg.comp hcc.continuousOn hcH)).sub
          (hargc.comp (hc.comp hcc.continuousOn hcH) fun τ hτ' => ?_)
        exact hlow _ (hcH τ hτ').1 _ (hcH τ hτ').2 (hτ τ hτ'))
      (fun τ hτ' => argOf_diff (harg _ (hcH τ hτ')) (argOf_arg (hn _ (hcH τ hτ'))))
      (x := 0) (y := R + 1) (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith))
    beta_reduce at h
    rw [hhigh _ hT] at h
    have hc0 : c 0 = (z, w) := by simp [c]
    rw [hc0] at h
    have h0 : (N4_2.dd (Lg t f) z w).im < 0 := by
      refine hlow z hz w hw ?_
      have := hτ 0 le_rfl
      simpa using this
    have e : (g (z, w)).im - n * fullTurn = (N4_2.dd (Lg t f) z w).arg := by linarith
    show (g (z, w)).im - n * fullTurn ∈ Ioo (-π) 0
    rw [e]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h0⟩

end Chart

end IGBlueprint.Lib.N27_1Fin
