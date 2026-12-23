import IGBlueprint.Lib.N65_3FinCnr
import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Lib.N62_8FinDetLft
import IGBlueprint.Lib.N66_1FinRRid

/-!
# Node 66.1, `ReadStep`: the lift of a half disc chart with a free side

`near_free`: near a real point at which the argument of the derivative has the limit `2πm`, the lift of the increments is `2πm` on the real line.
`free_end`: the same from the point `0` along a free side. `tip_lift`: the lift from the point `0` in the whole half disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N62_8Fin

variable {r c : ℝ} {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {m : ℤ} {σ : Side}

theorem cis_turn (m : ℤ) : cis (-((m : ℝ) * (2 * π))) = 1 := by
  unfold cis
  rw [Complex.exp_eq_one_iff]
  exact ⟨-m, by push_cast; ring⟩

/-- An argument of a real number close to `2πm`. -/
theorem real_near {y : ℝ} {w : ℂ} (h : ArgOf y w) (hw : w.im = 0) (hy : |y - m * (2 * π)| ≤ π / 2) : y = m * (2 * π) := by
  have h1 : ArgOf (y - m * (2 * π)) w := by
    have := N59_2Fin.argOf_add_int h (-m)
    convert this using 1; push_cast; ring
  have h2 : w.im = ‖w‖ * Real.sin (y - m * (2 * π)) := by
    conv_lhs => rw [show w = _ from h1.2]
    rw [cis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hw] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_left (norm_ne_zero_iff.2 h1.1)
  obtain ⟨h4, h5⟩ := abs_le.1 hy
  linarith [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h3]

/-- **The lift near a free point.** -/
theorem near_free (hL : PairLift (base r) Ψ L) (hd : DifferentiableOn ℂ Ψ (halfDisk r)) (hα : Lift (halfDisk r) Ψ α)
    (hdiag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-r) r)
    (hlim : Tendsto α (𝓝[H] (x₀ : ℂ)) (𝓝 (m * (2 * π)))) :
    ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Ioo (x₀ - δ) (x₀ + δ), x ≠ y → (Ψ x).im = 0 → (Ψ y).im = 0 → L x y = m * (2 * π) := by
  have hpi := Real.pi_pos
  have h1 : ∀ᶠ z in 𝓝 (x₀ : ℂ), z ∈ H → |α z - m * (2 * π)| < π / 2 := by
    have h2 := hlim.eventually (Metric.ball_mem_nhds _ (half_pos hpi))
    refine (eventually_nhdsWithin_iff.1 h2).mono fun z hz h => ?_
    have := hz h
    rwa [Real.dist_eq] at this
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨δ, hδ, hδ₁', hδr⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ |x₀| + δ ≤ r := ⟨min δ₁ (r - |x₀|), lt_min hδ₁ (by linarith [abs_lt.2 hx]), min_le_left _ _,
    by linarith [min_le_right δ₁ (r - |x₀|)]⟩
  set O := ball (x₀ : ℂ) δ ∩ H with hO
  have hHo : IsOpen H := N59_2Fin.isOpen_uh
  have hOo : IsOpen O := isOpen_ball.inter hHo
  have hOc : Convex ℝ O := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hOr : O ⊆ halfDisk r := fun z hz => ⟨hz.2, by
    have h3 := mem_ball_iff_norm.1 hz.1
    have h4 := norm_add_le (z - x₀) (x₀ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h4
    rw [mem_ball_zero_iff]; linarith⟩
  have hup : ∀ x : ℝ, |x - x₀| < δ → ∀ᶠ t : ℝ in 𝓝[>] 0, (x : ℂ) + (t : ℂ) * Complex.I ∈ O := fun x hx => by
    have h2 := (N1_1.tendsto_up' x).mono_right nhdsWithin_le_nhds
    filter_upwards [h2.eventually (isOpen_ball.mem_nhds (show (x : ℂ) ∈ ball (x₀ : ℂ) δ by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hx)), self_mem_nhdsWithin] with t ht ht0
    refine ⟨ht, ?_⟩
    show 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
    rw [N1_1.im_xt]; exact ht0
  have hOn : O.Nonempty := by
    obtain ⟨t, ht⟩ := (hup x₀ (by simpa using hδ)).exists
    exact ⟨_, ht⟩
  have hαO : ∀ z ∈ O, 0 < (cis (-((m : ℝ) * (2 * π))) * deriv Ψ z).re ∧ α z = m * (2 * π) + (cis (-((m : ℝ) * (2 * π))) * deriv Ψ z).arg := fun z hz => by
    have h3 := hb₁ z (ball_subset_ball hδ₁' hz.1) hz.2
    have h4 := hα.2 z (hOr hz)
    have h5 : ArgOf (α z - m * (2 * π)) (deriv Ψ z) := by
      have := N59_2Fin.argOf_add_int h4 (-m)
      convert this using 1; push_cast; ring
    rw [cis_turn, one_mul]
    have h6 : (deriv Ψ z).arg = α z - m * (2 * π) := by
      have e : deriv Ψ z = (‖deriv Ψ z‖ : ℂ) * cis (α z - m * (2 * π)) := h5.2
      rw [e, cis, Complex.arg_real_mul _ (norm_pos_iff.2 h5.1), Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h3).2]⟩
    refine ⟨?_, by rw [h6]; ring⟩
    have h7 : |(deriv Ψ z).arg| < π / 2 := by rw [h6]; exact h3
    exact (Complex.abs_arg_lt_pi_div_two_iff.1 h7).resolve_right h5.1
  have hLO : PairLift O Ψ L := N27_3Fin.pairLift_mono hL (hOr.trans half_sub_base)
  obtain ⟨c₀, hc₀, hT₀⟩ := local_diag hOo hOc hOn (hd.mono hOr) (fun z hz => (hαO z hz).1) hLO fun z hz => (hαO z hz).2
  have hc0 : c₀ = 0 := by
    obtain ⟨z, hz⟩ := hOn
    linarith [tendsto_nhds_unique (hdiag z (hOr hz)) (hT₀ z hz)]
  refine ⟨δ, hδ, fun x hx y hy hxy ix iy => ?_⟩
  have hx' : |x - x₀| < δ := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : |y - x₀| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbase : ∀ x : ℝ, |x - x₀| < δ → (x : ℂ) ∈ base r := fun x hx => real_mem_base (abs_lt.1 (by
    have := abs_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith))
  have hxy' : (x : ℂ) ≠ y := fun h => hxy (Complex.ofReal_injective h)
  have hA := (hL.2 x (hbase x hx') y (hbase y hy') hxy').1
  refine real_near hA ?_ ?_
  · rw [Complex.div_im]
    have : ((y : ℂ) - x).im = 0 := by simp
    rw [Complex.sub_im, ix, iy, this]; simp
  · have hcw := hL.1 ((x : ℂ), (y : ℂ)) ⟨hbase x hx', hbase y hy', hxy'⟩
    have ht : Tendsto (fun t : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I, (y : ℂ) + (t : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝[{z : ℂ × ℂ | z.1 ∈ base r ∧ z.2 ∈ base r ∧ z.1 ≠ z.2}] ((x : ℂ), (y : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((N1_1.tendsto_up' x).mono_right nhdsWithin_le_nhds).prodMk_nhds
          ((N1_1.tendsto_up' y).mono_right nhdsWithin_le_nhds)
      · filter_upwards [hup x hx', hup y hy'] with t h1 h2
        exact ⟨half_sub_base (hOr h1), half_sub_base (hOr h2), fun h => hxy' (add_right_cancel h)⟩
    have hlim := (hcw.tendsto.comp ht).sub_const ((m : ℝ) * (2 * π))
    refine le_of_tendsto (hlim.abs) ?_
    filter_upwards [hup x hx', hup y hy'] with t h1 h2
    have hne' : (x : ℂ) + (t : ℂ) * Complex.I ≠ (y : ℂ) + (t : ℂ) * Complex.I := fun h =>
      hxy' (add_right_cancel h)
    show |L _ _ - _| ≤ π / 2
    rw [hc₀ _ h1 _ h2 hne', hc0, add_zero, add_sub_cancel_left]
    exact (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_quot hOo hOc (hd.mono hOr)
      (fun z hz => (hαO z hz).1) h1 h2 hne'))).le

/-- **The lift from `0` along a free side.** -/
theorem free_end (hr : 0 < r) (hL : PairLift (base r) Ψ L) (hd : DifferentiableOn ℂ Ψ (halfDisk r)) (hα : Lift (halfDisk r) Ψ α)
    (hdiag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) (hre : ∀ x ∈ Ioo 0 r, (Ψ ((σ.sign * x : ℝ) : ℂ)).im = 0)
    (hlim : ∀ x ∈ Ioo 0 r, Tendsto α (𝓝[H] ((σ.sign * x : ℝ) : ℂ)) (𝓝 (m * (2 * π)))) {y : ℝ} (hy : y ∈ Ioo 0 r) :
    L 0 ((σ.sign * y : ℝ) : ℂ) = m * (2 * π) := by
  have hs0 : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  have hb : ∀ x ∈ Ioo 0 r, ((σ.sign * x : ℝ) : ℂ) ∈ base r := fun x hx => (N65_3Fin.side_mem σ hx).1
  have hn : ∀ x y : ℝ, x ≠ y → ((σ.sign * x : ℝ) : ℂ) ≠ ((σ.sign * y : ℝ) : ℂ) := fun x y h e =>
    h (mul_left_cancel₀ hs0 (Complex.ofReal_injective e))
  have h0b : (0 : ℂ) ∈ base r := ⟨by simp, by simpa using hr⟩
  -- the values for two free points
  let D := {q : ℝ × ℝ | q.1 ∈ Ioo 0 r ∧ q.2 ∈ Ioo 0 r ∧ q.1 < q.2}
  have hDc : IsPreconnected D := (N28_2Fin.convex_secant (convex_Ioo _ _)).isPreconnected
  have hcont : ContinuousOn (fun q : ℝ × ℝ => (L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ)) / π) D :=
    (hL.1.comp (f := fun q : ℝ × ℝ => (((σ.sign * q.1 : ℝ) : ℂ), ((σ.sign * q.2 : ℝ) : ℂ))) (by fun_prop) fun q hq =>
      ⟨hb _ hq.1, hb _ hq.2.1, hn _ _ hq.2.2.ne⟩).div_const _
  have hint : ∀ q ∈ D, ∃ j : ℤ, L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ) / π = j := fun q hq => by
    have h1 := (hL.2 _ (hb _ hq.1) _ (hb _ hq.2.1) (hn _ _ hq.2.2.ne)).1
    have h2 : ((Ψ ((σ.sign * q.2 : ℝ) : ℂ) - Ψ ((σ.sign * q.1 : ℝ) : ℂ)) / (((σ.sign * q.2 : ℝ) : ℂ) - ((σ.sign * q.1 : ℝ) : ℂ))).im = 0 := by
      rw [Complex.div_im, Complex.sub_im, hre _ hq.1, hre _ hq.2.1, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im]; simp
    have h3 : Real.sin (L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ)) = 0 := by
      have h4 := congrArg Complex.im h1.2
      rw [h2, cis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h4
      exact (mul_eq_zero.1 h4.symm).resolve_left (norm_ne_zero_iff.2 h1.1)
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h3
    exact ⟨j, by rw [← hj, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
  have hconst : ∀ p ∈ D, ∀ q ∈ D, L ((σ.sign * p.1 : ℝ) : ℂ) ((σ.sign * p.2 : ℝ) : ℂ) = L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ) := by
    have h1 : ∀ p ∈ D, ∀ q ∈ D, L ((σ.sign * p.1 : ℝ) : ℂ) ((σ.sign * p.2 : ℝ) : ℂ) / π * (2 * π) = L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ) / π * (2 * π) :=
      fun p hp q hq => N29_1.connected_turn_constant hDc (hcont.mul continuousOn_const) (fun x hx => by
        obtain ⟨j, hj⟩ := hint x hx
        exact ⟨j, by show _ / π * (2 * π) = _; rw [hj]; rfl⟩) hp hq
    intro p hp q hq
    have := h1 p hp q hq
    field_simp at this
    linarith
  have hall : ∀ q ∈ D, L ((σ.sign * q.1 : ℝ) : ℂ) ((σ.sign * q.2 : ℝ) : ℂ) = m * (2 * π) := by
    have hxI : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
    have hsI : σ.sign * (r / 2) ∈ Ioo (-r) r := by cases σ <;> simp only [Side.sign] <;> constructor <;> linarith
    obtain ⟨δ, hδ, h1⟩ := near_free hL hd hα hdiag hsI (hlim _ hxI)
    obtain ⟨e, he, he1, he2⟩ : ∃ e > 0, e < δ ∧ e < r / 2 := ⟨min δ (r / 2) / 2, by positivity, by
      have := min_le_left δ (r / 2); have := lt_min hδ (half_pos hr); linarith, by have := min_le_right δ (r / 2); have := lt_min hδ (half_pos hr); linarith⟩
    have hq : ((r / 2, r / 2 + e) : ℝ × ℝ) ∈ D := ⟨hxI, ⟨by show 0 < r / 2 + e; linarith, by show r / 2 + e < r; linarith⟩, by show r / 2 < r / 2 + e; linarith⟩
    intro p hp
    rw [hconst p hp _ hq]
    refine h1 _ ⟨by linarith, by linarith⟩ _ ?_ (fun e' => hq.2.2.ne (mul_left_cancel₀ hs0 e')) (hre _ hq.1) (hre _ hq.2.1)
    show σ.sign * (r / 2 + e) ∈ _
    cases σ <;> simp only [Side.sign] <;> constructor <;> linarith
  -- the limit
  have hn0 : (0 : ℂ) ≠ ((σ.sign * y : ℝ) : ℂ) := (N65_3Fin.side_mem σ hy).2.symm
  have h1 := hL.1 ((0 : ℂ), ((σ.sign * y : ℝ) : ℂ)) ⟨h0b, hb y hy, hn0⟩
  have h2 : Tendsto (fun x : ℝ => (((σ.sign * x : ℝ) : ℂ), ((σ.sign * y : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝[{z : ℂ × ℂ | z.1 ∈ base r ∧ z.2 ∈ base r ∧ z.1 ≠ z.2}] ((0 : ℂ), ((σ.sign * y : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => (((σ.sign * x : ℝ) : ℂ), ((σ.sign * y : ℝ) : ℂ)) := by fun_prop
      have h3 := this.tendsto 0
      simp only [mul_zero, Complex.ofReal_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
      exact ⟨hb x ⟨hx.1, hx.2.trans hy.2⟩, hb y hy, hn _ _ hx.2.ne⟩
  refine tendsto_nhds_unique (h1.tendsto.comp h2) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
  exact (hall (x, y) ⟨⟨hx.1, hx.2.trans hy.2⟩, hy, hx.2⟩).symm

/-- **The lift from the point `0`.** -/
theorem tip_lift (hr : 0 < r) (hL : PairLift (base r) Ψ L) (hd : DifferentiableOn ℂ Ψ (halfDisk r)) (hα : Lift (halfDisk r) Ψ α)
    (hdiag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) (hre : ∀ x ∈ Ioo 0 r, (Ψ ((σ.sign * x : ℝ) : ℂ)).im = 0) (h0 : (Ψ 0).im = 0)
    (hlim : ∀ x ∈ Ioo 0 r, Tendsto α (𝓝[H] ((σ.sign * x : ℝ) : ℂ)) (𝓝 (m * (2 * π)))) (hup : ∀ z ∈ base r, 0 ≤ (Ψ z).im) {z : ℂ} (hz : z ∈ base r) (hz0 : z ≠ 0) :
    L 0 z + z.arg = (Ψ z - Ψ 0).arg + m * (2 * π) := by
  have h0b : (0 : ℂ) ∈ base r := ⟨by simp, by simpa using hr⟩
  set W : Set ℂ := {z | z ∈ base r ∧ z ≠ 0} with hW
  have hxI : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := N65_3Fin.side_mem σ hxI
  have key := upper_arg (U := W) (A := fun z => L 0 z + z.arg) (G := fun z => Ψ z - Ψ 0) (base_punctured r)
    (ContinuousOn.add (hL.1.comp (f := fun z : ℂ => ((0 : ℂ), z)) (by fun_prop) fun z hz => ⟨h0b, hz.1, hz.2.symm⟩)
      (N28_2P7.continuousOn_arg_up.mono fun z hz => ⟨hz.1.1, hz.2⟩))
    (fun z hz => by have := N28_2P7.lift_arg hL h0b hz.1 hz.2.symm; rwa [sub_zero] at this) (fun z hz => by rw [Complex.sub_im, h0, sub_zero]; exact hup z hz.1) (show z ∈ W from ⟨hz, hz0⟩)
    (show ((σ.sign * (r / 2) : ℝ) : ℂ) ∈ W from ⟨h1, h2⟩)
  have h3 := free_end hr hL hd hα hdiag hre hlim hxI
  have h4 := (hL.2 _ h0b _ h1 h2.symm).1
  rw [h3, sub_zero] at h4
  have h5 : cis ((m : ℝ) * (2 * π)) = 1 := by have := cis_turn (-m); rwa [show -(((-m : ℤ) : ℝ) * (2 * π)) = m * (2 * π) by push_cast; ring] at this
  have h6 : Ψ ((σ.sign * (r / 2) : ℝ) : ℂ) - Ψ 0 = ((‖(Ψ ((σ.sign * (r / 2) : ℝ) : ℂ) - Ψ 0) / ((σ.sign * (r / 2) : ℝ) : ℂ)‖ : ℝ) : ℂ) * ((σ.sign * (r / 2) : ℝ) : ℂ) := by
    have h7 := h4.2
    rw [h5, mul_one] at h7
    rw [← h7, div_mul_cancel₀ _ h2]
  have h8 : (Ψ ((σ.sign * (r / 2) : ℝ) : ℂ) - Ψ 0).arg = ((σ.sign * (r / 2) : ℝ) : ℂ).arg := by
    rw [h6, Complex.arg_real_mul _ (norm_pos_iff.2 h4.1)]
  rw [h3, h8] at key
  linarith

end IGBlueprint.Lib.N66_1Fin
