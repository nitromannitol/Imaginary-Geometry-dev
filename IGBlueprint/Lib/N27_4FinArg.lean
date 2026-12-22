import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N1_1Access

/-!
# Node 27.4: the lift of the wedge and the reading of the incoming line

`exists_turn`: the argument of the increments with diagonal limit `α`, zero at pairs of real points
near `y₀`. `turn_far`: its values at a real boundary point `Y`. `turn_clause`: along an incoming
passage it is the lifted secant of the passage, up to the principal argument of the parameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)

theorem closure_upper : closure QuantumZipper.H = Hbar := Complex.closure_setOfPred_lt_im 0

theorem convex_upper : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0

theorem real_mem_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ ((x : ℂ)).im; simp

theorem punctured_Hbar {p : ℝ} : IsPreconnected (Hbar \ {(p : ℂ)}) := by
  refine convex_upper.isPreconnected.subset_closure (fun z hz => ⟨(show (0 : ℝ) < z.im from hz).le, ?_⟩) ?_
  · rintro rfl
    exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((p : ℂ)).im from hz))
  · rw [closure_upper]; exact sdiff_subset

/-- The argument of the increments. -/
theorem exists_turn {W : ℂ → ℂ} (hc : ContinuousOn W Hbar) (hd : DifferentiableOn ℂ W QuantumZipper.H)
    (hi : InjOn W Hbar) {α : ℂ → ℝ} (hα : Lift QuantumZipper.H W α) {y₀ ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ z ∈ QuantumZipper.H, z ∈ ball (y₀ : ℂ) ρ → |α z| < π / 2)
    (hreal : ∀ x : ℝ, |x - y₀| < ρ → (W x).im = 0) :
    ∃ L : ℂ → ℂ → ℝ, PairLift Hbar W L ∧ (∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) ∧
      ∀ x y : ℝ, |x - y₀| < ρ → |y - y₀| < ρ → x ≠ y → L x y = 0 := by
  have hH := QuantumZipper.isOpen_H
  have hHH : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hne : (QuantumZipper.H).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  obtain ⟨L₀, hL₀⟩ := N29_5Fin.exists_pairLift convex_upper hH hne hHH closure_upper.ge hd hc hi
  have hL₁ : PairLift QuantumZipper.H W L₀ := PairLift.mono' hL₀ hHH
  -- the patch near `y₀`
  set O := QuantumZipper.H ∩ ball (y₀ : ℂ) ρ with hO
  have hOo : IsOpen O := hH.inter isOpen_ball
  have hOc : Convex ℝ O := convex_upper.inter (convex_ball _ _)
  have hup : ∀ x : ℝ, |x - y₀| < ρ → ∀ᶠ t : ℝ in 𝓝[>] 0, (x : ℂ) + (t : ℂ) * Complex.I ∈ O := by
    intro x hx
    have h1 := N1_1.tendsto_up' x
    have h2 : ∀ᶠ z in 𝓝[Hbar] (x : ℂ), z ∈ ball (y₀ : ℂ) ρ :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hx))
    filter_upwards [h1.eventually h2, self_mem_nhdsWithin] with t ht ht0
    refine ⟨?_, ht⟩
    show 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
    rw [N1_1.im_xt]; exact ht0
  have hOn : O.Nonempty := by
    obtain ⟨t, ht⟩ := (hup y₀ (by simpa using hρ)).exists
    exact ⟨_, ht⟩
  obtain ⟨c₀, hc₀, hT₀⟩ := local_diag hOo hOc hOn (hd.mono inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1) (PairLift.mono' hL₁ inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).2)
  -- one constant on the half-plane
  have hall : ∀ z ∈ QuantumZipper.H, Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c₀)) := by
    obtain ⟨z₁, hz₁⟩ := hOn
    let S : Set ℂ := {z | Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c₀))}
    have hloc : ∀ z₀ ∈ QuantumZipper.H, ∃ r > 0, ∃ c, ball z₀ r ⊆ QuantumZipper.H ∧
        ∀ z ∈ ball z₀ r, Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c)) := by
      intro z₀ hz₀
      obtain ⟨r, hr, h1, h2, h3⟩ := local_alpha hd hα hz₀
      obtain ⟨c, -, h4⟩ := local_diag isOpen_ball (convex_ball z₀ r) ⟨z₀, mem_ball_self hr⟩
        (hd.mono h1) h2 (PairLift.mono' hL₁ h1) h3
      exact ⟨r, hr, c, h1, h4⟩
    have hS : QuantumZipper.H ⊆ S := by
      refine convex_upper.isPreconnected.subset_of_closure_inter_subset (u := S ∩ QuantumZipper.H)
        ?_ ⟨z₁, hz₁.1, hT₀ z₁ hz₁, hz₁.1⟩ ?_ |>.trans inter_subset_left
      · rw [Metric.isOpen_iff]
        rintro z₀ ⟨h1, h2⟩
        obtain ⟨r, hr, c, h3, h4⟩ := hloc z₀ h2
        have h5 := tendsto_nhds_unique h1 (h4 z₀ (mem_ball_self hr))
        have h6 : c₀ = c := by linarith
        exact ⟨r, hr, fun z hz => ⟨by show Tendsto _ _ _; rw [h6]; exact h4 z hz, h3 hz⟩⟩
      · rintro z₀ ⟨h1, h2⟩
        obtain ⟨r, hr, c, h3, h4⟩ := hloc z₀ h2
        obtain ⟨z, hz, hzr⟩ := Metric.mem_closure_iff.1 h1 r hr
        have hzb : z ∈ ball z₀ r := by rwa [mem_ball, dist_comm]
        have h5 := tendsto_nhds_unique hz.1 (h4 z hzb)
        have h6 : c₀ = c := by linarith
        exact ⟨by show Tendsto _ _ _; rw [h6]; exact h4 z₀ (mem_ball_self hr), h2⟩
    exact hS
  obtain ⟨a, ha, -⟩ := open_avoid hOo hOn 0 0
  obtain ⟨b, hb, hab, -⟩ := open_avoid hOo hOn a a
  have hM := (local_lift hOo hOc (hd.mono inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1)).1
  have hpq := hc₀ a ha b hb hab.symm
  have hLs : PairLift Hbar W fun z w => L₀ z w - c₀ := by
    refine ⟨hL₀.1.sub continuousOn_const, fun z hz w hw hzw => ⟨?_, ?_⟩⟩
    · have h1 := argOf_shift ((hL₁.2 a ha.1 b hb.1 hab.symm).1) ((hM.2 a ha b hb hab.symm).1)
        (hL₀.2 z hz w hw hzw).1
      have h2 : L₀ a b - (0 + (cis (-0) * quot W a b).arg) = c₀ := by linarith
      rwa [h2] at h1
    · show L₀ z w - c₀ = L₀ w z - c₀
      rw [(hL₀.2 z hz w hw hzw).2]
  refine ⟨fun z w => L₀ z w - c₀, hLs, fun z hz => ?_, fun x y hx hy' hxy => ?_⟩
  · have := (hall z hz).sub_const c₀
    rwa [add_sub_cancel_right] at this
  · have hxy' : (x : ℂ) ≠ y := fun h => hxy (Complex.ofReal_injective h)
    have hcw := hLs.1 ((x : ℂ), (y : ℂ)) ⟨real_mem_Hbar x, real_mem_Hbar y, hxy'⟩
    have ht : Tendsto (fun t : ℝ => ((x : ℂ) + (t : ℂ) * Complex.I, (y : ℂ) + (t : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝[{z : ℂ × ℂ | z.1 ∈ Hbar ∧ z.2 ∈ Hbar ∧ z.1 ≠ z.2}] ((x : ℂ), (y : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((N1_1.tendsto_up' x).mono_right nhdsWithin_le_nhds).prodMk_nhds
          ((N1_1.tendsto_up' y).mono_right nhdsWithin_le_nhds)
      · filter_upwards [hup x hx, hup y hy'] with t h1 h2
        exact ⟨hHH h1.1, hHH h2.1, fun h => hxy' (add_right_cancel h)⟩
    have hlim := hcw.tendsto.comp ht
    have hbd : |L₀ x y - c₀| ≤ π / 2 := by
      refine le_of_tendsto (hlim.abs) ?_
      filter_upwards [hup x hx, hup y hy'] with t h1 h2
      have hne' : (x : ℂ) + (t : ℂ) * Complex.I ≠ (y : ℂ) + (t : ℂ) * Complex.I := fun h =>
        hxy' (add_right_cancel h)
      show |L₀ _ _ - c₀| ≤ π / 2
      rw [hc₀ _ h1 _ h2 hne', zero_add, add_sub_cancel_right]
      exact (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_quot hOo hOc (hd.mono inter_subset_left)
        (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1) h1 h2 hne'))).le
    have hA := (hLs.2 x (real_mem_Hbar x) y (real_mem_Hbar y) hxy').1
    have him : (quot W x y).im = 0 := by
      have h1 : quot W x y = (((W y).re - (W x).re) / (y - x) : ℝ) := by
        unfold quot
        rw [← Complex.re_add_im (W y), ← Complex.re_add_im (W x), hreal x hx, hreal y hy']
        push_cast; simp
      rw [h1, Complex.ofReal_im]
    have h2 : (quot W x y).im = ‖quot W x y‖ * Real.sin (L₀ x y - c₀) := by
      conv_lhs => rw [show quot W x y = _ from hA.2]
      rw [cis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rfl
    rw [him] at h2
    have h3 : Real.sin (L₀ x y - c₀) = 0 :=
      (mul_eq_zero.1 h2.symm).resolve_left (norm_ne_zero_iff.2 hA.1)
    obtain ⟨h4, h5⟩ := abs_le.1 hbd
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h3

theorem arg_pos_real {z : ℂ} (h0 : z.im = 0) (h : 0 < z.re) : z.arg = 0 :=
  Complex.arg_eq_zero_iff.2 ⟨h.le, h0⟩

/-- **The turn seen from a real boundary point.** -/
theorem turn_far {W : ℂ → ℂ} (hc : ContinuousOn W Hbar) (hi : InjOn W Hbar) (hm : MapsTo W Hbar Hbar)
    {L : ℂ → ℂ → ℝ} (hL : PairLift Hbar W L) {x x' Y : ℝ} (hx : (W x).im = 0) (hx' : (W x').im = 0)
    (hY : (W Y).im = 0) (h0 : L x x' = 0) (hne : x ≠ x') (hYx : Y ≠ x)
    (hinc : 0 < (quot W Y x).re) : ∀ z ∈ Hbar, z ≠ Y → L Y z = (W z - W Y).arg - (z - Y).arg := by
  have key : ∀ y : ℝ, (W y).im = 0 → ∀ z₁ ∈ Hbar, z₁ ≠ (y : ℂ) →
      L y z₁ = (W z₁ - W y).arg - (z₁ - y).arg →
      ∀ z ∈ Hbar, z ≠ (y : ℂ) → L y z = (W z - W y).arg - (z - y).arg := by
    intro y hy z₁ hz₁ hz₁y h1 z hz hzy
    have ha : ContinuousOn (L y) (Hbar \ {(y : ℂ)}) :=
      hL.1.comp (f := fun w => ((y : ℂ), w)) (continuous_const.prodMk continuous_id).continuousOn
        fun w hw => ⟨real_mem_Hbar y, hw.1, Ne.symm hw.2⟩
    have hb1 : ContinuousOn (fun z => (W z - W y).arg) (Hbar \ {(y : ℂ)}) :=
      N27_5Fin.arg_contOn.comp ((hc.mono sdiff_subset).sub continuousOn_const) fun w hw =>
        ⟨by rw [Complex.sub_im, hy, sub_zero]; exact hm hw.1,
          sub_ne_zero.2 fun h => hw.2 (hi hw.1 (real_mem_Hbar y) h)⟩
    have hb2 : ContinuousOn (fun z : ℂ => (z - y).arg) (Hbar \ {(y : ℂ)}) :=
      N27_5Fin.arg_contOn.comp (continuous_id.sub continuous_const).continuousOn fun w hw =>
        ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw.1, sub_ne_zero.2 hw.2⟩
    have h2 := lift_diff punctured_Hbar ha (hb1.sub hb2) (G := fun w => (W w - W y) / (w - y))
      (fun w hw => (hL.2 y (real_mem_Hbar y) w hw.1 (Ne.symm hw.2)).1)
      (fun w hw => N4_2.argOf_div (sub_ne_zero.2 fun h => hw.2 (hi hw.1 (real_mem_Hbar y) h))
        (sub_ne_zero.2 hw.2)) (x := z) (y := z₁) ⟨hz, hzy⟩ ⟨hz₁, hz₁y⟩
    simp only [Pi.sub_apply] at h2
    rw [h1, sub_self] at h2
    exact sub_eq_zero.1 h2
  have hreal : ∀ {p q : ℝ}, (W p).im = 0 → (W q).im = 0 → p ≠ q → 0 < (quot W p q).re →
      (W q - W p).arg = ((q : ℂ) - p).arg := by
    intro p q hp hq hpq hpos
    have h1 : quot W p q = (((W q).re - (W p).re) / (q - p) : ℝ) := by
      unfold quot
      rw [← Complex.re_add_im (W q), ← Complex.re_add_im (W p), hp, hq]
      push_cast; simp
    have h2 : W q - W p = ((((W q).re - (W p).re) / (q - p) : ℝ) : ℂ) * ((q : ℂ) - p) := by
      rw [← h1, quot, div_mul_cancel₀]
      exact sub_ne_zero.2 fun h => hpq (Complex.ofReal_injective h).symm
    rw [h1, Complex.ofReal_re] at hpos
    rw [h2, Complex.arg_real_mul _ hpos]
  have hxx : ((x' : ℝ) : ℂ) ≠ (x : ℂ) := fun h => hne (Complex.ofReal_injective h).symm
  have hYx' : ((x : ℝ) : ℂ) ≠ (Y : ℂ) := fun h => hYx (Complex.ofReal_injective h).symm
  have hpos : 0 < (quot W x x').re := by
    have h1 := (hL.2 x (real_mem_Hbar x) x' (real_mem_Hbar x') hxx.symm).1
    rw [h0] at h1
    have h2 : quot W x x' = (‖quot W x x'‖ : ℂ) := by
      have := h1.2
      rw [show cis 0 = 1 by unfold cis; simp, mul_one] at this
      exact this
    rw [h2, Complex.ofReal_re]
    exact norm_pos_iff.2 h1.1
  have h1 := key x hx x' (real_mem_Hbar x') hxx (by rw [h0, hreal hx hx' hne hpos, sub_self])
    Y (real_mem_Hbar Y) hYx'.symm
  have h2 : (W Y - W x).arg = ((Y : ℂ) - x).arg := hreal hx hY hYx.symm (by rwa [quot_symm])
  rw [h2, sub_self] at h1
  refine key Y hY x (real_mem_Hbar x) hYx' ?_
  rw [(hL.2 Y (real_mem_Hbar Y) x (real_mem_Hbar x) hYx'.symm).2, h1, hreal hY hx hYx hinc, sub_self]

/-- **The reading of an incoming passage.** -/
theorem turn_clause {W : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    (hL : PairLift Hbar W L) {Y : ℝ} (hY0 : Y ≠ 0)
    (hY : L Y 0 = (W 0 - W Y).arg - (0 - (Y : ℂ)).arg) {p : ℝ → ℂ} {a : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hs : liftedSecants I p a) {v : ℝ → ℝ} {T : ℝ} (hT : T ∈ I) (hv : ContinuousOn v (Ioc 0 1))
    (hvI : ∀ t ∈ Ioc (0 : ℝ) 1, v t ∈ I ∧ v t < T) (hvW : ∀ t ∈ Ioc (0 : ℝ) 1, p (v t) = W (t * Y : ℝ))
    (hT0 : p T = W 0) (hstart : a (v 1) T = (p T - p (v 1)).arg) :
    ∀ t ∈ Ioc (0 : ℝ) 1, a (v t) T - L (t * Y : ℝ) 0 = (-(Y : ℂ)).arg := by
  intro t ht
  have hne : ∀ t ∈ Ioc (0 : ℝ) 1, ((t * Y : ℝ) : ℂ) ≠ 0 := fun t ht h => by
    rw [Complex.ofReal_eq_zero] at h
    exact (mul_ne_zero ht.1.ne' hY0) h
  have ha : ContinuousOn (fun t => a (v t) T) (Ioc 0 1) :=
    hs.1.comp (f := fun t => (v t, T)) (hv.prodMk continuousOn_const) fun t ht =>
      ⟨(hvI t ht).1, hT, (hvI t ht).2⟩
  have hb : ContinuousOn (fun t : ℝ => L (t * Y : ℝ) 0 + (-(Y : ℂ)).arg) (Ioc 0 1) := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact hL.1.comp (f := fun t : ℝ => (((t * Y : ℝ) : ℂ), (0 : ℂ))) (by fun_prop) fun t ht =>
      ⟨real_mem_Hbar _, by simpa using real_mem_Hbar 0, hne t ht⟩
  have h1 := lift_diff (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1)) ha hb
    (G := fun t => W 0 - W (t * Y : ℝ))
    (fun t ht => by
      have := hs.2 (v t, T) ⟨(hvI t ht).1, hT, (hvI t ht).2⟩
      simp only [hT0, hvW t ht] at this
      exact this)
    (fun t ht => by
      have h2 := (hL.2 _ (real_mem_Hbar (t * Y)) 0 (by simpa using real_mem_Hbar 0) (hne t ht)).1
      have h3 : ArgOf (-(Y : ℂ)).arg (0 - ((t * Y : ℝ) : ℂ)) := by
        have h4 : (0 : ℂ) - ((t * Y : ℝ) : ℂ) = (t : ℂ) * (-(Y : ℂ)) := by push_cast; ring
        have h5 : (0 - ((t * Y : ℝ) : ℂ)).arg = (-(Y : ℂ)).arg := by
          rw [h4, Complex.arg_real_mul _ ht.1]
        rw [← h5]
        exact argOf_arg (by rw [zero_sub]; exact neg_ne_zero.2 (hne t ht))
      have h6 := N27_2.arg_mul h2 h3
      rwa [div_mul_cancel₀ _ (by rw [zero_sub]; exact neg_ne_zero.2 (hne t ht))] at h6)
    ht (right_mem_Ioc.2 one_pos)
  have h7 : p (v 1) = W Y := by rw [hvW 1 (right_mem_Ioc.2 one_pos), one_mul]
  simp only [one_mul] at h1
  rw [hstart, hT0, h7, hY, zero_sub] at h1
  linarith

end IGBlueprint.Lib.N27_4Fin
