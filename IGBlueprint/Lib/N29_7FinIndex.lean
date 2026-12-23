import IGBlueprint.Lib.N29_7FinWind

/-! The index of the turn is one number for both walls, and the factor through the cover map sends
the two walls to the two banks of the tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {e : PlaneRay} {s : ℝ} {F g : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ}

theorem arg_real_pos {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (h : a.re < b.re) : (b - a).arg = 0 := by
  rw [show b - a = ((b.re - a.re : ℝ) : ℂ) by rw [← ofReal_re_of ha, ← ofReal_re_of hb]; push_cast; simp]
  exact Complex.arg_ofReal_of_nonneg (by linarith)

theorem arg_real_neg {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (h : a.re < b.re) : (a - b).arg = π := by
  rw [show a - b = ((a.re - b.re : ℝ) : ℂ) by rw [← ofReal_re_of ha, ← ofReal_re_of hb]; push_cast; simp]
  exact Complex.arg_ofReal_of_neg (by linarith)

section
variable (C : Cellmap e F τ σ T) (c : Chart e s F g (Ws τ σ s))
include C c

/-- The turn from a visible wall point to every other point. -/
theorem from_wall {x : ℝ} (hx : x ∈ Ws τ σ s) : ∃ m : ℤ, ∀ w ∈ Half (Ws τ σ s), w ≠ x →
    T x w - Lam e s (g x, g w) = (g w - g x).arg - (w - x).arg + m * (2 * π) := by
  have hxH := half_of_W hx
  have hneH : ∀ w ∈ H, w ≠ (x : ℂ) := fun w hw h => by
    have : 0 < w.im := hw
    rw [h] at this; simp at this
  have hc : ContinuousOn (fun w => T x w - Lam e s (g x, g w)) (Half (Ws τ σ s) \ {(x : ℂ)}) :=
    (off_cont C c).comp (f := fun w : ℂ => ((x : ℂ), w)) (by fun_prop) fun w hw => ⟨hxH, hw.1, Ne.symm hw.2⟩
  have hgx := c.real x hx
  have him : ∀ w ∈ Half (Ws τ σ s) \ {(x : ℂ)}, 0 ≤ (g w - g x).im ∧ g w - g x ≠ 0 := by
    intro w hw
    refine ⟨?_, sub_ne_zero.2 fun h => hw.2 (g_inj C c hw.1 hxH h)⟩
    rw [Complex.sub_im, hgx, sub_zero]
    exact (c.vis w hw.1).1
  have hc2 : ContinuousOn (fun w => (g w - g x).arg - (w - (x : ℂ)).arg) (Half (Ws τ σ s) \ {(x : ℂ)}) := by
    refine ContinuousOn.sub ?_ ?_
    · exact contOn_arg.comp ((c.cont.mono sdiff_subset).sub continuousOn_const) fun w hw => him w hw
    · refine contOn_arg.comp (by fun_prop) fun w hw => ⟨?_, sub_ne_zero.2 hw.2⟩
      simpa using half_im hw.1
  have hH : H ⊆ Half (Ws τ σ s) \ {(x : ℂ)} := fun w hw => ⟨half_of_H hw, hneH w hw⟩
  obtain ⟨m, hm⟩ := arg_const convex_H.isPreconnected (hc.mono hH) (hc2.mono hH)
    (z := fun w => (g w - g x) / (w - x)) (fun w hw => by
      have hw' := hH hw
      have h1 := (Lam_spec C.fine.gen s).arg (g x, g w) (g_tp C c (p := (x, w)) hxH hw'.1 (Ne.symm hw'.2))
      have h2 := (C.turn.2 x (half_sub hxH) w (half_sub hw'.1) (Ne.symm hw'.2)).1
      have h3 := argOf_div h2 h1
      have h4 : g w ≠ g x := sub_ne_zero.1 (him w hw').2
      rw [dslope_of_ne _ h4, slope_def_field, c.val _ hxH, c.val _ hw'.1] at h3
      convert h3 using 1
      have h5 : F w - F x ≠ 0 := sub_ne_zero.2 fun h => hw'.2 (C.inj (half_sub hw'.1) (half_sub hxH) h)
      have h6 : g w - g x ≠ 0 := (him w hw').2
      have h7 : w - (x : ℂ) ≠ 0 := sub_ne_zero.2 hw'.2
      field_simp)
    (fun w hw => argOf_div (argOf_principal (him w (hH hw)).2) (argOf_principal (sub_ne_zero.2 (hneH w hw))))
  refine ⟨m, fun w hw hwx => ?_⟩
  exact EqOn.of_subset_closure (s := H) (t := Half (Ws τ σ s) \ {(x : ℂ)}) (fun w hw => hm w hw) hc
    (hc2.add continuousOn_const) hH (fun z hz => H_mem_closure (half_im hz.1)) ⟨hw, hwx⟩

/-- The index of the turn at a wall point. -/
theorem exists_index : ∃ m : ℝ → ℤ, (∀ x ∈ Ws τ σ s, ∀ w ∈ Half (Ws τ σ s), w ≠ x →
      T x w - Lam e s (g x, g w) = (g w - g x).arg - (w - x).arg + m x * (2 * π)) ∧
    ContinuousOn m (Ws τ σ s) ∧
    (∀ u ∈ Ws τ σ s, ∀ v ∈ Ws τ σ s, u < v → ((g u).re < (g v).re ↔ m u = m v)) := by
  choose! m hm using fun x (hx : x ∈ Ws τ σ s) => from_wall C c hx
  have hcmp : ∀ u ∈ Ws τ σ s, ∀ v ∈ Ws τ σ s, u < v →
      ((g u).re < (g v).re ∧ m u = m v) ∨ ((g v).re < (g u).re ∧ m v = m u + 1) := by
    intro u hu v hv huv
    have hne : (u : ℂ) ≠ v := by exact_mod_cast huv.ne
    have h1 := hm u hu v (half_of_W hv) (Ne.symm hne)
    have h2 := hm v hv u (half_of_W hu) hne
    have h3 : T u v = T v u := (C.turn.2 u (half_sub (half_of_W hu)) v (half_sub (half_of_W hv)) hne).2
    have h4 : Lam e s (g v, g u) = Lam e s (g u, g v) :=
      lam_symm C.fine.gen (g_tp C c (p := (u, v)) (half_of_W hu) (half_of_W hv) hne)
    rw [arg_real_pos (a := (u : ℂ)) (b := v) (by simp) (by simp) (by simpa using huv)] at h1
    rw [arg_real_neg (a := (u : ℂ)) (b := v) (by simp) (by simp) (by simpa using huv), ← h3, h4] at h2
    rw [h1] at h2
    have hpi := Real.pi_pos
    have hgne : (g u).re ≠ (g v).re := fun h => hne (g_inj C c (half_of_W hu) (half_of_W hv)
      (by rw [← ofReal_re_of (c.real u hu), ← ofReal_re_of (c.real v hv), h]))
    rcases lt_or_gt_of_ne hgne with h | h
    · left
      rw [arg_real_pos (c.real u hu) (c.real v hv) h, arg_real_neg (c.real u hu) (c.real v hv) h] at h2
      refine ⟨h, ?_⟩
      have h5 : ((m u : ℝ) - m v) * (2 * π) = 0 := by linarith
      have h6 := (mul_eq_zero.1 h5).resolve_right (by positivity)
      exact_mod_cast sub_eq_zero.1 h6
    · right
      rw [arg_real_pos (c.real v hv) (c.real u hu) h, arg_real_neg (c.real v hv) (c.real u hu) h] at h2
      refine ⟨h, ?_⟩
      have h5 : ((m u : ℝ) + 1 - m v) * (2 * π) = 0 := by linarith
      have h6 := (mul_eq_zero.1 h5).resolve_right (by positivity)
      have h7 : (m v : ℝ) = ((m u + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7
  refine ⟨m, hm, ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨Θ, hΘ⟩ := C.exists_diag
    intro x hx
    obtain ⟨r, hr, n, h1, h2, -⟩ := near C c hΘ hx
    have hx0 : |x - x| < r := by rwa [sub_self, abs_zero]
    have hloc : ∀ y ∈ ball x r, m y = m x := by
      intro y hy
      rw [mem_ball, Real.dist_eq] at hy
      rcases lt_trichotomy x y with h | h | h
      · rcases hcmp x hx y (h1 y hy) h with h3 | h3
        · exact h3.2.symm
        · exact absurd h3.1 (not_lt.2 (h2 x y hx0 hy h).1.le)
      · rw [h]
      · rcases hcmp y (h1 y hy) x hx h with h3 | h3
        · exact h3.2
        · exact absurd h3.1 (not_lt.2 (h2 y x hy hx0 h).1.le)
    have : m =ᶠ[𝓝 x] fun _ => m x := by filter_upwards [ball_mem_nhds x hr] with y hy using hloc y hy
    exact (continuousAt_const.congr this.symm).continuousWithinAt
  · rcases hcmp u hu v hv huv with h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · refine ⟨fun h' => absurd h' (not_lt.2 h.1.le), fun h' => ?_⟩
      rw [h'] at h; omega

omit c in
theorem wr_conn : IsPreconnected (Wr τ s) := by
  refine (OrdConnected.mk fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, ?_⟩ : OrdConnected (Wr τ s)).isPreconnected
  exact (C.wall.rm.monotoneOn (hx.1.trans_le hz.1) hy.1 hz.2).trans_lt hy.2

omit c in
theorem wl_conn : IsPreconnected (Wl σ s) := by
  refine (OrdConnected.mk fun x hx y hy z hz => ⟨hz.2.trans_lt hy.1, ?_⟩ : OrdConnected (Wl σ s)).isPreconnected
  exact (C.wall.la.antitoneOn hx.1 (hz.2.trans_lt hy.1) hz.1).trans_lt hx.2

theorem mono_on {S : Set ℝ} (hS : S ⊆ Ws τ σ s) (hc : IsPreconnected S) : StrictMonoOn (fun x : ℝ => (g x).re) S := by
  obtain ⟨m, -, h2, h3⟩ := exists_index C c
  intro u hu v hv huv
  exact (h3 u (hS hu) v (hS hv) huv).2 (hc.constant (h2.mono hS) hu hv)

omit C in
theorem g_re_cont : ContinuousOn (fun x : ℝ => (g x).re) (Ws τ σ s) :=
  Complex.continuous_re.comp_continuousOn (c.cont.comp Complex.continuous_ofReal.continuousOn fun _ hx => half_of_W hx)

/-- The right wall lies on the bank before the tip. -/
theorem right_place {x : ℝ} (hx : x ∈ Wr τ s) : (g x).re ∈ Ioo (-e.V s) (-e.U s) := by
  have ho : IsOpen (Wr τ s) := C.wall.rc.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho x hx
  have hI : Ioo (x - r) (x + r) ⊆ Wr τ s := by rw [← Real.ball_eq_Ioo]; exact hsub
  have hW : Ioo (x - r) (x + r) ⊆ Ws τ σ s := hI.trans subset_union_left
  refine Arc.right (τ := τ) (y := fun x => (g x).re) C.fine ⟨(g_re_cont c).mono hW,
    (mono_on C c subset_union_left (wr_conn C)).mono hI, C.wall.rc.mono fun y hy => (hI hy).1,
    (C.wall.rm.mono fun y hy => (hI hy).1).injOn, fun y hy => (hI hy).2.le, fun y hy => ?_, fun y hy => ?_⟩
    (C.wall.rm.mono fun y hy => (hI hy).1) (x := x) ⟨by linarith, by linarith⟩
  · rw [ofReal_re_of (c.real y (hW hy))]; exact c.vis _ (half_of_W (hW hy))
  · rw [ofReal_re_of (c.real y (hW hy)), c.val _ (half_of_W (hW hy)), C.wall.right y (hI hy).1, deck_zero']

/-- The left wall lies on the bank after the tip. -/
theorem left_place {x : ℝ} (hx : x ∈ Wl σ s) : (g x).re ∈ Ioo (-e.U s - 2 * π) (-e.V s) := by
  have ho : IsOpen (Wl σ s) := C.wall.lc.isOpen_inter_preimage isOpen_Iio isOpen_Iio
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho x hx
  have hI : Ioo (x - r) (x + r) ⊆ Wl σ s := by rw [← Real.ball_eq_Ioo]; exact hsub
  have hW : Ioo (x - r) (x + r) ⊆ Ws τ σ s := hI.trans subset_union_right
  refine Arc.left (τ := σ) (y := fun x => (g x).re) C.fine ⟨(g_re_cont c).mono hW,
    (mono_on C c subset_union_right (wl_conn C)).mono hI, C.wall.lc.mono fun y hy => (hI hy).1,
    (C.wall.la.mono fun y hy => (hI hy).1).injOn, fun y hy => (hI hy).2.le, fun y hy => ?_, fun y hy => ?_⟩
    (C.wall.la.mono fun y hy => (hI hy).1) (x := x) ⟨by linarith, by linarith⟩
  · rw [ofReal_re_of (c.real y (hW hy))]; exact c.vis _ (half_of_W (hW hy))
  · rw [ofReal_re_of (c.real y (hW hy)), c.val _ (half_of_W (hW hy)), C.wall.left y (hI hy).1]; rfl

theorem place_lt {u v : ℝ} (hu : u ∈ Ws τ σ s) (hv : v ∈ Ws τ σ s) (huv : u < v) : (g u).re < (g v).re := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact mono_on C c subset_union_left (wr_conn C) hu hv huv
  · exact absurd huv (not_lt.2 (hv.1.trans hu.1).le)
  · exact (left_place C c hu).2.trans (right_place C c hv).1
  · exact mono_on C c subset_union_right (wl_conn C) hu hv huv

/-- **One index for both walls.** -/
theorem exists_offset : ∃ n : ℤ, ∀ u ∈ Ws τ σ s, ∀ v ∈ Ws τ σ s, u < v →
    T u v - Lam e s (g u, g v) = n * (2 * π) := by
  obtain ⟨m, h1, -, h3⟩ := exists_index C c
  by_cases hne : (Ws τ σ s).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hall : ∀ x ∈ Ws τ σ s, m x = m x₀ := by
      intro x hx
      rcases lt_trichotomy x x₀ with h | h | h
      · exact (h3 x hx x₀ hx₀ h).1 (place_lt C c hx hx₀ h)
      · rw [h]
      · exact ((h3 x₀ hx₀ x hx h).1 (place_lt C c hx₀ hx h)).symm
    refine ⟨m x₀, fun u hu v hv huv => ?_⟩
    have hne : (v : ℂ) ≠ u := by exact_mod_cast huv.ne'
    rw [h1 u hu v (half_of_W hv) hne, arg_real_pos (c.real u hu) (c.real v hv) (place_lt C c hu hv huv),
      arg_real_pos (a := (u : ℂ)) (b := v) (by simp) (by simp) (by simpa using huv), hall u hu]
    ring
  · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hne⟩

/-- The canonical argument along the right wall. -/
theorem lam_right {u v : ℝ} (hu : u ∈ Wr τ s) (hv : v ∈ Wr τ s) (huv : u < v) :
    Lam e s (g u, g v) = arc e (τ u) (τ v) := by
  have hu' : u ∈ Ws τ σ s := Or.inl hu
  have hv' : v ∈ Ws τ σ s := Or.inl hv
  rw [Lam_old C.fine (C.wall.rm hu.1 hv.1 huv) hv.2.le (c.vis _ (half_of_W hu')) (c.vis _ (half_of_W hv'))
    (by rw [c.val _ (half_of_W hu'), C.wall.right u hu.1]) (by rw [c.val _ (half_of_W hv'), C.wall.right v hv.1]),
    arg_real_pos (c.real u hu') (c.real v hv') (place_lt C c hu' hv' huv), sub_zero]

/-- The canonical argument along the left wall, which is traversed backwards. -/
theorem lam_left {u v : ℝ} (hu : u ∈ Wl σ s) (hv : v ∈ Wl σ s) (huv : u < v) :
    Lam e s (g u, g v) = arc e (σ v) (σ u) - π := by
  have hu' : u ∈ Ws τ σ s := Or.inr hu
  have hv' : v ∈ Ws τ σ s := Or.inr hv
  have hne : (u : ℂ) ≠ v := by exact_mod_cast huv.ne
  have hp := g_tp C c (p := (u, v)) (half_of_W hu') (half_of_W hv') hne
  have hval : ∀ x : ℝ, x ∈ Wl σ s → Psi e s (g x + 2 * π * (1 : ℤ)) = e.tipLog (σ x) := by
    intro x hx
    rw [Psi_period, c.val _ (half_of_W (Or.inr hx)), C.wall.left x hx.1]
    simp only [Function.comp_apply, deck, fullTurn]; push_cast; ring
  have h1 := lam_shift C.fine.gen 1 hp
  have h2 := lam_symm C.fine.gen (tp_shift hp 1)
  simp only [Prod.swap_prod_mk] at h1 h2
  rw [← h1, ← h2, Lam_old C.fine (C.wall.la hu.1 hv.1 huv) hu.2.le (vis_period (c.vis _ (half_of_W hv')) 1)
    (vis_period (c.vis _ (half_of_W hu')) 1) (hval v hv) (hval u hu),
    show g u + 2 * π * (1 : ℤ) - (g v + 2 * π * (1 : ℤ)) = g u - g v by ring,
    arg_real_neg (c.real u hu') (c.real v hv') (place_lt C c hu' hv' huv)]

end

end IGBlueprint.Lib.N29_7Fin
