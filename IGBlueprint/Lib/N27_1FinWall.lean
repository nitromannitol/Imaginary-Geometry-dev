import IGBlueprint.Lib.N27_1FinTip
import IGBlueprint.Lib.N29_1Deck

/-!
# Node 27.1: the argument of the corridor at the wall, and the index shift

`Corr.wall_lim`: near the target `s` of the corridor the argument `aC` tends to one whole number of
turns. `Logs.shift`, `aC_shift`: a turn of the lifted word changes that number by one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem argOf_zero_of_pos {r : ℝ} (hr : 0 < r) : ArgOf 0 (r : ℂ) := by
  have := argOf_of_pos (x := 0) hr
  simpa [cis] using this

/-- An argument of the derivative of a flat map which vanishes on the diameter. -/
theorem FlatAt.exists_arg {Q : ℂ → ℂ} {x r : ℝ} (hQ : FlatAt Q x r) (hr : 0 < r) :
    ∃ g : ℂ → ℝ, ContinuousOn g (ball (x : ℂ) r) ∧ (∀ u ∈ ball (x : ℂ) r, ArgOf (g u) (deriv Q u)) ∧
      ∀ t ∈ Ioo (x - r) (x + r), g t = 0 := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  obtain ⟨g, hg, he⟩ := log_on_convex isOpen_ball (convex_ball (x : ℂ) r) ⟨_, hx⟩
    (hQ.diff.deriv isOpen_ball) fun z hz =>
      QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hQ.diff hQ.inj hz
  have hpos : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → ArgOf 0 (deriv Q t) := fun t ht => by
    obtain ⟨h1, h2⟩ := hQ.pos t ht
    have : deriv Q t = ((deriv Q t).re : ℂ) := Complex.ext rfl h1
    rw [this]; exact argOf_zero_of_pos h2
  obtain ⟨n, hn⟩ := argOf_diff (argOf_im (he x hx)) (hpos x hx)
  have hmem : ∀ t : ℝ, t ∈ Ioo (x - r) (x + r) → (t : ℂ) ∈ ball (x : ℂ) r := fun t ht => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn (fun u => (g u).im - n * fullTurn) (ball (x : ℂ) r) :=
    (Complex.continuous_im.comp_continuousOn hg.continuousOn).sub continuousOn_const
  have ha : ∀ u ∈ ball (x : ℂ) r, ArgOf ((g u).im - n * fullTurn) (deriv Q u) := fun u hu => by
    have := (argOf_add_int_mul (x := (g u).im) (z := deriv Q u) (-n)).2 (argOf_im (he u hu))
    rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
  refine ⟨fun u => (g u).im - n * fullTurn, hc, ha, fun t ht => ?_⟩
  refine lift_unique (X := ℝ) (S := Ioo (x - r) (x + r)) (a := fun t : ℝ => (g t).im - n * fullTurn)
    (b := fun _ => 0) (w := fun t : ℝ => deriv Q t) isPreconnected_Ioo
    (hc.comp Complex.continuous_ofReal.continuousOn fun t ht => hmem t ht) continuousOn_const
    (fun t ht => ha t (hmem t ht)) (fun t ht => hpos t (hmem t ht)) (x₀ := x)
    ⟨by linarith, by linarith⟩ ?_ t ht
  show (g x).im - n * fullTurn = 0
  linarith

section Wall

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

/-- **The wall.** -/
theorem Corr.wall_lim : ∃ n : ℤ, ∀ x ∈ Ioo (s - δ) (s + δ),
    Tendsto (aC K ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (n * fullTurn)) := by
  have hδ := C.chart.pos
  obtain ⟨g, hg, ha, h0⟩ := C.flat1.exists_arg hδ
  have hO : IsOpen (H ∩ ball (s : ℂ) δ) := isOpen_H.inter isOpen_ball
  have hOc : IsPreconnected (H ∩ ball (s : ℂ) δ) := (convex_H.inter (convex_ball _ _)).isPreconnected
  obtain ⟨p, hp⟩ : (H ∩ ball (s : ℂ) δ).Nonempty := by
    have := neBot_H s
    exact (mem_closure_iff_nhdsWithin_neBot.2 this |> mem_closure_iff_nhds.1) _
      (ball_mem_nhds _ hδ) |>.mono fun z hz => ⟨hz.2, hz.1⟩
  have hl := C.aC_lift L
  have hd : ∀ u ∈ H ∩ ball (s : ℂ) δ, ArgOf (g u) (deriv (fun u => phys K o (G u)) u) := fun u hu => by
    have h1 : deriv Q u = deriv (fun u => phys K o (G u)) u := by
      have h2 : Q =ᶠ[𝓝 u] fun u => phys K o (G u) + Complex.I :=
        eventuallyEq_of_mem (hO.mem_nhds hu) fun w hw => (C.eq1 hw).symm
      rw [h2.deriv_eq, deriv_add_const]
    rw [← h1]; exact ha u hu.2
  obtain ⟨n, hn⟩ := argOf_diff (hl.2 p hp.1) (hd p hp)
  refine ⟨n, fun x hx => ?_⟩
  have hxb : (x : ℂ) ∈ ball (s : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : Tendsto g (𝓝[H] (x : ℂ)) (𝓝 0) := by
    rw [← h0 x hx]
    exact (hg.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u => g u + n * fullTurn) (𝓝[H] (x : ℂ)) (𝓝 (n * fullTurn)) := by
    simpa using h1.add_const (n * fullTurn)
  refine h2.congr' ?_
  have h3 : H ∩ ball (s : ℂ) δ ∈ 𝓝[H] (x : ℂ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb))
  filter_upwards [h3] with u hu
  have := connected_turn_constant hOc ((hl.1.mono inter_subset_left).sub (hg.mono inter_subset_right))
    (fun y hy => argOf_diff (hl.2 y hy.1) (hd y hy)) hu hp
  change aC K ℓ₁ ℓ₂ ℓ₃ u - g u = aC K ℓ₁ ℓ₂ ℓ₃ p - g p at this
  linarith

end Wall

/-! ### The index shift -/

theorem opening_f_congr {o o' : Opening} (hz : o'.z = o.z) {j : ℤ} (hw : o'.a.w = o.a.w + j * fullTurn) :
    o'.f = o.f := by
  have h1 : cis o'.a.w = cis o.a.w := by
    rw [hw]
    have := cis_sub_int_mul (o.a.w + j * fullTurn) j
    rw [add_sub_cancel_right] at this
    exact this.symm
  funext w
  unfold Opening.f Opening.poleImage
  rw [h1, hz]

theorem Corr.congr {K : Set ℂ} {o o' : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
    (hz : o'.z = o.z) (hf : o'.f = o.f) : Corr K o' s G k₀ Q δ := by
  have hp : ∀ p, phys K o' p = phys K o p := fun p => by unfold phys; rw [hf]
  exact ⟨C.hull, by rw [hz]; exact C.hz, C.chart, fun u hu => by rw [hf]; exact C.ne u hu,
    fun u hu => by rw [hp]; exact C.conf u hu, fun u hu => by rw [hz]; exact C.small u hu, C.flat1, C.Qs,
    fun u hu => by show phys K o' (G u) + Complex.I = _; rw [hp]; exact C.eq1 hu⟩

theorem Logs.shift {o o' : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}
    (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (hz : o'.z = o.z) {j : ℤ} (hw : o'.a.w = o.a.w + j * fullTurn) :
    Logs o' G k₀ δ (fun u => ℓ₁ u + (j * fullTurn : ℝ) * Complex.I)
      (fun u => ℓ₂ u + (j * fullTurn : ℝ) * Complex.I) ℓ₃ := by
  have hf := opening_f_congr hz hw
  have he : ∀ c : ℂ, Complex.exp (c + (j * fullTurn : ℝ) * Complex.I) = Complex.exp c := fun c => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    unfold fullTurn; push_cast; ring
  refine ⟨L.d1.add_const _, fun u hu => by rw [he, hf]; exact L.e1 u hu, ?_, L.d2.add_const _,
    fun u hu => by rw [he, hf]; exact L.e2 u hu, ?_, L.d3, L.e3, L.n3⟩
  · rw [L.n1, hw]; push_cast; ring
  · rw [Complex.add_im, L.n2, hw]
    simp; ring

theorem aC_shift {K : Set ℂ} (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (j : ℤ) (u : ℂ) :
    aC K (fun u => ℓ₁ u + (j * fullTurn : ℝ) * Complex.I) (fun u => ℓ₂ u + (j * fullTurn : ℝ) * Complex.I) ℓ₃ u =
      aC K ℓ₁ ℓ₂ ℓ₃ u - j * fullTurn := by
  have h1 : zet (fun u => ℓ₁ u + (j * fullTurn : ℝ) * Complex.I) u = zet ℓ₁ u + (j * fullTurn : ℝ) := by
    unfold zet; linear_combination (-(j * fullTurn : ℝ) : ℂ) * Complex.I_sq
  have h2 : E (zet ℓ₁ u + (j * fullTurn : ℝ)) = E (zet ℓ₁ u) := by
    unfold E
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
    unfold fullTurn; push_cast; ring
  unfold aC turnArg
  rw [h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
  ring

end IGBlueprint.Lib.N27_1Fin
