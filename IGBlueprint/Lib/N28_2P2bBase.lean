import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N28_2FinPerPull

/-!
# Node 28.2, piece P2b: conformal maps at a flat piece of the boundary

`base_chart`: an injective map of a half ball into the half-plane which is real on the diameter is the restriction of
an injective holomorphic map with positive derivatives on the diameter. `base_turn`: a lift of the argument of its
derivative has the same limit, a multiple of a full turn, at all points of an interval of the boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P2b

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (argOf_arg argOf_diff)

/-- The derivative at a real point of a map which is real on the real line and sends the upper side up. -/
theorem real_deriv_pos {g : ℂ → ℂ} {x : ℂ} {δ : ℝ} (hg : DifferentiableOn ℂ g (ball x δ)) (hi : InjOn g (ball x δ))
    (hr : ∀ w ∈ ball x δ, w.im = 0 → (g w).im = 0) (hu : ∀ w ∈ ball x δ, 0 < w.im → 0 < (g w).im) {y : ℝ}
    (hy : (y : ℂ) ∈ ball x δ) : (deriv g y).im = 0 ∧ 0 < (deriv g y).re := by
  have hne : deriv g y ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hg hi hy
  have hD : HasDerivAt g (deriv g y) (y : ℂ) := (hg.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt
  have hreal : ((y : ℂ)).im = 0 := Complex.ofReal_im y
  have h1 : (deriv g y).im = 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (g (s : ℂ)).im) (deriv g y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hD.comp_ofReal
    have h3 : (fun s : ℝ => (g (s : ℂ)).im) =ᶠ[𝓝 y] fun _ => 0 := by
      have h4 : ∀ᶠ s : ℝ in 𝓝 y, (s : ℂ) ∈ ball x δ :=
        (Complex.continuous_ofReal.tendsto y).eventually (isOpen_ball.mem_nhds hy)
      filter_upwards [h4] with s hs using hr _ hs (Complex.ofReal_im s)
    exact h2.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h3)
  refine ⟨h1, lt_of_le_of_ne ?_ fun h2 => hne (Complex.ext h2.symm h1)⟩
  -- the derivative along the vertical line
  have hv : HasDerivAt (fun s : ℝ => (y : ℂ) + (s : ℂ) * Complex.I) Complex.I 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (y : ℂ)
    simpa using this
  have h3 : HasDerivAt (fun s : ℝ => (g ((y : ℂ) + (s : ℂ) * Complex.I)).im) (deriv g y).re 0 := by
    have hD' : HasDerivAt g (deriv g y) ((y : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hD
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.scomp (0 : ℝ) hD' hv)
    simpa [mul_comm, Function.comp_def] using h4
  have h5 := h3.tendsto_slope_zero_right
  refine ge_of_tendsto h5 ?_
  have h6 : ∀ᶠ s : ℝ in 𝓝[>] 0, (y : ℂ) + (s : ℂ) * Complex.I ∈ ball x δ := by
    have h7 : Tendsto (fun s : ℝ => (y : ℂ) + (s : ℂ) * Complex.I) (𝓝 0) (𝓝 (y : ℂ)) := by
      simpa using hv.continuousAt.tendsto
    exact (h7.eventually (isOpen_ball.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h6, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  have h8 : 0 < (g ((y : ℂ) + (s : ℂ) * Complex.I)).im := hu _ hs (by simpa using hs0)
  have h9 : (g (y : ℂ)).im = 0 := hr _ hy hreal
  simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero, h9, sub_zero, smul_eq_mul]
  positivity

/-- A map of a half ball which is flat on the diameter. -/
structure FlatPiece (B : ℂ → ℂ) (x δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn B (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im})
  holo : DifferentiableOn ℂ B (ball (x : ℂ) δ ∩ {z | 0 < z.im})
  real : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (B z).im = 0
  up : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (B z).im
  inj : InjOn B (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im})

/-- **The reflected chart.** -/
theorem base_chart {B : ℂ → ℂ} {x δ : ℝ} (h : FlatPiece B x δ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) δ) ∧ InjOn g (ball (x : ℂ) δ) ∧
      (∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → g z = B z) ∧
      ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → (deriv g y).im = 0 ∧ 0 < (deriv g y).re := by
  obtain ⟨g, hg, hgf, hgc⟩ := N4_1.reflection_conj B x δ h.pos h.cont h.holo h.real
  have hi := N4_1.injOn_reflection h.up h.real h.inj hgf hgc
  refine ⟨g, hg, hi, hgf, fun y hy => real_deriv_pos hg hi (fun w hw h0 => ?_) (fun w hw h0 => ?_) hy⟩
  · rw [hgf w hw h0.ge]; exact h.real w hw h0
  · rw [hgf w hw h0.le]; exact h.up w hw h0

theorem argOf_turn {a : ℝ} {w : ℂ} (h : ArgOf a w) (j : ℤ) : ArgOf (a - j * fullTurn) w := by
  refine ⟨h.1, ?_⟩
  conv_lhs => rw [h.2]
  congr 1
  unfold cis fullTurn
  rw [show ((a - j * (2 * π) : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I - j * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- One integer near a base point. -/
theorem local_turn {B : ℂ → ℂ} {x δ : ℝ} (h : FlatPiece B x δ) {β : ℂ → ℝ} (hβ : ContinuousOn β H)
    (hβa : ∀ z ∈ H, ArgOf (β z) (deriv B z)) :
    ∃ n : ℤ, ∃ ε > 0, ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) ε → Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (n * fullTurn)) := by
  obtain ⟨g, hg, hi, hgB, hgd⟩ := base_chart h
  have hdc : ContinuousOn (deriv g) (ball (x : ℂ) δ) := (hg.deriv isOpen_ball).continuousOn
  have hx := mem_ball_self (x := (x : ℂ)) h.pos
  have h1 : ∀ᶠ z in 𝓝 (x : ℂ), 0 < (deriv g z).re :=
    (Complex.continuous_re.continuousAt.comp (hdc.continuousAt (isOpen_ball.mem_nhds hx))).tendsto.eventually_const_lt
      (hgd x hx).2
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (h1.and (isOpen_ball.mem_nhds hx))
  have hder : ∀ z ∈ ball (x : ℂ) ε ∩ H, deriv B z = deriv g z := fun z hz => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (hεs hz.1).2, N28_2FinPer.isOpen_H.mem_nhds hz.2] with w hw hw'
    exact (hgB w hw (le_of_lt hw')).symm
  have hargc : ContinuousOn (fun z => (deriv g z).arg) (ball (x : ℂ) ε) := fun z hz =>
    ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := deriv g) (Complex.continuousAt_arg (Or.inl (hεs hz).1))
      (hdc.continuousAt (isOpen_ball.mem_nhds (hεs hz).2)))
  have hSc : IsPreconnected (ball (x : ℂ) ε ∩ H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hint : ∀ z ∈ ball (x : ℂ) ε ∩ H, ∃ n : ℤ, β z - (deriv g z).arg = n * fullTurn := fun z hz => by
    have h2 := hβa z hz.2
    have h3 : deriv g z ≠ 0 := by rw [← hder z hz]; exact h2.1
    rw [hder z hz] at h2
    exact argOf_diff h2 (argOf_arg h3)
  set z₀ : ℂ := x + (ε / 2 : ℝ) * Complex.I with hz₀
  have hz₀S : z₀ ∈ ball (x : ℂ) ε ∩ H := by
    refine ⟨?_, show 0 < z₀.im by simp [hz₀]; linarith⟩
    rw [mem_ball, dist_eq_norm, hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := hint z₀ hz₀S
  refine ⟨n, ε, hε, fun y hy => ?_⟩
  have h4 : ∀ z ∈ ball (x : ℂ) ε ∩ H, β z = (deriv g z).arg + n * fullTurn := fun z hz => by
    have := N29_1.connected_turn_constant hSc ((hβ.mono inter_subset_right).sub (hargc.mono inter_subset_left))
      hint hz hz₀S
    have h5 : β z - (deriv g z).arg = β z₀ - (deriv g z₀).arg := this
    linarith
  have h5 : Tendsto (fun z => (deriv g z).arg + n * fullTurn) (𝓝[H] (y : ℂ)) (𝓝 (0 + n * fullTurn)) := by
    have h6 : (deriv g (y : ℂ)).arg = 0 :=
      Complex.arg_eq_zero_iff.2 ⟨(hgd y (hεs hy).2).2.le, (hgd y (hεs hy).2).1⟩
    have h7 := (hargc.continuousAt (isOpen_ball.mem_nhds hy)).tendsto
    rw [h6] at h7
    exact (h7.mono_left nhdsWithin_le_nhds).add_const _
  rw [zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy)] with z hz hz' using (h4 z ⟨hz', hz⟩).symm

theorem neBot_real (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]
  simp

/-- **One integer along the base.** -/
theorem base_turn {B : ℂ → ℂ} {β : ℂ → ℝ} {a b : ℝ} (h : ∀ x ∈ Ioo a b, ∃ δ, FlatPiece B x δ)
    (hβ : ContinuousOn β H) (hβa : ∀ z ∈ H, ArgOf (β z) (deriv B z)) :
    ∃ j : ℤ, ∀ x ∈ Ioo a b, Tendsto β (𝓝[H] (x : ℂ)) (𝓝 (j * fullTurn)) := by
  rcases (Ioo a b).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => by rw [h0] at hx; exact absurd hx (notMem_empty x)⟩
  have h1 : ∀ x : ℝ, ∃ n : ℤ, x ∈ Ioo a b → ∃ ε > 0, ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) ε →
      Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (n * fullTurn)) := fun x => by
    by_cases hx : x ∈ Ioo a b
    · obtain ⟨δ, hδ⟩ := h x hx
      obtain ⟨n, hn⟩ := local_turn hδ hβ hβa
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose n hn using h1
  have h2 : ∀ x ∈ Ioo a b, Tendsto β (𝓝[H] (x : ℂ)) (𝓝 (n x * fullTurn)) := fun x hx => by
    obtain ⟨ε, hε, h3⟩ := hn x hx
    exact h3 x (mem_ball_self hε)
  have h3 : ContinuousOn (fun x => (n x : ℝ) * fullTurn) (Ioo a b) := fun x hx => by
    obtain ⟨ε, hε, h4⟩ := hn x hx
    refine (continuousWithinAt_const (b := (n x : ℝ) * fullTurn)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x hε)] with y hy hy'
    have h5 : (y : ℂ) ∈ ball (x : ℂ) ε := by
      rwa [mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re]
    have := neBot_real y
    exact tendsto_nhds_unique (h2 y hy) (h4 y h5)
  refine ⟨n x₀, fun x hx => ?_⟩
  have h4 : (n x : ℝ) * fullTurn = n x₀ * fullTurn :=
    N29_1.connected_turn_constant isPreconnected_Ioo h3 (fun y _ => ⟨n y, rfl⟩) hx hx₀
  rw [← h4]; exact h2 x hx

end IGBlueprint.Lib.N28_2P2b
