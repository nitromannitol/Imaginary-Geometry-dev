import IGBlueprint.Lib.N11_1RepConvMark
import IGBlueprint.Lib.N11_1FinKoe
import IGBlueprint.Lib.N4_1GapReal
import IGBlueprint.Lib.N4_1Refl

/-! # Node 11.1, `Conv`: the maps of the flow near a free point of the line, uniformly in the time -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap IsForwardSol)
open InteractingSLE InteractingSLE.FiniteEndpoint InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

/-- `f` is nearly linear with a positive slope on the ball. -/
structure NearLin (f : ℂ → ℂ) (x ρ θ A : ℝ) : Prop where
  pos : 0 < A
  diff : DifferentiableOn ℂ f (ball (x : ℂ) ρ)
  lin : ∀ z ∈ ball (x : ℂ) ρ, ∀ z' ∈ ball (x : ℂ) ρ, ‖f z - f z' - A * (z - z')‖ ≤ θ * A * ‖z - z'‖
  slope : ∀ z ∈ ball (x : ℂ) ρ, ‖deriv f z - A‖ ≤ θ * A
  refl : ∀ z ∈ ball (x : ℂ) ρ, f (conj z) = conj (f z)
  real : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) ρ → (f t).im = 0

theorem ball_line {x ρ t : ℝ} (ht : |t| < ρ) : (x : ℂ) + t ∈ ball (x : ℂ) ρ := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]; exact ht

theorem ball_up {x ρ t : ℝ} (ht : |t| < ρ) : (x : ℂ) + t * Complex.I ∈ ball (x : ℂ) ρ := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact ht

/-- The slope of a map which preserves the line and the upper side is positive. -/
theorem slope_pos {f : ℂ → ℂ} {x ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (ball (x : ℂ) ρ))
    (hr : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) ρ → (f t).im = 0) (hu : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → 0 < (f z).im)
    (hne : deriv f x ≠ 0) : 0 < (deriv f x).re ∧ deriv f x = ((deriv f x).re : ℂ) := by
  have hxm : (x : ℂ) ∈ ball (x : ℂ) ρ := mem_ball_self hρ
  have hdx : HasDerivAt f (deriv f x) (x : ℂ) := (hd.differentiableAt (isOpen_ball.mem_nhds hxm)).hasDerivAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| < ρ := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hρ] with t ht
    simpa using ht
  have h1 : HasDerivAt (fun t : ℝ => f ((x : ℂ) + t)) (deriv f x * 1) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt.const_add _
    exact HasDerivAt.comp (0 : ℝ) (h₂ := f) (h := fun t : ℝ => (x : ℂ) + t) (by simpa using hdx) h2
  have h3 : HasDerivAt (fun t : ℝ => f ((x : ℂ) + t * Complex.I)) (deriv f x * Complex.I) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I (0 : ℝ) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)) |>.mul_const Complex.I).const_add (x : ℂ)
    exact HasDerivAt.comp (0 : ℝ) (h₂ := f) (h := fun t : ℝ => (x : ℂ) + t * Complex.I) (by simpa using hdx) h2
  have h1i : HasDerivAt (fun t : ℝ => (f ((x : ℂ) + t)).im) (deriv f x).im 0 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [Function.comp_def] using this
  have h3i : HasDerivAt (fun t : ℝ => (f ((x : ℂ) + t * Complex.I)).im) (deriv f x).re 0 := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    simpa [Function.comp_def] using this
  have e1 : (deriv f x).im = 0 := by
    refine h1i.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with t ht
    have := hr (x + t) (by push_cast; exact ball_line ht)
    push_cast at this; exact this
  have e2 : 0 ≤ (deriv f x).re := by
    refine ge_of_tendsto h3i.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with t ht ht'
    have h4 : (f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := by simpa using hr x hxm
    have h5 := hu _ (ball_up (x := x) ht') (by simpa using ht)
    rw [zero_add, h4, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) h5.le
  have e3 : deriv f x = ((deriv f x).re : ℂ) := Complex.ext (by simp) (by simp [e1])
  exact ⟨lt_of_le_of_ne e2 fun e => hne (by rw [e3, ← e]; simp), e3⟩

open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos)

/-- The radius on which an injective map of the ball of radius `r` is linear up to the factor `θ`. -/
def rad (r θ : ℝ) : ℝ := min (r / 2) (θ * r / (4 * koebeDistExp))

theorem rad_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) : 0 < rad r θ := by
  have := koebeDistExp_pos
  exact lt_min (by positivity) (by positivity)

theorem nearLin_of_inj {f : ℂ → ℂ} {x r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hd : DifferentiableOn ℂ f (ball (x : ℂ) r)) (hi : InjOn f (ball (x : ℂ) r))
    (hc : ∀ z ∈ ball (x : ℂ) r, f (conj z) = conj (f z))
    (hre : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → (f t).im = 0) (hu : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (f z).im) :
    NearLin f x (rad r θ) θ (deriv f x).re := by
  have hK := koebeDistExp_pos
  have hxm : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hne := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hxm
  obtain ⟨hA, hAe⟩ := slope_pos hr hd hre hu hne
  set A := (deriv f x).re
  have hsub : ball (x : ℂ) (rad r θ) ⊆ ball (x : ℂ) r := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hsl : ∀ z ∈ ball (x : ℂ) (rad r θ), ‖deriv f z - A‖ ≤ θ * A := fun z hz => by
    have hz1 : ‖z - x‖ < rad r θ := by rwa [mem_ball, dist_eq_norm] at hz
    obtain ⟨g, -, -, h1⟩ := N11_1FinCov.seg_log (c := (x : ℂ)) (v := z - x) (r := r / 2) isOpen_ball hd hi (half_pos hr)
      (fun t ht y hy => by
        rw [mem_ball, dist_eq_norm] at hy ⊢
        have h2 : ‖(t : ℂ) * (z - x)‖ ≤ r / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have := hz1.le.trans (min_le_left (r / 2) (θ * r / (4 * koebeDistExp)))
          nlinarith [ht.2, norm_nonneg (z - x), ht.1]
        calc ‖y - x‖ = ‖(y - (x + t * (z - x))) + t * (z - x)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < r := by linarith)
    obtain ⟨h2, h3⟩ := h1 1 ⟨zero_le_one, le_rfl⟩
    rw [Complex.ofReal_one, one_mul, add_sub_cancel] at h2
    have h4 : ‖g 1‖ ≤ θ / 2 := by
      refine h3.trans ?_
      have := hz1.le.trans (min_le_right (r / 2) (θ * r / (4 * koebeDistExp)))
      rw [mul_one, div_le_iff₀ (half_pos hr)]
      calc koebeDistExp * ‖z - x‖ ≤ koebeDistExp * (θ * r / (4 * koebeDistExp)) := mul_le_mul_of_nonneg_left this hK.le
        _ = θ / 2 * (r / 2) := by field_simp; ring
    have h5 := Complex.norm_exp_sub_one_le (x := g 1) (h4.trans (by linarith))
    rw [h2, hAe, ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hA.le
  refine ⟨hA, hd.mono hsub, fun z hz z' hz' => ?_, hsl, fun z hz => hc z (hsub hz), fun t ht => hre t (hsub ht)⟩
  have h1 := (convex_ball (x : ℂ) (rad r θ)).norm_image_sub_le_of_norm_deriv_le (f := fun y => f y - A * y) (C := θ * A)
    (fun y hy => ((hd.mono hsub).differentiableAt (isOpen_ball.mem_nhds hy)).sub (by fun_prop)) (fun y hy => ?_) hz' hz
  · refine le_trans (le_of_eq ?_) h1
    congr 1; ring
  · have h2 : HasDerivAt (fun y => f y - A * y) (deriv f y - A * 1) y :=
      ((hd.mono hsub).differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt.sub ((hasDerivAt_id y).const_mul _)
    rw [h2.deriv, mul_one]
    exact hsl y hy

/-- **The flow near a free point of the line.** -/
theorem flow_nearLin {W : ℝ → ℝ} (hW : Continuous W) (h0 : W 0 = 0) {s x r θ : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hd : Disjoint (ball (x : ℂ) r) (fwdHull W s)) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) :
    ∃ f A, NearLin f x (rad (r / 2) θ) θ A ∧ EqOn f (fwdMap W s) (ball (x : ℂ) (rad (r / 2) θ) ∩ QuantumZipper.H) ∧
      ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) (rad (r / 2) θ) → (∃ u, IsForwardSol W (t : ℂ) s u) ∧ f t = fwdMap W s t := by
  have hr2 := half_pos hr
  obtain ⟨h1, h2, h3, h4, -⟩ := centredRefl_spec hW h0 hs hd
  have hal : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) (r / 2) → ∃ u, IsForwardSol W (t : ℂ) s u := fun t ht => by
    have hb : ball (t : ℂ) (r / 2) ⊆ ball (x : ℂ) r := ball_subset_ball' (by linarith [mem_ball.1 ht])
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact h00 (ball_subset_ball (half_le_self hr.le) (by simpa using ht))
    exact ZhanGT4.exists_isForwardSol_of_disjoint_ball hW h0 ht0 hs hr2 (hd.mono_left hb)
  have hval : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) (r / 2) → centredRefl W s t = fwdMap W s t := fun t ht => by
    obtain ⟨u, hu⟩ := hal t ht
    exact centredRefl_eq_of_isForwardSol hW hs hu
  have hup : ∀ z ∈ ball (x : ℂ) (r / 2), 0 < z.im → 0 < (centredRefl W s z).im := fun z hz hzi => by
    rw [h2 ⟨hz, hzi⟩]
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs ⟨hzi, fun h => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hz) h⟩
  have hinj : InjOn (centredRefl W s) (ball (x : ℂ) (r / 2)) := by
    refine N4_1.injOn_reflection (f := centredRefl W s) hup h4 ?_ (fun _ _ _ => rfl) fun z hz _ => ?_
    · rintro z ⟨hz, hzi⟩ z' ⟨hz', hzi'⟩ e
      rcases (show 0 ≤ z.im from hzi).eq_or_lt with h5 | h5 <;> rcases (show 0 ≤ z'.im from hzi').eq_or_lt with h6 | h6
      · have e1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h5])
        have e2 : z' = (z'.re : ℂ) := Complex.ext (by simp) (by simp [← h6])
        rw [e1] at hz e ⊢; rw [e2] at hz' e ⊢
        rw [hval _ hz, hval _ hz'] at e
        congr 1
        rcases lt_trichotomy z.re z'.re with h7 | h7 | h7
        · exact absurd (congrArg Complex.re e) (N4_1Gap.flow_mono hW h0 hs h7 (hal _ hz) (hal _ hz')).ne
        · exact h7
        · exact absurd (congrArg Complex.re e) (N4_1Gap.flow_mono hW h0 hs h7 (hal _ hz') (hal _ hz)).ne'
      · have := hup z' hz' h6
        rw [← e, h4 z hz h5.symm] at this
        exact absurd this (lt_irrefl _)
      · have := hup z hz h5
        rw [e, h4 z' hz' h6.symm] at this
        exact absurd this (lt_irrefl _)
      · rw [h2 ⟨hz, h5⟩, h2 ⟨hz', h6⟩] at e
        exact QuantumZipper.FwdHolo.injOn_fwdMap hW hs
          ⟨h5, fun h => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hz) h⟩
          ⟨h6, fun h => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hz') h⟩ e
    · rw [h3 z hz, Complex.conj_conj]
  have hsub : ball (x : ℂ) (rad (r / 2) θ) ⊆ ball (x : ℂ) (r / 2) := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  exact ⟨centredRefl W s, _, nearLin_of_inj hr2 hθ hθ1 h1 hinj h3 (fun t ht => h4 t ht (Complex.ofReal_im t)) hup,
    h2.mono (inter_subset_inter_left _ hsub), fun t ht => ⟨hal t (hsub ht), hval t (hsub ht)⟩⟩

end IGBlueprint.Lib.N11_1Rep
