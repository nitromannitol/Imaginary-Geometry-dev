import IGBlueprint.Lib.PrintedP16CutoffK2
import IGBlueprint.Lib.N74_1CollarBase

/-!
# Components cut off by the path: one collar for all later times

Near a good point one collar works for all later times: there `psi` is injective without zeros on a
full ball. By Koebe every logarithm of `psi` and of its derivative is then Lipschitz in the disk
near this point, with one constant for all times, and `joint_limit` gives the limits at the point,
jointly in the time and the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace)
open IGBlueprint.Lib.N74_1Collar (V collar_with_norm)
open QuantumZipper.CA.Koebe

/-! ## One collar for all later times -/

theorem exists_cis {Z : ℂ} (hZ : Z ∈ circle) : ∃ u : ℝ, cis u = Z := by
  refine ⟨Z.arg, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I Z
  rwa [mem_sphere_zero_iff_norm.1 hZ, Complex.ofReal_one, one_mul] at h1

theorem AtCut.collar {e : PlaneRay} {F : ℂ → ℂ} {S t₀ : ℝ} (h : AtCut e F S) (ht₀ : t₀ < S) {Z : ℂ}
    (hZ : Z ∈ good e F S t₀) : ∃ δ > 0, ∀ t ∈ Ico t₀ S, ∃ Ψ : ℂ → ℂ,
      DifferentiableOn ℂ Ψ (ball Z δ) ∧ InjOn Ψ (ball Z δ) ∧ EqOn Ψ (psi e F t) (D ∩ ball Z δ) ∧
        ∀ x ∈ ball Z δ, Ψ x ≠ 0 := by
  obtain ⟨hZc, N, G, hN, hZN, hG, hE, hG1, -⟩ := hZ
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN _ hZN
  obtain ⟨u, rfl⟩ := exists_cis hZc
  refine ⟨r / 2, half_pos hr, fun t ht => ?_⟩
  have h2 : 2 * (r / 2) = r := by ring
  have hV : ∀ r, V u u r = ball (cis u) r := fun r => by simp [V]
  -- the values near the point lie on the path before the time
  have hold : ∀ W ∈ circle ∩ ball (cis u) r, F W ∈ e.trace t := fun W hW => by
    have h1 := mem_sphere_zero_iff_norm.1 (hG1 W ⟨hrN hW.2, hW.1⟩)
    rw [← h.back ht₀ hW.1 h1 (tendsto_ext hN hG hE (hrN hW.2))]
    exact N21_3.trace_mono e ht.1 ((hull_trace h.1 ht₀.le).F_circle h1)
  obtain ⟨Ψ, hd, hi, he, hn⟩ := collar_with_norm (T := psi e F t) (α := u) (β := u)
    (δ := r / 2) (half_pos hr) ((h.psi_diff ht.2).mono inter_subset_left)
    (fun x hx => mem_D.2 (h.psi_mem ht.2 hx.1).1.1) ((h.psi_inj ht.2).mono inter_subset_left)
    (fun x hx => (h.psi_mem ht.2 hx.1).1.2) fun W hW hWV => by
      rw [h2, hV] at hWV
      have hWc : W ∈ circle := mem_sphere_zero_iff_norm.2 hW
      obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.1 isOpen_ball _ hWV
      obtain ⟨N', G', hN', hWN', hG', hE', hG1'⟩ := h.extend ht.2 hWc hr'
        fun Y hY => hold Y ⟨hY.1, hsub hY.2⟩
      exact ⟨G' W, mem_sphere_zero_iff_norm.1 (hG1' W ⟨hWN', hWc⟩), tendsto_ext hN' hG' hE' hWN'⟩
  rw [hV] at hd hi he hn
  refine ⟨Ψ, hd, hi, he, fun x hx h0 => ?_⟩
  have h00 : ‖Ψ x‖ = 0 := by rw [h0, norm_zero]
  rcases lt_trichotomy ‖x‖ 1 with h4 | h4 | h4
  · exact (h.psi_mem ht.2 (mem_D.2 h4)).1.2 (by rw [← he ⟨mem_D.2 h4, hx⟩, h0])
  · linarith [(hn x hx).2.1 h4]
  · linarith [(hn x hx).2.2 h4]

/-- The bounds of Koebe near the point, with one constant for all functions with this collar. -/
theorem koebe_bounds {f Ψ : ℂ → ℂ} {Z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : DifferentiableOn ℂ Ψ (ball Z δ)) (hi : InjOn Ψ (ball Z δ))
    (he : EqOn Ψ f (D ∩ ball Z δ)) (h0 : ∀ x ∈ ball Z δ, Ψ x ≠ 0) :
    ∀ x ∈ D ∩ ball Z (δ / 2),
      ‖deriv f x‖ ≤ (2 / (koebeCovConst * δ)) * ‖f x‖ ∧
      ‖deriv (deriv f) x‖ ≤ (2 * koebeDistExp / δ) * ‖deriv f x‖ := by
  intro x hx
  have hδ2 := half_pos hδ
  have hsub : ball x (δ / 2) ⊆ ball Z δ := ball_subset_ball' (by linarith [mem_ball.1 hx.2])
  have hxW : D ∩ ball Z δ ∈ 𝓝 x := (isOpen_ball.inter isOpen_ball).mem_nhds
    ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have hev : Ψ =ᶠ[𝓝 x] f := by filter_upwards [hxW] with y hy using he hy
  have hc := koebeCovConst_pos
  have h1 := koebeCovConst_mul_le_infDist hδ2 (hd.mono hsub) (hi.mono hsub)
  have h2 : infDist (Ψ x) (Ψ '' ball x (δ / 2))ᶜ ≤ ‖Ψ x‖ := by
    rw [← dist_zero_right]
    refine infDist_le_dist_of_mem ?_
    rintro ⟨y, hy, hy0⟩
    exact h0 y (hsub hy) hy0
  have h3 := mul_norm_deriv2_le (hd.mono hsub) (hi.mono hsub) hδ2
  rw [hev.deriv.deriv_eq, hev.deriv_eq] at h3
  rw [hev.deriv_eq] at h1
  rw [hev.eq_of_nhds] at h1 h2
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith

/-- A logarithm of `f` is Lipschitz where `f'` is bounded by `f`. -/
theorem lip_of_exp {L f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hL : DifferentiableOn ℂ L U) (he : ∀ x ∈ U, Complex.exp (L x) = f x) {C : ℝ}
    (hb : ∀ x ∈ U, ‖deriv f x‖ ≤ C * ‖f x‖) : ∀ x ∈ U, ∀ y ∈ U, ‖L y - L x‖ ≤ C * ‖y - x‖ := by
  intro x hx y hy
  refine hc.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hL.differentiableAt (hU.mem_nhds hz)) (fun z hz => ?_) hx hy
  have h1 := (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt.cexp
  have hev : (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz] with w hw using he w hw
  have h2 := hb z hz
  rw [← hev.deriv_eq, h1.deriv, ← he z hz, norm_mul, mul_comm C] at h2
  exact le_of_mul_le_mul_left h2 (norm_pos_iff.2 (Complex.exp_ne_zero _))

/-- A function of time and point which is continuous in the disk and Lipschitz near `Z`, with one
constant for all times, has a joint limit at `Z`. -/
theorem joint_limit {g : ℝ × ℂ → ℂ} {I : Set ℝ} (hg : ContinuousOn g (I ×ˢ D)) {Z : ℂ}
    (hZ : Z ∈ closure D) {t : ℝ} (ht : t ∈ I) {δ C : ℝ} (hδ : 0 < δ)
    (hL : ∀ s ∈ I, ∀ x ∈ D ∩ ball Z δ, ∀ y ∈ D ∩ ball Z δ, ‖g (s, y) - g (s, x)‖ ≤ C * ‖y - x‖) :
    ∃ L, Tendsto g (𝓝[I ×ˢ D] (t, Z)) (𝓝 L) := by
  have hcl : (t, Z) ∈ closure (I ×ˢ D) := by
    rw [closure_prod_eq]; exact ⟨subset_closure ht, hZ⟩
  have : (𝓝[I ×ˢ D] (t, Z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine CompleteSpace.complete (cauchy_map_iff.2 ⟨this, ?_⟩)
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  set M : ℝ := |C| + 1 with hM
  have hM0 : 0 < M := by positivity
  set ρ : ℝ := min δ (ε / (8 * M)) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (by positivity)
  obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 hZ ρ hρ0
  rw [dist_comm] at hy
  have hyδ : y ∈ D ∩ ball Z δ := ⟨hyD, mem_ball.2 (hy.trans_le (min_le_left _ _))⟩
  -- the values at the fixed point `y` are continuous in the time
  have h1 : Tendsto (fun s => g (s, y)) (𝓝[I] t) (𝓝 (g (t, y))) :=
    (hg (t, y) ⟨ht, hyD⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.prodMk continuous_const).tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun s hs => ⟨hs, hyD⟩⟩)
  have h2 : ∀ᶠ p in 𝓝[I ×ˢ D] (t, Z), dist (g p) (g (t, y)) < ε / 2 := by
    rw [nhdsWithin_prod_eq]
    have ha : ∀ᶠ s in 𝓝[I] t, s ∈ I ∧ dist (g (s, y)) (g (t, y)) < ε / 4 :=
      eventually_mem_nhdsWithin.and (Metric.tendsto_nhds.1 h1 _ (by positivity))
    have hb : ∀ᶠ x in 𝓝[D] Z, x ∈ D ∧ x ∈ ball Z ρ :=
      eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds Z hρ0))
    filter_upwards [ha.prod_mk hb] with p hp
    obtain ⟨⟨hs, hs'⟩, hxD, hx⟩ := hp
    have h3 := hL p.1 hs y hyδ p.2 ⟨hxD, ball_subset_ball (min_le_left _ _) hx⟩
    have h4 : ‖p.2 - y‖ < 2 * ρ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right p.2 y Z, mem_ball.1 hx]
    have h5 : C * ‖p.2 - y‖ ≤ M * (2 * ρ) :=
      mul_le_mul ((le_abs_self C).trans (by linarith)) h4.le (norm_nonneg _) hM0.le
    have h6 : M * (2 * ρ) ≤ ε / 4 := by
      have h7 : ρ ≤ ε / (8 * M) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h7
      linarith
    have h8 : dist (g p) (g (p.1, y)) ≤ ε / 4 := by
      rw [dist_eq_norm]; exact h3.trans (h5.trans h6)
    linarith [dist_triangle (g p) (g (p.1, y)) (g (t, y))]
  filter_upwards [h2.prod_mk h2] with q hq
  linarith [dist_triangle_right (g q.1) (g q.2) (g (t, y)), hq.1, hq.2]

end IGBlueprint.PrintedIV.Cutoff
