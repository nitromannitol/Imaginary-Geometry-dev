import IGBlueprint.Lib.N27_5BankBoundary
import InteractingSLE.Foundations.OrientationDisc

/-! 27.5 banks: the two sides of an arc are traversed in opposite directions by their disk maps. -/

open Set Filter Topology Complex Metric Function
open InteractingSLE.Orientation
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_5

/-- The open upper half disk of radius `δ`. -/
def halfBall (δ : ℝ) : Set ℂ := ball 0 δ ∩ {w : ℂ | 0 < w.im}

theorem isOpen_halfBall (δ : ℝ) : IsOpen (halfBall δ) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_im)

theorem mem_frontier_halfBall {δ : ℝ} (hδ : 0 < δ) (v : ℂ) :
    v ∈ frontier (halfBall δ) ↔ (0 ≤ v.im ∧ ‖v‖ ≤ δ) ∧ (v.im = 0 ∨ ‖v‖ = δ) := by
  have hcl : closure (halfBall δ) = {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ δ} := by
    apply Subset.antisymm
    · refine closure_minimal (fun w hw => ⟨le_of_lt hw.2, (mem_ball_zero_iff.1 hw.1).le⟩) ?_
      exact (isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_norm continuous_const)
    · rintro w ⟨hwi, hwn⟩
      set a : ℂ := (δ / 2 : ℝ) * I with ha
      have haim : a.im = δ / 2 := by simp [ha]
      have han : ‖a‖ = δ / 2 := by
        rw [ha, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
      have ht : Tendsto (fun s : ℝ => (1 - s) • w + s • a) (𝓝[>] 0) (𝓝 w) := by
        have h : Continuous fun s : ℝ => (1 - s) • w + s • a := by fun_prop
        have h0 := h.tendsto 0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s hs0 hs1
      have hs0' : (0 : ℝ) < s := hs0
      have hs1' : s < 1 := hs1
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith), abs_of_pos hs0', han]
        have h1 : (1 - s) * ‖w‖ ≤ (1 - s) * δ := mul_le_mul_of_nonneg_left hwn (by linarith)
        have h2 : 0 < s * δ := mul_pos hs0' hδ
        linarith
      · change 0 < ((1 - s) • w + s • a).im
        rw [add_im, smul_im, smul_im, haim, smul_eq_mul, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hwi) (mul_pos hs0' (half_pos hδ))
  rw [(isOpen_halfBall δ).frontier_eq, hcl]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    rw [not_or] at h
    exact h2 ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h1.2 h.2),
      lt_of_le_of_ne h1.1 (Ne.symm h.1)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h2 with h2 | h2
    · exact (show 0 < v.im from h.2).ne' h2
    · exact (mem_ball_zero_iff.1 h.1).ne h2

/-- A continuous argument on the closed upper half plane without the origin. -/
theorem continuousOn_arg_upper : ContinuousOn arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hz, hz0⟩
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : z.re < 0 := lt_of_le_of_ne h.1 fun e => hz0 (Complex.ext e h.2)
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero hre h.2).mono fun w hw => hw.1

theorem exp_mul_I_eq_iff {a b : ℝ} : exp (a * I) = exp (b * I) ↔ ∃ n : ℤ, a = b + n * (2 * π) := by
  rw [exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg Complex.im h
    simpa using h1
  · rw [h]; push_cast; ring

theorem exp_mul_I_ne {a b : ℝ} (h1 : 0 < b - a) (h2 : b - a < 2 * π) :
    exp (a * I) ≠ exp (b * I) := by
  intro h
  obtain ⟨n, hn⟩ := exp_mul_I_eq_iff.1 h.symm
  have hπ := Real.pi_pos
  have hn' : b - a = n * (2 * π) := by linarith
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith
  · rw [hn0, Int.cast_zero, zero_mul] at hn'; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

/-- **The direction of one side.** A disk parametrization of the boundary of the image of a half
disk runs along the image of the diameter in one direction, and this direction is read by the
winding number. -/
theorem side_direction (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ}
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgs : g '' sphere 0 1 = F '' frontier (halfBall δ)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ θ τ : ℝ → ℝ, ContinuousOn θ J → StrictMonoOn θ J →
        (∀ x ∈ J, |τ x| < δ) → (∀ x ∈ J, g (exp (θ x * I)) = F (τ x)) →
        StrictMonoOn (fun x => ε * τ x) J) ∧
      ∀ w : ℂ, w ∉ F '' frontier (halfBall δ) → ∀ M N : ℝ → ℂ,
        ContinuousOn M (Icc (-δ) δ) → (∀ x ∈ Icc (-δ) δ, exp (M x) = F (x : ℂ) - w) →
        ContinuousOn N (Icc 0 π) → (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - w) →
        (windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w : ℂ) * (2 * π * I) =
          ε * ((M δ - M (-δ)) + (N π - N 0)) := by
  have hπ := Real.pi_pos
  set E : ℝ → ℂ := fun θ => exp (θ * I) with hE
  have hEs : ∀ θ, E θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    rw [mem_sphere_zero_iff_norm]; exact norm_exp_ofReal_mul_I θ
  have hEc : Continuous E := by fun_prop
  have hEper : ∀ θ (n : ℤ), E (θ + n * (2 * π)) = E θ := fun θ n =>
    exp_mul_I_eq_iff.2 ⟨n, rfl⟩
  set u : ℝ → ℂ := fun θ => F.symm (g (E θ)) with hu
  have hFu : ∀ θ, F (u θ) = g (E θ) := fun θ => F.apply_symm_apply _
  have hufr : ∀ θ, u θ ∈ frontier (halfBall δ) := by
    intro θ
    have h : g (E θ) ∈ F '' frontier (halfBall δ) := hgs ▸ mem_image_of_mem g (hEs θ)
    obtain ⟨v, hv, e⟩ := h
    simp only [hu, ← e, F.symm_apply_apply]
    exact hv
  have huc : Continuous u := F.symm.continuous.comp
    (hgc.comp_continuous hEc fun θ => sphere_subset_closedBall (hEs θ))
  have huinj : ∀ θ θ', u θ = u θ' → E θ = E θ' := fun θ θ' h =>
    hgi (sphere_subset_closedBall (hEs θ)) (sphere_subset_closedBall (hEs θ'))
      (F.symm.injective h)
  have huper : ∀ θ θ', E θ = E θ' → u θ = u θ' := fun θ θ' h => by simp only [hu, h]
  -- the parameters of the two ends of the diameter
  have hend : ∀ x : ℝ, |x| = δ → (x : ℂ) ∈ frontier (halfBall δ) := fun x hx =>
    (mem_frontier_halfBall hδ _).2 ⟨⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, hx]⟩,
      Or.inl (ofReal_im x)⟩
  have hpre : ∀ v ∈ frontier (halfBall δ), ∀ c : ℝ, ∃ θ ∈ Ico c (c + 2 * π), u θ = v := by
    intro v hv c
    obtain ⟨ζ, hζ, e⟩ : F v ∈ g '' sphere 0 1 := hgs ▸ mem_image_of_mem F hv
    have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hζE : E (arg ζ) = ζ := by
      have h := norm_mul_exp_arg_mul_I ζ
      rwa [hζn, ofReal_one, one_mul] at h
    refine ⟨toIcoMod Real.two_pi_pos c (arg ζ), toIcoMod_mem_Ico _ _ _, ?_⟩
    have h1 : E (toIcoMod Real.two_pi_pos c (arg ζ)) = ζ := by
      refine (exp_mul_I_eq_iff.2 ⟨-toIcoDiv Real.two_pi_pos c (arg ζ), ?_⟩).trans hζE
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    simp only [hu, h1, e, F.symm_apply_apply]
  obtain ⟨a, haI0, ha⟩ := hpre _ (hend (-δ) (by rw [abs_neg, abs_of_pos hδ])) 0
  obtain ⟨b, hb', hb⟩ := hpre _ (hend δ (abs_of_pos hδ)) a
  have hδne : ((-δ : ℝ) : ℂ) ≠ ((δ : ℝ) : ℂ) := fun h => by
    have := ofReal_injective h; linarith
  have hab : a < b := lt_of_le_of_ne hb'.1 fun h => hδne (by rw [← ha, ← hb, h])
  have hb2 : b < a + 2 * π := hb'.2
  have ha2 : u (a + 2 * π) = ((-δ : ℝ) : ℂ) := by
    rw [← ha]
    refine huper _ _ ?_
    have h := hEper a 1
    rwa [Int.cast_one, one_mul] at h
  -- no other parameter of an end in between
  have hne1 : ∀ θ ∈ Ioo a b, u θ ≠ ((-δ : ℝ) : ℂ) ∧ u θ ≠ ((δ : ℝ) : ℂ) := by
    intro θ hθ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact exp_mul_I_ne (a := a) (b := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
        (huinj a θ (ha.trans h.symm))
    · exact exp_mul_I_ne (a := θ) (b := b) (by linarith [hθ.2]) (by linarith [hθ.1])
        (huinj θ b (h.trans hb.symm))
  have hne2 : ∀ θ ∈ Ioo b (a + 2 * π), u θ ≠ ((-δ : ℝ) : ℂ) ∧ u θ ≠ ((δ : ℝ) : ℂ) := by
    intro θ hθ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact exp_mul_I_ne (a := θ) (b := a + 2 * π) (by linarith [hθ.2]) (by linarith [hθ.1])
        (huinj θ _ (h.trans ha2.symm))
    · exact exp_mul_I_ne (a := b) (b := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
        (huinj b θ (hb.trans h.symm))
  set A : Set ℂ := {v | v.im = 0 ∧ |v.re| < δ} with hA
  set B : Set ℂ := {v | 0 < v.im ∧ ‖v‖ = δ} with hB
  have hAB : ∀ v ∈ frontier (halfBall δ), v ≠ ((-δ : ℝ) : ℂ) → v ≠ ((δ : ℝ) : ℂ) →
      v ∈ A ∨ v ∈ B := by
    intro v hv h1 h2
    obtain ⟨⟨hvi, hvn⟩, h⟩ := (mem_frontier_halfBall hδ v).1 hv
    rcases hvi.lt_or_eq with hvi' | hvi'
    · exact Or.inr ⟨hvi', h.resolve_left hvi'.ne'⟩
    · have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [← hvi'])
      have hn : ‖v‖ = |v.re| := by
        conv_lhs => rw [hvr]
        rw [Complex.norm_real, Real.norm_eq_abs]
      refine Or.inl ⟨hvi'.symm, lt_of_le_of_ne (hn ▸ hvn) fun e => ?_⟩
      rcases (abs_eq hδ.le).1 e with e | e
      · exact h2 (by rw [hvr, e])
      · exact h1 (by rw [hvr, e])
  have hside : ∀ c d : ℝ, (∀ θ ∈ Ioo c d, u θ ≠ ((-δ : ℝ) : ℂ) ∧ u θ ≠ ((δ : ℝ) : ℂ)) →
      MapsTo u (Ioo c d) A ∨ MapsTo u (Ioo c d) B := by
    intro c d h
    set h0 : ℂ → ℝ := fun v => δ - ‖v‖ - v.im with hh0
    have hh0c : Continuous h0 := by fun_prop
    have hA0 : ∀ v ∈ A, 0 < h0 v := by
      intro v hv
      have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hv.1])
      have hn : ‖v‖ = |v.re| := by
        conv_lhs => rw [hvr]
        rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [hh0, hn, hv.1, sub_zero]
      linarith [hv.2]
    have hB0 : ∀ v ∈ B, h0 v < 0 := by
      intro v hv
      simp only [hh0, hv.2, sub_self, zero_sub]
      linarith [hv.1]
    have hsub : u '' Ioo c d ⊆ {v | 0 < h0 v} ∪ {v | h0 v < 0} := by
      rintro _ ⟨θ, hθ, rfl⟩
      rcases hAB _ (hufr θ) (h θ hθ).1 (h θ hθ).2 with h1 | h1
      · exact Or.inl (hA0 _ h1)
      · exact Or.inr (hB0 _ h1)
    rcases (isPreconnected_Ioo.image u huc.continuousOn).subset_or_subset
      (isOpen_lt continuous_const hh0c) (isOpen_lt hh0c continuous_const)
      (disjoint_left.2 fun v (h1 : 0 < h0 v) (h2 : h0 v < 0) => lt_asymm h1 h2) hsub with h1 | h1
    · refine Or.inl fun θ hθ => ?_
      rcases hAB _ (hufr θ) (h θ hθ).1 (h θ hθ).2 with h2 | h2
      · exact h2
      · exact absurd (h1 (mem_image_of_mem u hθ)) (not_lt.2 (hB0 _ h2).le)
    · refine Or.inr fun θ hθ => ?_
      rcases hAB _ (hufr θ) (h θ hθ).1 (h θ hθ).2 with h2 | h2
      · exact absurd (h1 (mem_image_of_mem u hθ)) (not_lt.2 (hA0 _ h2).le)
      · exact h2
  -- one of the two arcs goes to the diameter and the other one to the semicircle
  have hcov : ∀ v ∈ frontier (halfBall δ), v ≠ ((-δ : ℝ) : ℂ) → v ≠ ((δ : ℝ) : ℂ) →
      v ∈ u '' Ioo a b ∨ v ∈ u '' Ioo b (a + 2 * π) := by
    intro v hv h1 h2
    obtain ⟨θ, hθ, e⟩ := hpre v hv a
    have hθa : θ ≠ a := fun h => h1 (by rw [← e, h, ha])
    have hθb : θ ≠ b := fun h => h2 (by rw [← e, h, hb])
    rcases lt_or_gt_of_ne hθb with h | h
    · exact Or.inl ⟨θ, ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθa), h⟩, e⟩
    · exact Or.inr ⟨θ, ⟨h, hθ.2⟩, e⟩
  have h0A : (0 : ℂ) ∈ A := ⟨zero_im, by simpa using hδ⟩
  have h0f : (0 : ℂ) ∈ frontier (halfBall δ) :=
    (mem_frontier_halfBall hδ _).2 ⟨⟨by simp, by simpa using hδ.le⟩, Or.inl zero_im⟩
  have hiB : (δ : ℂ) * I ∈ B := ⟨by simpa using hδ,
    by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]⟩
  have hif : (δ : ℂ) * I ∈ frontier (halfBall δ) :=
    (mem_frontier_halfBall hδ _).2 ⟨⟨hiB.1.le, hiB.2.le⟩, Or.inr hiB.2⟩
  have h0n1 : (0 : ℂ) ≠ ((-δ : ℝ) : ℂ) := fun h => by
    have := ofReal_injective (ofReal_zero.trans h); linarith
  have h0n2 : (0 : ℂ) ≠ ((δ : ℝ) : ℂ) := fun h => by
    have := ofReal_injective (ofReal_zero.trans h); linarith
  have hin1 : (δ : ℂ) * I ≠ ((-δ : ℝ) : ℂ) := fun h => by
    have h1 := congrArg Complex.im h
    simp at h1
    exact hδ.ne' h1
  have hin2 : (δ : ℂ) * I ≠ ((δ : ℝ) : ℂ) := fun h => by
    have h1 := congrArg Complex.im h
    simp at h1
    exact hδ.ne' h1
  have hdisj : ∀ v, v ∈ A → v ∈ B → False := fun v h1 h2 => h2.1.ne' h1.1
  have hcases : (MapsTo u (Ioo a b) A ∧ MapsTo u (Ioo b (a + 2 * π)) B) ∨
      (MapsTo u (Ioo a b) B ∧ MapsTo u (Ioo b (a + 2 * π)) A) := by
    rcases hside a b hne1 with h1 | h1 <;> rcases hside b (a + 2 * π) hne2 with h2 | h2
    · rcases hcov _ hif hin1 hin2 with ⟨θ, hθ, e⟩ | ⟨θ, hθ, e⟩
      · exact (hdisj _ (e ▸ h1 hθ) hiB).elim
      · exact (hdisj _ (e ▸ h2 hθ) hiB).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · rcases hcov _ h0f h0n1 h0n2 with ⟨θ, hθ, e⟩ | ⟨θ, hθ, e⟩
      · exact (hdisj _ h0A (e ▸ h1 hθ)).elim
      · exact (hdisj _ h0A (e ▸ h2 hθ)).elim
  -- on a closed arc going to the diameter `u` is real and strictly monotone
  have hreal : ∀ c d : ℝ, c < d → d - c < 2 * π → MapsTo u (Ioo c d) A → (u c).im = 0 →
      (u d).im = 0 → (∀ θ ∈ Icc c d, u θ = ((u θ).re : ℂ)) ∧ InjOn (fun θ => (u θ).re) (Icc c d) := by
    intro c d hcd hlen hm hc hd
    have him : ∀ θ ∈ Icc c d, u θ = ((u θ).re : ℂ) := by
      intro θ hθ
      have : (u θ).im = 0 := by
        rcases hθ.1.eq_or_lt with h | h
        · rw [← h]; exact hc
        rcases hθ.2.eq_or_lt with h' | h'
        · rw [h']; exact hd
        exact (hm ⟨h, h'⟩).1
      exact Complex.ext (by simp) (by simp [this])
    refine ⟨him, fun x hx y hy (h : (u x).re = (u y).re) => ?_⟩
    have h1 : u x = u y := by rw [him x hx, him y hy, h]
    obtain ⟨n, hn⟩ := exp_mul_I_eq_iff.1 (huinj x y h1)
    have h2 : |x - y| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h3 : n = 0 := by
      rw [show x - y = n * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at h2
      have h4 : |(n : ℝ)| < 1 := by
        by_contra h5
        exact absurd h2 (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 h5)))
      have h5 : |n| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 h5
    rw [hn, h3, Int.cast_zero, zero_mul, add_zero]
  -- monotonicity of charts from monotonicity on the closed arc
  have hchart : ∀ c d : ℝ, c < d → MapsTo u (Ioo c d) A →
      (∀ n : ℤ, u (c + n * (2 * π)) ∉ A) → (∀ n : ℤ, u (d + n * (2 * π)) ∉ A) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → StrictMonoOn (fun θ => σ * (u θ).re) (Icc c d) →
      ∀ J : Set ℝ, J.OrdConnected → ∀ θ τ : ℝ → ℝ, ContinuousOn θ J → StrictMonoOn θ J →
        (∀ x ∈ J, |τ x| < δ) → (∀ x ∈ J, g (E (θ x)) = F (τ x)) →
        StrictMonoOn (fun x => σ * τ x) J := by
    intro c d hcd hm hcA hdA σ hσ hmono J hJ θ τ hθc hθm hτ hgτ x hx y hy hxy
    have huτ : ∀ z ∈ J, u (θ z) = (τ z : ℂ) := fun z hz => by
      simp only [hu, hgτ z hz, F.symm_apply_apply]
    have hAz : ∀ z ∈ J, u (θ z) ∈ A := fun z hz => by
      rw [huτ z hz]; exact ⟨ofReal_im _, by rw [ofReal_re]; exact hτ z hz⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ x - n * (2 * π) ∈ Ioo c d := by
      obtain ⟨v, hv, e⟩ : ∃ v ∈ Ico c (c + 2 * π), E v = E (θ x) := by
        refine ⟨toIcoMod Real.two_pi_pos c (θ x), toIcoMod_mem_Ico _ _ _, ?_⟩
        refine exp_mul_I_eq_iff.2 ⟨-toIcoDiv Real.two_pi_pos c (θ x), ?_⟩
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring
      obtain ⟨n, hn⟩ := exp_mul_I_eq_iff.1 e.symm
      refine ⟨n, ?_⟩
      have hv' : θ x - n * (2 * π) = v := by linarith
      rw [hv']
      have hvA : u v ∈ A := huper _ _ e ▸ hAz x hx
      have hvc : v ≠ c := fun h => hcA 0 (by rw [Int.cast_zero, zero_mul, add_zero, ← h]; exact hvA)
      refine ⟨lt_of_le_of_ne hv.1 (Ne.symm hvc), ?_⟩
      by_contra hvd
      rw [not_lt] at hvd
      rcases hvd.eq_or_lt with h | h
      · exact hdA 0 (by rw [Int.cast_zero, zero_mul, add_zero, h]; exact hvA)
      · -- a parameter beyond `d` but below `c + 2π` is not on the diameter side
        have hw : ∀ w ∈ Ioo d (c + 2 * π), u w ∉ A := by
          intro w hw hwA
          have hm1 := hwA
          have hwfr : (u w).im = 0 := hm1.1
          -- the value `u w` is taken on the closed arc as well
          have hsurj : (u w).re ∈ (fun θ => (u θ).re) '' Ioo c d := by
            have hcont : ContinuousOn (fun θ => (u θ).re) (Icc c d) :=
              (continuous_re.comp huc).continuousOn
            have hcim : (u c).im = 0 := by
              have h1 : u c ∈ closure A := by
                have h2 : c ∈ closure (Ioo c d) := by
                  rw [closure_Ioo hcd.ne]; exact left_mem_Icc.2 hcd.le
                exact map_mem_closure huc h2 hm
              exact closure_minimal (t := {v : ℂ | v.im = 0}) (fun v hv => hv.1)
                (isClosed_eq continuous_im continuous_const) h1
            have hdim : (u d).im = 0 := by
              have h1 : u d ∈ closure A := by
                have h2 : d ∈ closure (Ioo c d) := by
                  rw [closure_Ioo hcd.ne]; exact right_mem_Icc.2 hcd.le
                exact map_mem_closure huc h2 hm
              exact closure_minimal (t := {v : ℂ | v.im = 0}) (fun v hv => hv.1)
                (isClosed_eq continuous_im continuous_const) h1
            have hendre : ∀ e : ℝ, (u e).im = 0 → u e ∉ A → |(u e).re| = δ := by
              intro e he heA
              have h1 := (mem_frontier_halfBall hδ _).1 (hufr e)
              have h2 : ‖u e‖ = |(u e).re| := by
                have h3 : u e = ((u e).re : ℂ) := Complex.ext (by simp) (by simp [he])
                conv_lhs => rw [h3]
                rw [Complex.norm_real, Real.norm_eq_abs]
              refine le_antisymm (h2 ▸ h1.1.2) (not_lt.1 fun h3 => heA ⟨he, h3⟩)
            have hcδ := hendre c hcim (by simpa using hcA 0)
            have hdδ := hendre d hdim (by simpa using hdA 0)
            have hcdne : (u c).re ≠ (u d).re := by
              intro h
              have h1 := hmono (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
              simp only [h] at h1
              exact lt_irrefl _ h1
            have hwre := abs_lt.1 hwA.2
            have hmem : (u w).re ∈ uIoo ((u c).re) ((u d).re) := by
              rcases (abs_eq hδ.le).1 hcδ with h1 | h1 <;>
                rcases (abs_eq hδ.le).1 hdδ with h2 | h2
              · exact absurd (h1.trans h2.symm) hcdne
              · rw [h1, h2, uIoo_of_ge (by linarith)]; exact hwre
              · rw [h1, h2, uIoo_of_le (by linarith)]; exact hwre
              · exact absurd (h1.trans h2.symm) hcdne
            have hfc : ContinuousOn (fun θ => (u θ).re) (Icc c d) := by assumption
            rcases le_total (u c).re (u d).re with h | h
            · rw [uIoo_of_le h] at hmem
              exact intermediate_value_Ioo hcd.le hfc hmem
            · rw [uIoo_of_ge h] at hmem
              exact intermediate_value_Ioo' hcd.le hfc hmem
          obtain ⟨t, ht, e2⟩ := hsurj
          have htw : u t = u w := by
            refine Complex.ext e2 ?_
            rw [(hm ht).1, hwfr]
          obtain ⟨k, hk⟩ := exp_mul_I_eq_iff.1 (huinj t w htw)
          have h1 : 0 < w - t := by linarith [ht.2, hw.1]
          have h2 : w - t < 2 * π := by linarith [ht.1, hw.2]
          exact exp_mul_I_ne h1 h2 (huinj t w htw)
        exact hw v ⟨h, hv.2⟩ hvA
    -- the whole image of `J` stays in one translate of the arc
    have hstay : ∀ z ∈ J, θ z - n * (2 * π) ∈ Ioo c d := by
      intro z hz
      have hpc : IsPreconnected ((fun t => θ t - n * (2 * π)) '' J) :=
        hJ.isPreconnected.image _ (hθc.sub continuousOn_const)
      have hoc := hpc.ordConnected
      have hx' : θ x - n * (2 * π) ∈ (fun t => θ t - n * (2 * π)) '' J := ⟨x, hx, rfl⟩
      have hz' : θ z - n * (2 * π) ∈ (fun t => θ t - n * (2 * π)) '' J := ⟨z, hz, rfl⟩
      have hnot : ∀ e : ℝ, (∀ k : ℤ, u (e + k * (2 * π)) ∉ A) →
          e ∉ (fun t => θ t - n * (2 * π)) '' J := by
        rintro e he ⟨t, ht, h⟩
        have h' : θ t - n * (2 * π) = e := h
        exact he n (by rw [← h', sub_add_cancel]; exact hAz t ht)
      refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
      · exact hnot c hcA (hoc.out hz' hx' ⟨h, hn.1.le⟩)
      · exact hnot d hdA (hoc.out hx' hz' ⟨hn.2.le, h⟩)
    have h1 := hstay x hx
    have h2 := hstay y hy
    have h3 := hmono (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2)
      (sub_lt_sub_right (hθm hx hy hxy) _)
    have h4 : ∀ z ∈ J, (u (θ z - n * (2 * π))).re = τ z := fun z hz => by
      have h5 : E (θ z - n * (2 * π)) = E (θ z) := by
        have h6 := hEper (θ z - n * (2 * π)) n
        rwa [sub_add_cancel, eq_comm] at h6
      rw [huper _ _ h5, huτ z hz, ofReal_re]
    simp only [h4 x hx, h4 y hy] at h3
    exact h3
  -- the ends of the diameter are not on the diameter side
  have hAδ : ∀ x : ℝ, |x| = δ → (x : ℂ) ∉ A := fun x hx h => by
    have h1 := h.2
    rw [ofReal_re, hx] at h1
    exact lt_irrefl _ h1
  have hper : ∀ e : ℝ, ∀ n : ℤ, u (e + n * (2 * π)) = u e := fun e n => huper _ _ (hEper e n)
  have haA : ∀ n : ℤ, u (a + n * (2 * π)) ∉ A := fun n => by
    rw [hper, ha]; exact hAδ _ (by rw [abs_neg, abs_of_pos hδ])
  have hbA : ∀ n : ℤ, u (b + n * (2 * π)) ∉ A := fun n => by
    rw [hper, hb]; exact hAδ _ (abs_of_pos hδ)
  have ha2A : ∀ n : ℤ, u (a + 2 * π + n * (2 * π)) ∉ A := fun n => by
    rw [hper, ha2]; exact hAδ _ (by rw [abs_neg, abs_of_pos hδ])
  -- the winding number from a logarithm on a long interval
  have hwind : ∀ w : ℂ, w ∉ F '' frontier (halfBall δ) → ∃ Ψ : ℝ → ℂ,
      ContinuousOn Ψ (Icc (-20) 20) ∧ (∀ θ ∈ Icc (-20 : ℝ) 20, exp (Ψ θ) = g (E θ) - w) ∧
      (windNum (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) w : ℂ) * (2 * π * I) =
        Ψ (a + 2 * π) - Ψ a ∧ a ∈ Icc (-20 : ℝ) 20 ∧ a + 2 * π ∈ Icc (-20 : ℝ) 20 := by
    intro w hw
    have hgw : ∀ θ, g (E θ) ≠ w := fun θ h => hw (h ▸ hgs ▸ mem_image_of_mem g (hEs θ))
    have hγc : Continuous fun t : ℝ => g (E (40 * t - 20)) :=
      hgc.comp_continuous (hEc.comp (by fun_prop)) fun t => sphere_subset_closedBall (hEs _)
    obtain ⟨L, hLc, hL⟩ := exists_lift (w := w) hγc.continuousOn fun t _ => hgw _
    set Ψ : ℝ → ℂ := fun θ => L ((θ + 20) / 40) with hΨ
    have hmap : MapsTo (fun θ : ℝ => (θ + 20) / 40) (Icc (-20) 20) (Icc (0 : ℝ) 1) :=
      fun θ hθ => ⟨div_nonneg (by linarith [hθ.1]) (by norm_num),
        (div_le_one (by norm_num)).2 (by linarith [hθ.2])⟩
    have hΨc : ContinuousOn Ψ (Icc (-20) 20) := hLc.comp (by fun_prop) hmap
    have hΨe : ∀ θ ∈ Icc (-20 : ℝ) 20, exp (Ψ θ) = g (E θ) - w := by
      intro θ hθ
      have h := hL _ (hmap hθ)
      rw [show 40 * ((θ + 20) / 40) - 20 = θ by ring] at h
      exact h
    have haI : a ∈ Icc (-π) (3 * π) := ⟨by linarith [haI0.1], by linarith [haI0.2]⟩
    have hπ4 := Real.pi_lt_four
    refine ⟨Ψ, hΨc, hΨe, ?_, ⟨by linarith [haI.1], by linarith [haI.2]⟩,
      ⟨by linarith [haI.1], by linarith [haI.2]⟩⟩
    have hγ1 : ContinuousOn (fun t : ℝ => g (circleMap 0 1 (2 * π * t))) (Icc 0 1) :=
      (hgc.comp_continuous (by fun_prop) fun t => by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero]; norm_num).continuousOn
    have hcm : ∀ t : ℝ, circleMap 0 1 (2 * π * t) = E (2 * π * t) := fun t => by
      rw [circleMap_zero, ofReal_one, one_mul]
    have h2π : ∀ t ∈ Icc (0 : ℝ) 1, 2 * π * t ∈ Icc (-20 : ℝ) 20 := fun t ht => by
      have h1 : 2 * π * t ≤ 2 * π * 1 := mul_le_mul_of_nonneg_left ht.2 Real.two_pi_pos.le
      have h2 : 0 ≤ 2 * π * t := mul_nonneg Real.two_pi_pos.le ht.1
      exact ⟨by linarith, by linarith⟩
    have hspec := windNum_spec (γ := fun t : ℝ => g (circleMap 0 1 (2 * π * t))) (w := w) hγ1
      (fun t _ => by rw [hcm]; exact hgw _)
      (by
        rw [hcm, hcm]
        simp only [mul_zero, mul_one]
        have h := hEper 0 1
        rw [Int.cast_one, one_mul, zero_add] at h
        rw [h])
      (L := fun t => Ψ (2 * π * t)) (hΨc.comp (by fun_prop) h2π)
      (fun t ht => by rw [hΨe _ (h2π t ht), hcm])
    rw [mul_one, mul_zero] at hspec
    rw [← hspec]
    -- the increment over a period does not depend on the starting point
    set S : Set ℝ := Icc (-π) (3 * π) with hS
    have hS20 : ∀ θ ∈ S, θ ∈ Icc (-20 : ℝ) 20 ∧ θ + 2 * π ∈ Icc (-20 : ℝ) 20 := fun θ hθ =>
      ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    have hconst : ∀ s t : ℝ, s ∈ S → t ∈ S → s ≤ t →
        Ψ (t + 2 * π) - Ψ t = Ψ (s + 2 * π) - Ψ s := by
      intro s t hs ht hst
      have hsub : Icc s t ⊆ S := Icc_subset_Icc hs.1 ht.2
      have h := sub_eq_of_exp_eq (γ := fun θ : ℝ => (θ : ℂ)) (F := fun θ => Ψ (θ + 2 * π))
        (φ := fun z => g (E z.re) - w) (ℓ := fun z => Ψ z.re)
        (A := {z : ℂ | z.re ∈ Icc s t}) hst continuous_ofReal.continuousOn
        (hΨc.comp (by fun_prop) fun θ hθ => (hS20 θ (hsub hθ)).2)
        (hΨc.comp continuous_re.continuousOn fun z hz => (hS20 _ (hsub hz)).1)
        (fun θ hθ => by simpa using hθ)
        (fun θ hθ => by
          rw [hΨe _ (hS20 θ (hsub hθ)).2, ofReal_re]
          have h := hEper θ 1
          rw [Int.cast_one, one_mul] at h
          rw [h])
        (fun z hz => hΨe _ (hS20 _ (hsub hz)).1)
      simp only [ofReal_re] at h
      linear_combination h
    have h0S : (0 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
    have h := (show Ψ (a + 2 * π) - Ψ a = Ψ (0 + 2 * π) - Ψ 0 by
      rcases le_total (0 : ℝ) a with h | h
      · exact hconst 0 a h0S haI h
      · exact (hconst a 0 haI h0S h).symm)
    rw [zero_add] at h
    exact h.symm
  -- the increments along the two closed arcs
  have hseg : ∀ w : ℂ, ∀ Ψ M : ℝ → ℂ, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (-20) 20 →
      ContinuousOn Ψ (Icc (-20) 20) → (∀ θ ∈ Icc (-20 : ℝ) 20, exp (Ψ θ) = g (E θ) - w) →
      ContinuousOn M (Icc (-δ) δ) → (∀ x ∈ Icc (-δ) δ, exp (M x) = F (x : ℂ) - w) →
      (∀ θ ∈ Icc c d, u θ = ((u θ).re : ℂ)) → Ψ d - Ψ c = M (u d).re - M (u c).re := by
    intro w Ψ M c d hcd h20 hΨc hΨe hMc hMe hre
    have hmem : ∀ θ ∈ Icc c d, (u θ).im = 0 ∧ (u θ).re ∈ Icc (-δ) δ := by
      intro θ hθ
      refine ⟨by rw [hre θ hθ, ofReal_im], ?_⟩
      have h1 := ((mem_frontier_halfBall hδ _).1 (hufr θ)).1.2
      rw [hre θ hθ, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
      exact h1
    exact sub_eq_of_exp_eq (γ := u) (F := Ψ) (φ := fun z => F z - w) (ℓ := fun z => M z.re)
      (A := {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-δ) δ}) hcd huc.continuousOn (hΨc.mono h20)
      (hMc.comp continuous_re.continuousOn fun z hz => hz.2) hmem
      (fun θ hθ => by rw [hΨe θ (h20 hθ), hFu])
      (fun z hz => by
        have h1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
        rw [hMe _ hz.2, ← h1])
  have harc : ∀ w : ℂ, ∀ Ψ N : ℝ → ℂ, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (-20) 20 →
      ContinuousOn Ψ (Icc (-20) 20) → (∀ θ ∈ Icc (-20 : ℝ) 20, exp (Ψ θ) = g (E θ) - w) →
      ContinuousOn N (Icc 0 π) → (∀ ψ ∈ Icc (0 : ℝ) π, exp (N ψ) = F (δ * exp (ψ * I)) - w) →
      (∀ θ ∈ Icc c d, 0 ≤ (u θ).im ∧ ‖u θ‖ = δ) → Ψ d - Ψ c = N (arg (u d)) - N (arg (u c)) := by
    intro w Ψ N c d hcd h20 hΨc hΨe hNc hNe hm
    have harg : ∀ z : ℂ, 0 ≤ z.im → arg z ∈ Icc 0 π := fun z hz =>
      ⟨arg_nonneg_iff.2 hz, arg_le_pi z⟩
    exact sub_eq_of_exp_eq (γ := u) (F := Ψ) (φ := fun z => F z - w) (ℓ := fun z => N (arg z))
      (A := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ = δ}) hcd huc.continuousOn (hΨc.mono h20)
      (hNc.comp (continuousOn_arg_upper.mono fun z hz =>
        ⟨hz.1, norm_ne_zero_iff.1 (by rw [hz.2]; exact hδ.ne')⟩) fun z hz => harg z hz.1) hm
      (fun θ hθ => by rw [hΨe θ (h20 hθ), hFu])
      (fun z hz => by
        have h1 := norm_mul_exp_arg_mul_I z
        rw [hz.2] at h1
        rw [hNe _ (harg z hz.1), h1])
  have hclosed : ∀ c d : ℝ, c < d → MapsTo u (Ioo c d) B → ∀ θ ∈ Icc c d,
      0 ≤ (u θ).im ∧ ‖u θ‖ = δ := by
    intro c d hcd hm θ hθ
    have h1 : u θ ∈ closure B := by
      have h2 : θ ∈ closure (Ioo c d) := by rwa [closure_Ioo hcd.ne]
      exact map_mem_closure huc h2 hm
    exact closure_minimal (t := {v : ℂ | 0 ≤ v.im ∧ ‖v‖ = δ}) (fun v hv => ⟨le_of_lt hv.1, hv.2⟩)
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_eq continuous_norm continuous_const)) h1
  have hargδ : arg ((δ : ℝ) : ℂ) = 0 := arg_ofReal_of_nonneg hδ.le
  have hargm : arg ((-δ : ℝ) : ℂ) = π := arg_ofReal_of_neg (by linarith)
  have hbI : b - a < 2 * π := by linarith
  have haI' : a + 2 * π - b < 2 * π := by linarith
  have hδim : ∀ x : ℝ, ((x : ℂ)).im = 0 := ofReal_im
  have ha0 : (u a).re = -δ := by rw [ha, ofReal_re]
  have hb0 : (u b).re = δ := by rw [hb, ofReal_re]
  have ha20 : (u (a + 2 * π)).re = -δ := by rw [ha2, ofReal_re]
  have haim : (u a).im = 0 := by rw [ha, ofReal_im]
  have hbim : (u b).im = 0 := by rw [hb, ofReal_im]
  have ha2im : (u (a + 2 * π)).im = 0 := by rw [ha2, ofReal_im]
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hre, hinj⟩ := hreal a b hab hbI h1 haim hbim
    have hmono : StrictMonoOn (fun θ => (u θ).re) (Icc a b) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc hab.le (by simp only [ha0, hb0]; linarith)
        (continuous_re.comp huc).continuousOn hinj
    refine ⟨1, Or.inl rfl, ?_, fun w hw M N hMc hMe hNc hNe => ?_⟩
    · exact hchart a b hab h1 haA hbA 1 (Or.inl rfl) (by simpa only [one_mul] using hmono)
    · obtain ⟨Ψ, hΨc, hΨe, hΨw, haS, ha2S⟩ := hwind w hw
      have s1 : Icc a b ⊆ Icc (-20 : ℝ) 20 := Icc_subset_Icc haS.1 (hb2.le.trans ha2S.2)
      have s2 : Icc b (a + 2 * π) ⊆ Icc (-20 : ℝ) 20 :=
        Icc_subset_Icc (haS.1.trans hab.le) ha2S.2
      have e1 := hseg w Ψ M a b hab.le s1 hΨc hΨe hMc hMe hre
      have e2 := harc w Ψ N b _ hb2.le s2 hΨc hΨe hNc hNe (hclosed b _ hb2 h2)
      rw [ha0, hb0] at e1
      rw [ha2, hb, hargδ, hargm] at e2
      rw [hΨw, ofReal_one, one_mul]
      linear_combination e1 + e2
  · obtain ⟨hre, hinj⟩ := hreal b (a + 2 * π) hb2 haI' h2 hbim ha2im
    have hmono : StrictMonoOn (fun θ => -(u θ).re) (Icc b (a + 2 * π)) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc hb2.le (by simp only [ha20, hb0]; linarith)
        (continuous_re.comp huc).neg.continuousOn
        (fun x hx y hy h => hinj hx hy (neg_injective h))
    refine ⟨-1, Or.inr rfl, ?_, fun w hw M N hMc hMe hNc hNe => ?_⟩
    · exact hchart b _ hb2 h2 hbA ha2A (-1) (Or.inr rfl) (by simpa only [neg_one_mul] using hmono)
    · obtain ⟨Ψ, hΨc, hΨe, hΨw, haS, ha2S⟩ := hwind w hw
      have s1 : Icc a b ⊆ Icc (-20 : ℝ) 20 := Icc_subset_Icc haS.1 (hb2.le.trans ha2S.2)
      have s2 : Icc b (a + 2 * π) ⊆ Icc (-20 : ℝ) 20 :=
        Icc_subset_Icc (haS.1.trans hab.le) ha2S.2
      have e1 := harc w Ψ N a b hab.le s1 hΨc hΨe hNc hNe (hclosed a b hab h1)
      have e2 := hseg w Ψ M b _ hb2.le s2 hΨc hΨe hMc hMe hre
      rw [ha, hb, hargδ, hargm] at e1
      rw [ha20, hb0] at e2
      rw [hΨw, ofReal_neg, ofReal_one, neg_one_mul]
      linear_combination e1 + e2

end IGBlueprint.Lib.N27_5
