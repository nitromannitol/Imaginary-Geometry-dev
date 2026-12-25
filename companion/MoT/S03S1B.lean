import MoT.S03S1A

/-!
# Item 1.1, the square map on the half disk (text §3: "The use of accesses resolves a literal ambiguity")

`z ↦ z²` maps the upper half `H` of the unit disk onto the disk slit along `[0,1)`. The boundary points `1/2` and
`-1/2` of `H` go to two different accesses over the same boundary point `1/4`.
`core` is item 1.1 with the two windows written out; this file does not import `Item11`, so `Item11` can import it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S03S1

set_option quotPrecheck false in
/-- The upper half of the unit disk (`halfDisk` of `Item11`). -/
local notation "H₀" => win {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
set_option quotPrecheck false in
/-- The slit disk (`slitDisk` of `Item11`). -/
local notation "D₀" => win {z : ℂ | ‖z‖ < 1 ∧ ¬ (0 ≤ z.re ∧ z.im = 0)}

theorem points_half : points H₀ = {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)).interior_eq

theorem points_slit : points D₀ = {z : ℂ | ‖z‖ < 1 ∧ ¬ (0 ≤ z.re ∧ z.im = 0)} :=
  ((isOpen_lt continuous_norm continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)).isOpen_compl).interior_eq

theorem sq_re (z : ℂ) : (z ^ 2).re = z.re * z.re - z.im * z.im := by rw [pow_two, Complex.mul_re]
theorem sq_im (z : ℂ) : (z ^ 2).im = z.re * z.im + z.im * z.re := by rw [pow_two, Complex.mul_im]

theorem sq_conf : ConfOnto (fun z => z ^ 2) H₀ D₀ := by
  refine ⟨(differentiable_pow 2).differentiableOn, ?_, ?_, ?_⟩
  · rw [points_half, points_slit]
    rintro z ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show ‖z ^ 2‖ < 1
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) h1 two_ne_zero
    · rintro ⟨h3, h4⟩
      have h3 : 0 ≤ (z ^ 2).re := h3
      have h4 : (z ^ 2).im = 0 := h4
      rw [sq_re] at h3
      rw [sq_im] at h4
      have h5 : z.re = 0 := by
        have : z.re * z.im = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right h2.ne'
      rw [h5] at h3
      nlinarith
  · rw [points_half]
    rintro z ⟨-, hz⟩ w ⟨-, hw⟩ h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show z ^ 2 = w ^ 2 from h) with h | h
    · exact h
    · rw [h, Complex.neg_im] at hz
      linarith
  · rw [points_half, points_slit]
    rintro w ⟨h1, h2⟩
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
    have hs : ‖s‖ < 1 := by
      rw [norm_pow] at h1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 h1
    have him : s.im ≠ 0 := fun h => h2 (by rw [sq_re, sq_im, h]; constructor <;> nlinarith [mul_self_nonneg s.re])
    rcases lt_or_gt_of_ne him with h | h
    · exact ⟨-s, ⟨by rwa [norm_neg], by rw [Complex.neg_im]; linarith⟩, neg_sq s⟩
    · exact ⟨s, ⟨hs, h⟩, rfl⟩

/-- A real point of modulus at most `1/2` is a boundary point of the half disk. -/
theorem mem_closure_half {x : ℝ} (hx : |x| ≤ 1 / 2) : (x : ℂ) ∈ closure (points H₀) := by
  rw [points_half]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hm : 0 < min (ε / 2) (1 / 4) := by positivity
  have hI : ‖((min (ε / 2) (1 / 4) : ℝ) : ℂ) * Complex.I‖ = min (ε / 2) (1 / 4) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
  refine ⟨x + ((min (ε / 2) (1 / 4) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [hI, Complex.norm_real, Real.norm_eq_abs]
    linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
  · simpa using hm
  · rw [dist_self_add_right, hI]
    linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]

theorem isMark_half {x : ℝ} (hx : |x| ≤ 1 / 2) : IsMark H₀ (bdryMark H₀ x) :=
  isMark_bdry (mem_closure_half hx) (by rw [points_half]; rintro ⟨-, h⟩; simp at h)

/-- The two accesses over `1/4`. -/
theorem two_accesses : ∃ F G : Filter ℂ, F ≠ G ∧ IsMark D₀ F ∧ IsMark D₀ G ∧
    F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
    F.comap (fun z => z ^ 2) ⊓ 𝓟 (points H₀) = bdryMark H₀ (1 / 2) ∧
    G.comap (fun z => z ^ 2) ⊓ 𝓟 (points H₀) = bdryMark H₀ (-1 / 2) := by
  have e1 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have e2 : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by norm_num
  have a1 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
  have a2 : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_le]; norm_num
  have m1 := isMark_half a1
  have m2 := isMark_half a2
  rw [e1] at m1
  rw [e2] at m2
  have c1 := comap_map sq_conf (F := bdryMark H₀ (1 / 2)) inf_le_right
  have c2 := comap_map sq_conf (F := bdryMark H₀ (-1 / 2)) inf_le_right
  have lim : ∀ x : ℂ, x ^ 2 = 1 / 4 → (bdryMark H₀ x).map (fun z => z ^ 2) ≤ 𝓝 (1 / 4) := fun x hx => by
    have : Tendsto (fun z : ℂ => z ^ 2) (𝓝 x) (𝓝 (x ^ 2)) := (continuous_pow 2).tendsto x
    rw [hx] at this
    exact this.mono_left inf_le_left
  refine ⟨_, _, fun h => ?_, IsMark.map sq_conf m1, IsMark.map sq_conf m2, lim _ (by norm_num),
    lim _ (by norm_num), c1, c2⟩
  rw [h, c2] at c1
  have hne : (bdryMark H₀ (1 / 2)).NeBot := by
    have := mem_closure_iff_clusterPt.1 (mem_closure_half a1)
    rw [e1] at this
    exact this
  have h2 : (1 / 2 : ℂ) = -1 / 2 :=
    tendsto_nhds_unique (f := id) (l := bdryMark H₀ (1 / 2)) inf_le_left (c1 ▸ inf_le_left)
  norm_num at h2

/-- **DMS 1.1**, with the two windows of `Item11` written out; true for every real `γ`. -/
theorem core (γ : ℝ) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U,
      chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom →
      (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) H₀ D₀ ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark D₀ F ∧ IsMark D₀ G ∧
      F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points H₀) = bdryMark H₀ (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points H₀) = bdryMark H₀ (-1 / 2) :=
  ⟨fun _ _ _ _ _ hf hg h => chg_comp γ hf hg h, sameSrf_equivalence γ,
    fun _ _ _ _ hS hψ => pull_valid γ hS hψ, sq_conf, two_accesses⟩

end MoT.S03S1
