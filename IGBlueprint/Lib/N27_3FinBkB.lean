import IGBlueprint.Lib.N27_3FinBk

/-!
# Node 27.3: the corridor chart, conclusion

`two_bank`: the disk map precomposed with the Möbius map of the parameters `Pm s q₀ q₁` is a
conformal bijection of the half-plane onto `Ω`, flat at `0` and at `s` over the two bank charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_1Fin

theorem FlatAt_tendsto_H {f : ℂ → ℂ} {x r : ℝ} (hf : FlatAt f x r) (hr : 0 < r) :
    Tendsto f (𝓝[H] (x : ℂ)) (𝓝[H] (f x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨hf.tendsto hr, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)]
    with z h1 h2 using hf.up z h2 h1

theorem E_turn (z : ℂ) (n : ℤ) : E (((1 : ℝ) : ℂ) * z + ((n * (2 * π) : ℝ) : ℂ)) = E z := by
  rw [Complex.ofReal_one, one_mul, E_add]
  have := E_int n
  push_cast
  rw [this, mul_one]

/-- Different points give different prime ends. -/
theorem angles_ne {Ω : Set ℂ} {F φ σ₀ σ₁ : ℂ → ℂ} {x₀ r₀ x₁ r₁ : ℝ} {p₀ p₁ : ℂ} (h : DiskMap Ω F φ)
    (h₀ : BkChart Ω σ₀ x₀ r₀ p₀) (h₁ : BkChart Ω σ₁ x₁ r₁ p₁) (hd : p₀ ≠ p₁) {ρ₀ ρ₁ : ℝ}
    {Λ₀ Λ₁ : ℂ → ℂ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (hρr₀ : ρ₀ ≤ r₀) (hρr₁ : ρ₁ ≤ r₁)
    (hΛ₀ : FlatAt Λ₀ x₀ ρ₀) (hΛ₁ : FlatAt Λ₁ x₁ ρ₁)
    (hE₀ : ∀ z ∈ H ∩ ball (x₀ : ℂ) ρ₀, E (Λ₀ z) = φ (σ₀ z))
    (hE₁ : ∀ z ∈ H ∩ ball (x₁ : ℂ) ρ₁, E (Λ₁ z) = φ (σ₁ z)) :
    ∀ n : ℤ, (Λ₁ x₁).re + n * (2 * π) ≠ (Λ₀ x₀).re := by
  intro n hn
  have hf₁ := hΛ₁.affine one_pos (n * (2 * π))
  set f₁ : ℂ → ℂ := fun z => ((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ) with hf₁d
  have hEf : ∀ z, E (f₁ z) = E (Λ₁ z) := fun z => E_turn _ n
  have hv : f₁ x₁ = Λ₀ x₀ := by
    rw [hΛ₀.value hρ₀, ← hn]
    show ((1 : ℝ) : ℂ) * Λ₁ x₁ + ((n * (2 * π) : ℝ) : ℂ) = _
    rw [hΛ₁.value hρ₁]; push_cast; simp
  obtain ⟨a₀, ha₀, κ₀, hκ₀, hm₀, hi₀, hx₀⟩ := hΛ₀.inverse hρ₀
  obtain ⟨a₁, ha₁, κ₁, hκ₁, hm₁, hi₁, hx₁⟩ := hf₁.inverse hρ₁
  rw [hv] at hκ₁ hm₁ hi₁ hx₁
  set θ := (Λ₀ x₀).re with hθ
  have hθv : Λ₀ x₀ = (θ : ℂ) := hΛ₀.value hρ₀
  rw [hθv] at hx₀ hx₁
  have t₀ := FlatAt_tendsto_H hκ₀ ha₀
  have t₁ := FlatAt_tendsto_H hκ₁ ha₁
  rw [hx₀] at t₀
  rw [hx₁] at t₁
  refine hd (tendsto_nhds_unique (h₀.lim.comp t₀) ((h₁.lim.comp t₁).congr' ?_))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (θ : ℂ) ha₀),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (θ : ℂ) ha₁)] with u hu hu₀ hu₁
  have m₀ : κ₀ u ∈ H ∩ ball (x₀ : ℂ) ρ₀ := ⟨hκ₀.up u hu₀ hu, hm₀ hu₀⟩
  have m₁ : κ₁ u ∈ H ∩ ball (x₁ : ℂ) ρ₁ := ⟨hκ₁.up u hu₁ hu, hm₁ hu₁⟩
  refine h.injφ (h₁.up ⟨m₁.1, ball_subset_ball hρr₁ m₁.2⟩)
    (h₀.up ⟨m₀.1, ball_subset_ball hρr₀ m₀.2⟩) ?_
  show φ (σ₁ (κ₁ u)) = φ (σ₀ (κ₀ u))
  rw [← hE₀ _ m₀, ← hE₁ _ m₁, hi₀ u hu₀, ← hEf, hi₁ u hu₁]

/-- **The corridor chart.** -/
theorem two_bank {Ω : Set ℂ} {F φ σ₀ σ₁ : ℂ → ℂ} {x₀ r₀ x₁ r₁ : ℝ} {p₀ p₁ q₀ q₁ : ℂ}
    (h : DiskMap Ω F φ) (h₀ : BkChart Ω σ₀ x₀ r₀ p₀) (h₁ : BkChart Ω σ₁ x₁ r₁ p₁) (hd : p₀ ≠ p₁)
    (hq₀ : Tendsto (fun z => φ (σ₀ z)) (𝓝[H] (x₀ : ℂ)) (𝓝 q₀))
    (hq₁ : Tendsto (fun z => φ (σ₁ z)) (𝓝[H] (x₁ : ℂ)) (𝓝 q₁)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    DifferentiableOn ℂ (F ∘ Mb (Pm s q₀ q₁)) H ∧ BijOn (F ∘ Mb (Pm s q₀ q₁)) H Ω ∧
    ∃ (k₀ k₁ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧
      (FlatAt k₀ 0 δ ∧ k₀ 0 = x₀ ∧ MapsTo k₀ (ball 0 δ) (ball (x₀ : ℂ) r₀) ∧
        EqOn (F ∘ Mb (Pm s q₀ q₁)) (σ₀ ∘ k₀) (H ∩ ball 0 δ)) ∧
      (FlatAt k₁ s δ ∧ k₁ s = x₁ ∧ MapsTo k₁ (ball (s : ℂ) δ) (ball (x₁ : ℂ) r₁) ∧
        EqOn (F ∘ Mb (Pm s q₀ q₁)) (σ₁ ∘ k₁) (H ∩ ball (s : ℂ) δ)) := by
  obtain ⟨ρ₀, hρ₀, hρr₀, Λ₀, hΛ₀, hE₀⟩ := h₀.log_flat h
  obtain ⟨ρ₁, hρ₁, hρr₁, Λ₁, hΛ₁, hE₁⟩ := h₁.log_flat h
  have hdist := angles_ne h h₀ h₁ hd hρ₀ hρ₁ hρr₀ hρr₁ hΛ₀ hΛ₁ hE₀ hE₁
  have e₀ : q₀ = E ((Λ₀ x₀).re : ℂ) := tendsto_nhds_unique hq₀ (lim_of_flat hρ₀ hΛ₀ hE₀)
  have e₁ : q₁ = E ((Λ₁ x₁).re : ℂ) := tendsto_nhds_unique hq₁ (lim_of_flat hρ₁ hΛ₁ hE₁)
  obtain ⟨m, n₀, hm, hn₀, hg⟩ := gapA_spec hdist
  rw [← e₀, ← e₁] at hn₀ hg
  rw [← e₀] at hm
  have hpi := Real.pi_pos
  set g := gapA q₀ q₁ with hgd
  set t₀ := q₀.arg with ht₀
  -- the lift of the second angle
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t₀ + g - (if s = 1 then 0 else 2 * π) = (Λ₁ x₁).re + n * (2 * π) := by
    rcases hs with rfl | rfl
    · exact ⟨n₀, by rw [ite_eq_left rfl, hn₀]; ring⟩
    · refine ⟨n₀ - 1, ?_⟩
      rw [ite_eq_right (by norm_num), hn₀]; push_cast; ring
  set t₁ := t₀ + g - (if s = 1 then 0 else 2 * π) with ht₁
  set θp := t₀ + g / 2 + (if s = 1 then π else 0) with hθp
  obtain ⟨hp₀, hp₁, hsgn⟩ : t₀ - θp ∈ Ioo (-(2 * π)) 0 ∧ t₁ - θp ∈ Ioo (-(2 * π)) 0 ∧
      0 < s * (t₁ - t₀) := by
    rcases hs with rfl | rfl
    · rw [ht₁, hθp, ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [hg.1, hg.2]
    · rw [ht₁, hθp, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [hg.1, hg.2]
  set a := (ang θp (t₀ : ℂ)).re with ha
  set b := (ang θp (t₁ : ℂ)).re with hbd
  have hP : Pm s q₀ q₁ = (θp, s * (b - a), a) := by
    have ea : a = -(Real.cos ((t₀ - θp) / 2) / Real.sin ((t₀ - θp) / 2)) := by
      rw [ha, ang_real hp₀, Complex.ofReal_re]
    have eb : b = -(Real.cos ((t₁ - θp) / 2) / Real.sin ((t₁ - θp) / 2)) := by
      rw [hbd, ang_real hp₁, Complex.ofReal_re]
    rw [ea, eb]; rfl
  rw [hP]
  have hab : 0 < s * (b - a) := by
    rcases hs with rfl | rfl
    · have := ang_mono hp₀ hp₁ (by linarith)
      rw [hbd, ha]; linarith
    · have := ang_mono hp₁ hp₀ (by linarith)
      rw [hbd, ha]; linarith
  set c' := s * (b - a) with hc'
  have hcb : c'⁻¹ * (b - a) = s := by
    have h2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h3 : b - a ≠ 0 := fun h => by rw [hc', h, mul_zero] at hab; exact lt_irrefl _ hab
    have h4 : s ≠ 0 := fun h => by rw [hc', h, zero_mul] at hab; exact lt_irrefl _ hab
    rw [hc']; field_simp; nlinarith
  have hcC : (c' : ℂ) ≠ 0 := by exact_mod_cast hab.ne'
  let affI : ℂ → ℂ := fun u => (c' : ℂ) * u + (a : ℂ)
  let aff : ℂ → ℂ := fun z => ((c'⁻¹ : ℝ) : ℂ) * z + ((-(c'⁻¹ * a) : ℝ) : ℂ)
  have haI : ∀ u, aff (affI u) = u := fun u => by
    show ((c'⁻¹ : ℝ) : ℂ) * ((c' : ℂ) * u + (a : ℂ)) + ((-(c'⁻¹ * a) : ℝ) : ℂ) = u
    push_cast; field_simp; ring
  have hIa : ∀ z, affI (aff z) = z := fun z => by
    show (c' : ℂ) * (((c'⁻¹ : ℝ) : ℂ) * z + ((-(c'⁻¹ * a) : ℝ) : ℂ)) + (a : ℂ) = z
    push_cast; field_simp; ring
  have hImaff : ∀ z, (aff z).im = c'⁻¹ * z.im := fun z => by simp [aff]
  have hImI : ∀ z, (affI z).im = c' * z.im := fun z => by simp [affI]
  have hmI : MapsTo affI H H := fun z hz => by
    show 0 < (affI z).im
    rw [hImI]; exact mul_pos hab hz
  have hball : ∀ u ∈ H, mobI θp (affI u) ∈ ball (0 : ℂ) 1 := fun u hu =>
    mem_ball_zero_iff.2 (norm_mobI (hmI hu))
  have hGe : F ∘ Mb (θp, c', a) = fun u => F (mobI θp (affI u)) := rfl
  rw [hGe]
  set G : ℂ → ℂ := fun u => F (mobI θp (affI u)) with hG
  have hGl : ∀ p ∈ Ω, G (aff (mob θp (φ p))) = p := fun p hp => by
    show F (mobI θp (affI (aff (mob θp (φ p))))) = p
    rw [hIa, mobI_mob (mob_denom (mem_ball_zero_iff.1 (h.mφ hp)))]
    exact h.r p hp
  have hGr : ∀ u ∈ H, aff (mob θp (φ (G u))) = u := fun u hu => by
    have h1 : φ (G u) = mobI θp (affI u) := h.l _ (hball u hu)
    rw [h1, mob_mobI (hmI hu), haI]
  have hbij : BijOn G H Ω := by
    refine ⟨fun u hu => h.mF (hball u hu), fun u hu v hv e => ?_,
      fun p hp => ⟨aff (mob θp (φ p)), ?_, hGl p hp⟩⟩
    · rw [← hGr u hu, ← hGr v hv, e]
    · show 0 < (aff (mob θp (φ p))).im
      rw [hImaff]
      exact mul_pos (inv_pos.2 hab) (mob_mem (mem_ball_zero_iff.1 (h.mφ hp)))
  have hGd : DifferentiableOn ℂ G H := by
    refine h.dF.comp (t := ball (0 : ℂ) 1) ?_ hball
    have h1 : DifferentiableOn ℂ (mobI θp) H := fun z hz => by
      have h2 : z + Complex.I ≠ 0 := fun h => by
        have h3 := congrArg Complex.im h
        have h4 : 0 < z.im := hz
        simp at h3; linarith
      have h5 : DifferentiableAt ℂ (fun z : ℂ => z - Complex.I) z := by fun_prop
      have h6 : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I) z := by fun_prop
      exact ((h5.div h6 h2).const_mul _).differentiableWithinAt
    exact h1.comp ((differentiableOn_id.const_mul _).add_const _) hmI
  have key : ∀ (f : ℂ → ℂ) (x ρ r : ℝ) (σ : ℂ → ℂ) (p : ℂ) (_ : 0 < ρ) (_ : ρ ≤ r)
      (_ : FlatAt f x ρ) (_ : BkChart Ω σ x r p) (_ : ∀ z ∈ H ∩ ball (x : ℂ) ρ, E (f z) = φ (σ z))
      (_ : (f x).re - θp ∈ Ioo (-(2 * π)) 0) (y : ℝ) (_ : c'⁻¹ * (ang θp (f x)).re - c'⁻¹ * a = y),
      ∃ δ > 0, ∃ k : ℂ → ℂ, FlatAt k y δ ∧ k y = x ∧ MapsTo k (ball (y : ℂ) δ) (ball (x : ℂ) r) ∧
        EqOn G (σ ∘ k) (H ∩ ball (y : ℂ) δ) := by
    intro f x ρ r σ p hρ hρr hf hσ hE hθ y hy
    obtain ⟨r₂, hr₂, hang, -⟩ := ang_flat hθ
    have hfx : f x = ((f x).re : ℂ) := hf.value hρ
    have hcf : ContinuousAt f x :=
      hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hnb : f ⁻¹' ball ((f x).re : ℂ) r₂ ∈ 𝓝 (x : ℂ) :=
      hcf.preimage_mem_nhds (by rw [← hfx]; exact ball_mem_nhds _ hr₂)
    obtain ⟨r₃, hr₃, hb₃⟩ := Metric.mem_nhds_iff.1 hnb
    set r₄ := min r₃ ρ
    have hr₄ : 0 < r₄ := lt_min hr₃ hρ
    have hs4 : ball (x : ℂ) r₄ ⊆ ball (x : ℂ) ρ := ball_subset_ball (min_le_right _ _)
    have hcomp : FlatAt (ang θp ∘ f) x r₄ := hang.comp (hf.mono hs4) fun z hz =>
      hb₃ (ball_subset_ball (min_le_left _ _) hz)
    have hm := hcomp.affine (inv_pos.2 hab) (-(c'⁻¹ * a))
    have hval : ((c'⁻¹ : ℝ) : ℂ) * (ang θp ∘ f) x + ((-(c'⁻¹ * a) : ℝ) : ℂ) = y := by
      rw [show (ang θp ∘ f) (x : ℂ) = (((ang θp ∘ f) x).re : ℂ) from hcomp.value hr₄, ← hy]
      push_cast
      simp only [Function.comp_apply]
      ring
    obtain ⟨δ, hδ, k, hk, hkm, hki, hkx⟩ := hm.inverse hr₄
    rw [hval] at hk hkm hki hkx
    rw [Complex.ofReal_re] at hk hkm hki
    refine ⟨δ, hδ, k, hk, hkx, fun u hu => ball_subset_ball hρr (hs4 (hkm hu)), fun u hu => ?_⟩
    have m : k u ∈ H ∩ ball (x : ℂ) ρ := ⟨hk.up u hu.2 hu.1, hs4 (hkm hu.2)⟩
    have h1 : aff (mob θp (φ (σ (k u)))) = u := by
      rw [← hE _ m]
      exact hki u hu.2
    have h2 := hGl (σ (k u)) (hσ.up ⟨m.1, ball_subset_ball hρr m.2⟩)
    rw [h1] at h2
    exact h2
  have shift : ∀ (Λ : ℂ → ℂ) (x ρ : ℝ) (j : ℤ), 0 < ρ → FlatAt Λ x ρ →
      ((1 : ℝ) : ℂ) * Λ x + ((j * (2 * π) : ℝ) : ℂ) = (((Λ x).re + j * (2 * π) : ℝ) : ℂ) :=
    fun Λ x ρ j hρ hΛ => by
      conv_lhs => rw [hΛ.value hρ]
      push_cast; ring
  have v₀ := shift Λ₀ x₀ ρ₀ m hρ₀ hΛ₀
  rw [← hm] at v₀
  have v₁ := shift Λ₁ x₁ ρ₁ n hρ₁ hΛ₁
  rw [← hn] at v₁
  obtain ⟨δ₀, hδ₀, k₀, hk₀, hkx₀, hkm₀, hke₀⟩ := key
    (fun z => ((1 : ℝ) : ℂ) * Λ₀ z + ((m * (2 * π) : ℝ) : ℂ)) x₀ ρ₀ r₀ σ₀ p₀ hρ₀ hρr₀
    (hΛ₀.affine one_pos (m * (2 * π))) h₀ (fun z hz => by rw [E_turn]; exact hE₀ z hz)
    (by rw [v₀, Complex.ofReal_re]; exact hp₀) 0 (by rw [v₀, ← ha]; ring)
  obtain ⟨δ₁, hδ₁, k₁, hk₁, hkx₁, hkm₁, hke₁⟩ := key
    (fun z => ((1 : ℝ) : ℂ) * Λ₁ z + ((n * (2 * π) : ℝ) : ℂ)) x₁ ρ₁ r₁ σ₁ p₁ hρ₁ hρr₁
    (hΛ₁.affine one_pos (n * (2 * π))) h₁ (fun z hz => by rw [E_turn]; exact hE₁ z hz)
    (by rw [v₁, Complex.ofReal_re]; exact hp₁) s (by rw [v₁, ← hbd]; linarith)
  have hsub₀ : ball ((0 : ℝ) : ℂ) (min δ₀ δ₁) ⊆ ball ((0 : ℝ) : ℂ) δ₀ :=
    ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball (s : ℂ) (min δ₀ δ₁) ⊆ ball (s : ℂ) δ₁ := ball_subset_ball (min_le_right _ _)
  rw [Complex.ofReal_zero] at hkx₀
  refine ⟨hGd, hbij, k₀, k₁, min δ₀ δ₁, lt_min hδ₀ hδ₁, ⟨hk₀.mono hsub₀, hkx₀, ?_, ?_⟩,
    ⟨hk₁.mono hsub₁, hkx₁, hkm₁.mono_left hsub₁, hke₁.mono (inter_subset_inter_right _ hsub₁)⟩⟩
  · have := hkm₀.mono_left hsub₀
    rwa [Complex.ofReal_zero] at this
  · have := hke₀.mono (inter_subset_inter_right H hsub₀)
    rwa [Complex.ofReal_zero] at this

end IGBlueprint.Lib.N27_3Fin
