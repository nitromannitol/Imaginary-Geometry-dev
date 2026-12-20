import IGBlueprint.Lib.N4_2Reflect

/-! # Node 4.1: Schwarz reflection with its lower values, and its injectivity

`reflection_conj`: the reflection of `N4_2.reflection` is `conj ∘ f ∘ conj` below the axis
(identity theorem against `z ↦ conj (g (conj z))`). `injOn_reflection`: a map injective on the
closed upper half disk, sending the open upper half into `ℍ` and the diameter into `ℝ`, has an
injective reflection; its lower values lie strictly below the axis (`im_neg_of_lower`). -/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_1

theorem conj_mem_ball {x δ : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) δ) : conj z ∈ ball (x : ℂ) δ := by
  rw [mem_ball, ← conj_ofReal x, dist_conj_conj]
  exact hz

/-- The real points accumulate at the center. -/
theorem frequently_real {x : ℝ} {p : ℂ → Prop} {δ : ℝ}
    (hp : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) δ → p t) (hδ : 0 < δ) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), p z := by
  set u : ℕ → ℂ := fun n => ((x + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
  have hlim : Tendsto u atTop (𝓝 (x : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact (continuous_ofReal.tendsto x).comp h1
  have hne : ∀ n, u n ≠ (x : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    simp only [hu, ofReal_re] at h'
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim' : Tendsto u atTop (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hne⟩
  refine hlim'.frequently (Eventually.frequently ?_)
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))] with n hn
  exact hp _ hn

/-- **Schwarz reflection, with the values below the axis.** -/
theorem reflection_conj (f : ℂ → ℂ) (x δ : ℝ) (hδ : 0 < δ)
    (hc : ContinuousOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (x : ℂ) δ ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) δ) ∧
      (∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → g z = f z) ∧
      ∀ z ∈ ball (x : ℂ) δ, z.im < 0 → g z = conj (f (conj z)) := by
  obtain ⟨g, hg, hgf⟩ := N4_2.reflection f x δ hc hd hr
  set h : ℂ → ℂ := fun z => conj (g (conj z)) with hh
  have hhd : DifferentiableOn ℂ h (ball (x : ℂ) δ) := by
    intro z hz
    have h1 : DifferentiableAt ℂ g (conj z) :=
      hg.differentiableAt (isOpen_ball.mem_nhds (conj_mem_ball hz))
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    exact h2.differentiableWithinAt
  have heq : EqOn g h (ball (x : ℂ) δ) := by
    refine (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hhd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hδ) ?_
    refine frequently_real (fun t ht => ?_) hδ
    have him : (t : ℂ).im = 0 := ofReal_im t
    simp only [hh, conj_ofReal]
    rw [hgf _ ht him.ge]
    have hreal := hr _ ht him
    exact (conj_eq_iff_im.2 hreal).symm
  refine ⟨g, hg, hgf, fun z hz hzi => ?_⟩
  rw [heq hz]
  simp only [hh]
  congr 1
  refine hgf _ (conj_mem_ball hz) ?_
  rw [conj_im]
  linarith

/-- **The reflection of an injective upper map is injective.** -/
theorem injOn_reflection {f g : ℂ → ℂ} {x δ : ℝ}
    (hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (f z).im)
    (hr : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0)
    (hinj : InjOn f (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hgf : ∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → g z = f z)
    (hgc : ∀ z ∈ ball (x : ℂ) δ, z.im < 0 → g z = conj (f (conj z))) :
    InjOn g (ball (x : ℂ) δ) := by
  -- the sign of the image follows the sign of the point
  have hsign : ∀ z ∈ ball (x : ℂ) δ, z.im < 0 → (g z).im < 0 := by
    intro z hz hzi
    rw [hgc z hz hzi, conj_im]
    have : 0 < (conj z).im := by rw [conj_im]; linarith
    linarith [hup _ (conj_mem_ball hz) this]
  have hnn : ∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → 0 ≤ (g z).im := by
    intro z hz hzi
    rw [hgf z hz hzi]
    rcases eq_or_lt_of_le hzi with h0 | hpos
    · rw [hr z hz h0.symm]
    · exact (hup z hz hpos).le
  intro z₁ h₁ z₂ h₂ he
  by_cases i₁ : 0 ≤ z₁.im <;> by_cases i₂ : 0 ≤ z₂.im
  · rw [hgf z₁ h₁ i₁, hgf z₂ h₂ i₂] at he
    exact hinj ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ he
  · push_neg at i₂
    have := hsign z₂ h₂ i₂
    have := hnn z₁ h₁ i₁
    rw [he] at *
    linarith
  · push_neg at i₁
    have := hsign z₁ h₁ i₁
    have := hnn z₂ h₂ i₂
    rw [he] at *
    linarith
  · push_neg at i₁ i₂
    rw [hgc z₁ h₁ i₁, hgc z₂ h₂ i₂] at he
    have he' := congrArg conj he
    rw [conj_conj, conj_conj] at he'
    have c₁ : 0 ≤ (conj z₁).im := by rw [conj_im]; linarith
    have c₂ : 0 ≤ (conj z₂).im := by rw [conj_im]; linarith
    have := hinj ⟨conj_mem_ball h₁, c₁⟩ ⟨conj_mem_ball h₂, c₂⟩ he'
    have := congrArg conj this
    rwa [conj_conj, conj_conj] at this

theorem im_neg_of_lower {f g : ℂ → ℂ} {x δ : ℝ}
    (hup : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → 0 < (f z).im)
    (hgc : ∀ z ∈ ball (x : ℂ) δ, z.im < 0 → g z = conj (f (conj z)))
    {z : ℂ} (hz : z ∈ ball (x : ℂ) δ) (hzi : z.im < 0) : (g z).im < 0 := by
  rw [hgc z hz hzi, conj_im]
  have : 0 < (conj z).im := by rw [conj_im]; linarith
  linarith [hup _ (conj_mem_ball hz) this]

end IGBlueprint.Lib.N4_1
