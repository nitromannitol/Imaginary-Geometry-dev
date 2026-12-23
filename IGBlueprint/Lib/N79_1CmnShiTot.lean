import IGBlueprint.Lib.N79_1CmnShiChd

/-!
# Node 79.1, `ShiftStep`: two ways through a square of charts have one turning

`quot_comp`: the difference quotient of a composition. `turn_comp`: the argument of the derivative of a composition, with the value at one
full turn. `turn_square`: if two compositions are the same function and the values at one full turn agree, the turnings agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

theorem argOf_mul {x y : ℝ} {z w : ℂ} (h : ArgOf x z) (h' : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  have e : cis (x + y) = cis x * cis y := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  conv_lhs => rw [h.2, h'.2]
  rw [e, norm_mul]; push_cast; ring

variable {Ω Ω' : Set ℂ} {g g' k : ℂ → ℂ}

/-- The difference quotient of a composition. -/
theorem quot_comp (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : DifferentiableOn ℂ g Ω) (ho' : IsOpen Ω') (hc' : Convex ℝ Ω')
    (hg' : DifferentiableOn ℂ g' Ω') (hm : MapsTo g Ω Ω') (hk : DifferentiableOn ℂ k Ω) (he : ∀ z ∈ Ω, k z = g' (g z))
    {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) : quot k z w = quot g' (g z) (g w) * quot g z w := by
  by_cases h : z = w
  · subst h
    rw [quot_diag, quot_diag, quot_diag]
    have e : k =ᶠ[𝓝 z] g' ∘ g := by filter_upwards [ho.mem_nhds hz] with y hy using he y hy
    rw [e.deriv_eq]
    exact deriv_comp z (hg'.differentiableAt (ho'.mem_nhds (hm hz))) (hg.differentiableAt (ho.mem_nhds hz))
  · refine mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm h)) ?_
    rw [mul_assoc, quot_mul ho hc hg hz hw, quot_mul ho' hc' hg' (hm hz) (hm hw), quot_mul ho hc hk hz hw, he z hz, he w hw]

/-- a holomorphic injective function of a convex domain, a continuous argument `b` of its derivative, and the argument `Λ` of its
difference quotients; the full turn `τ` goes to `τ'` with argument `c` -/
structure Turn (Ω : Set ℂ) (g : ℂ → ℂ) (b : ℂ → ℝ) (τ τ' : ℂ) (c : ℝ) : Prop where
  o : IsOpen Ω
  conv : Convex ℝ Ω
  ne : Ω.Nonempty
  diff : DifferentiableOn ℂ g Ω
  mv : ∀ w ∈ Ω, w + τ ∈ Ω
  per : ∀ w ∈ Ω, g (w + τ) = g w + τ'
  pair : ∃ Λ : ℂ × ℂ → ℝ, ContinuousOn Λ (Ω ×ˢ Ω) ∧ (∀ z ∈ Ω, ∀ w ∈ Ω, ArgOf (Λ (z, w)) (quot g z w)) ∧ (∀ z ∈ Ω, Λ (z, z) = b z) ∧
    ∀ w ∈ Ω, Λ (w, w + τ) = c

theorem turn_of (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hg : DifferentiableOn ℂ g Ω) (hi : InjOn g Ω) {b : ℂ → ℝ}
    (hb : ContinuousOn b Ω) (hba : ∀ z ∈ Ω, ArgOf (b z) (deriv g z)) {τ τ' : ℂ} (hτ : τ ≠ 0)
    (hs : ∀ w ∈ Ω, w + τ ∈ Ω) (hp : ∀ w ∈ Ω, g (w + τ) = g w + τ') {c : ℝ} (h0 : ArgOf c (τ' / τ))
    (hn : ∃ w ∈ Ω, ∀ v ∈ Icc (0 : ℝ) 1, |b (w + v * τ) - c| < 1) : Turn Ω g b τ τ' c := by
  obtain ⟨Λ, h1, h2, h3⟩ := exists_pair ho hc hne hg hi hb hba
  exact ⟨ho, hc, hne, hg, hs, hp, Λ, h1, h2, h3, turn_value ho hc hg hba h1 h2 h3 hτ hs hp h0 hn⟩

/-- A function on pairs with values in the whole turns is constant. -/
theorem pair_const (hc : Convex ℝ Ω) {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f (Ω ×ˢ Ω)) (hn : ∀ z ∈ Ω, ∀ w ∈ Ω, ∃ n : ℤ, f (z, w) = n * (2 * π))
    {z w z' w' : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) (hz' : z' ∈ Ω) (hw' : w' ∈ Ω) : f (z, w) = f (z', w') :=
  N79_Arms.const_turns (hc.prod hc).isPreconnected hf (fun x hx => hn x.1 hx.1 x.2 hx.2) (a := (z, w)) (b := (z', w')) ⟨hz, hw⟩ ⟨hz', hw'⟩

/-- **The inner factor of a composition.** `b` is the difference of the two given arguments. -/
theorem turn_inner {b' b'' : ℂ → ℝ} {τ τ' : ℂ} {c c' : ℝ} (hk : Turn Ω k b'' τ τ' c) (hg' : Turn Ω' g' b' τ τ' c')
    (hg : DifferentiableOn ℂ g Ω) (hm : MapsTo g Ω Ω') (he : ∀ z ∈ Ω, k z = g' (g z)) (hp : ∀ w ∈ Ω, g (w + τ) = g w + τ) :
    Turn Ω g (fun w => b'' w - b' (g w)) τ τ (c - c') := by
  obtain ⟨ho, hc, hne, hkd, hs, -, Λk, k1, k2, k3, k4⟩ := hk
  obtain ⟨ho', hc', -, hgd', -, -, Λ', l1, l2, l3, l4⟩ := hg'
  have hsub : ∀ z ∈ Ω, ∀ w ∈ Ω, ArgOf (Λk (z, w) - Λ' (g z, g w)) (quot g z w) := fun z hz w hw => by
    have h1 := k2 z hz w hw
    have h2 := l2 _ (hm hz) _ (hm hw)
    rw [quot_comp ho hc hg ho' hc' hgd' hm hkd he hz hw] at h1
    obtain ⟨n1, n2⟩ := h1
    have hne' := (mul_ne_zero_iff.1 n1).2
    refine ⟨hne', ?_⟩
    have e : cis (Λk (z, w) - Λ' (g z, g w)) * cis (Λ' (g z, g w)) = cis (Λk (z, w)) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : (‖quot g' (g z) (g w)‖ : ℂ) * cis (Λ' (g z, g w)) ≠ 0 := by rw [← h2.2]; exact h2.1
    refine mul_left_cancel₀ h3 ?_
    calc (‖quot g' (g z) (g w)‖ : ℂ) * cis (Λ' (g z, g w)) * quot g z w = quot g' (g z) (g w) * quot g z w := by rw [← h2.2]
      _ = _ := by rw [n2, norm_mul, ← e]; push_cast; ring
  refine ⟨ho, hc, hne, hg, hs, hp, fun x => Λk x - Λ' (g x.1, g x.2), ?_, hsub, fun z hz => ?_, fun w hw => ?_⟩
  · refine k1.sub (l1.comp ?_ fun x hx => ⟨hm hx.1, hm hx.2⟩)
    exact (hg.continuousOn.comp continuousOn_fst fun x hx => hx.1).prodMk (hg.continuousOn.comp continuousOn_snd fun x hx => hx.2)
  · show Λk (z, z) - Λ' (g z, g z) = _
    rw [k3 z hz, l3 _ (hm hz)]
  · show Λk (w, w + τ) - Λ' (g w, g (w + τ)) = _
    rw [k4 w hw, hp w hw, l4 _ (hm hw)]

/-- **Two ways through a square.** -/
theorem turn_square {Ω₁ Ω₂ : Set ℂ} {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ → ℝ} {τ τ₁ τ₂ τ' : ℂ} {c₁ c₂ d₁ d₂ : ℝ}
    (hf₁ : Turn Ω f₁ a₁ τ τ₁ c₁) (hg₁ : Turn Ω₁ g₁ b₁ τ₁ τ' d₁) (hf₂ : Turn Ω f₂ a₂ τ τ₂ c₂) (hg₂ : Turn Ω₂ g₂ b₂ τ₂ τ' d₂)
    (m₁ : MapsTo f₁ Ω Ω₁) (m₂ : MapsTo f₂ Ω Ω₂) (he : ∀ z ∈ Ω, g₁ (f₁ z) = g₂ (f₂ z)) (hc : c₁ + d₁ = c₂ + d₂) :
    ∀ w ∈ Ω, b₁ (f₁ w) + a₁ w = b₂ (f₂ w) + a₂ w := by
  obtain ⟨o, cv, -, d1, mv, p1, Λ₁, h1, h2, h3, h4⟩ := hf₁
  obtain ⟨-, -, -, d2, -, p2, Λ₂, i1, i2, i3, i4⟩ := hf₂
  obtain ⟨o1, cv1, -, d3, -, -, M₁, j1, j2, j3, j4⟩ := hg₁
  obtain ⟨o2, cv2, -, d4, -, -, M₂, k1, k2, k3, k4⟩ := hg₂
  have hk : DifferentiableOn ℂ (g₁ ∘ f₁) Ω := d3.comp d1 m₁
  let F : ℂ × ℂ → ℝ := fun x => M₁ (f₁ x.1, f₁ x.2) + Λ₁ x - (M₂ (f₂ x.1, f₂ x.2) + Λ₂ x)
  have hFc : ContinuousOn F (Ω ×ˢ Ω) := by
    have hp : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω → ContinuousOn (fun x : ℂ × ℂ => (f x.1, f x.2)) (Ω ×ˢ Ω) := fun h =>
      (h.continuousOn.comp continuousOn_fst fun x hx => hx.1).prodMk (h.continuousOn.comp continuousOn_snd fun x hx => hx.2)
    exact ((j1.comp (hp d1) fun x hx => ⟨m₁ hx.1, m₁ hx.2⟩).add h1).sub ((k1.comp (hp d2) fun x hx => ⟨m₂ hx.1, m₂ hx.2⟩).add i1)
  have hFn : ∀ z ∈ Ω, ∀ w ∈ Ω, ∃ n : ℤ, F (z, w) = n * (2 * π) := fun z hz w hw => by
    have a := argOf_mul (j2 _ (m₁ hz) _ (m₁ hw)) (h2 z hz w hw)
    have b := argOf_mul (k2 _ (m₂ hz) _ (m₂ hw)) (i2 z hz w hw)
    rw [← quot_comp o cv d1 o1 cv1 d3 m₁ hk (fun z _ => rfl) hz hw] at a
    rw [← quot_comp o cv d2 o2 cv2 d4 m₂ hk (fun z hz => he z hz) hz hw] at b
    exact N79_2.argOf_sub a b
  intro w hw
  have h := pair_const cv hFc hFn hw hw hw (mv w hw)
  have e1 : F (w, w) = b₁ (f₁ w) + a₁ w - (b₂ (f₂ w) + a₂ w) := by
    show M₁ (f₁ w, f₁ w) + Λ₁ (w, w) - (M₂ (f₂ w, f₂ w) + Λ₂ (w, w)) = _
    rw [j3 _ (m₁ hw), h3 w hw, k3 _ (m₂ hw), i3 w hw]
  have e2 : F (w, w + τ) = 0 := by
    show M₁ (f₁ w, f₁ (w + τ)) + Λ₁ (w, w + τ) - (M₂ (f₂ w, f₂ (w + τ)) + Λ₂ (w, w + τ)) = _
    rw [p1 w hw, j4 _ (m₁ hw), h4 w hw, p2 w hw, k4 _ (m₂ hw), i4 w hw]; linarith
  rw [e1, e2] at h
  linarith

end IGBlueprint.Lib.N79_1CmnShi
