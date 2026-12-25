import IGBlueprint.Lib.PrintedHeightJumpCompare

/-! The jump of the function in a chart whose two real half intervals carry the flow line data of
the two lines. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2

lemma jump_of_turns {k : ℝ} {O : Set ℂ} {M : ℂ → ℝ} {a b : Passage} {s t : ℝ} {e : Side}
    {C : Set ℂ} {ψ : ℂ → ℂ} {τ τa : ℝ → ℝ} {Θ : ℂ × ℂ → ℝ} {ρ r δ : ℝ} {ja jb : ℤ}
    (hcomp : IsComp (O \ traces a b t) C)
    (hchA : ChartAlong C ψ a e (min 0 (-(e.sign * ρ))) (max 0 (-(e.sign * ρ))) τa)
    (hchB : ChartAlong C ψ b e (min 0 e.sign) (max 0 e.sign) τ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r) (hrρ : r ≤ ρ)
    (hΘc : ContinuousOn Θ {p : ℂ × ℂ | p.1 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ ∧
      p.2 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)})
    (hΘa : ∀ p ∈ {p : ℂ × ℂ | p.1 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ ∧
      p.2 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)}, ArgOf (Θ p) (diffQuot ψ p))
    (mα : StrictMonoOn (fun ξ => τa (-(e.sign*ξ))) (Icc 0 r))
    (mβ : StrictAntiOn (fun ξ => τ (e.sign*ξ)) (Icc 0 r))
    (rangeA : ∀ ξ ∈ Ioc 0 r, τa (-(e.sign*ξ)) ∈ Ioo s (s+δ))
    (rangeB : ∀ ξ ∈ Ioc 0 r, τ (e.sign*ξ) ∈ Ioo (t-δ) t)
    (turnA : ∀ x y : ℝ, e.sign*x ∈ Icc (-r) 0 → e.sign*y ∈ Icc (-r) 0 → e.sign*y < e.sign*x →
      a.arg (τa x) (τa y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * ja)
    (turnB : ∀ x y : ℝ, e.sign*x ∈ Icc 0 r → e.sign*y ∈ Icc 0 r → e.sign*y < e.sign*x →
      b.arg (τ x) (τ y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * jb)
    (hHa : HeightOn M k O (traces a b t) a (Ioo s (s + δ)) e a.offset)
    (hHb : HeightOn M k O (traces a b t) b (Ioo (t - δ) t) e b.offset) :
    JumpAt M k ψ e (b.offset - a.offset + ((jb:ℝ) - ja) * period k) := by
  set S : Set ℂ := H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ with hSdef
  set α : ℝ → ℝ := fun ξ => τa (-(e.sign*ξ)) with hαdef
  set β : ℝ → ℝ := fun ξ => τ (e.sign*ξ) with hβdef
  -- the two sides of the jump
  let A : ℂ → ℝ := fun w => Θ (w, w)
  have hlift : Lift H ψ A := by
    refine ⟨hΘc.comp (by fun_prop) (fun w hw => ⟨Or.inl hw, Or.inl hw, Or.inr hw⟩), fun w hw => ?_⟩
    have := hΘa (w, w) ⟨Or.inl hw, Or.inl hw, Or.inr hw⟩
    rwa [diffQuot, if_pos rfl] at this
  have matched : ∀ (c : Passage) (σ : ℝ → ℝ) (j : ℤ) (x₀ x₁ : ℝ), Icc x₀ x₁ ⊆ Icc (-ρ) ρ →
      (∀ p ∈ Icc x₀ x₁, ∀ q ∈ Icc x₀ x₁, σ p < σ q →
        c.arg (σ p) (σ q) = Θ ((p:ℂ), (q:ℂ)) + ((q:ℂ) - p).arg + fullTurn * j) →
      Matched ψ A c x₀ x₁ σ j := by
    intro c σ j x₀ x₁ hsub h
    have hS' : H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁ ⊆ S := union_subset_union_right _ (image_mono hsub)
    have hPP : {p : ℂ × ℂ | p.1 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁ ∧
        p.2 ∈ H ∪ ((↑) : ℝ → ℂ) '' Icc x₀ x₁ ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)} ⊆
        {p : ℂ × ℂ | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ≠ p.2 ∨ p.1 ∈ H)} :=
      fun p hp => ⟨hS' hp.1, hS' hp.2.1, hp.2.2⟩
    exact ⟨Θ, hΘc.mono hPP, fun p hp => hΘa p (hPP hp), fun w _ => rfl, h⟩
  have inρ : ∀ z : ℝ, e.sign*z ∈ Icc (-r) r → z ∈ Icc (-ρ) ρ := by
    intro z hz
    have h1 : |z| ≤ r := by
      have h2 := abs_le.mpr hz
      have h3 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
      rwa [abs_mul, h3, one_mul] at h2
    exact abs_le.mp (h1.trans hrρ)
  have sideB : ∀ z : ℝ, e.sign*z ∈ Ioo 0 r →
      Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (z:ℂ))
        (𝓝 (sideValue k e b.offset + period k * (jb:ℝ))) := by
    intro z hz
    obtain ⟨hlt, hmem, hin⟩ := side_interval e
      (show e.sign*z/2 < r by linarith [hz.1, hz.2])
    have pos : ∀ w ∈ Icc (min (e.sign*(e.sign*z/2)) (e.sign*r))
        (max (e.sign*(e.sign*z/2)) (e.sign*r)), e.sign*w ∈ Ioc 0 r :=
      fun w hw => ⟨by linarith [(hmem w hw).1, hz.1], (hmem w hw).2⟩
    refine hHb C ψ _ _ τ A jb hcomp (chart_restrict hchB hlt ?_) ?_ hlift
      (matched b τ jb _ _ ?_ ?_) z (hin z ⟨by linarith [hz.1], hz.2⟩)
    · intro w hw
      have h := pos w hw
      have := range_incoming e (e.sign*w) ⟨h.1.le, h.2.trans (hrρ.trans hρ1)⟩
      rwa [side_sq] at this
    · intro w hw
      have h := pos w hw
      have h2 := rangeB _ h
      rwa [side_sq] at h2
    · intro w hw
      have h := pos w hw
      exact inρ w ⟨by linarith [h.1], h.2⟩
    · intro p hp q hq hpq
      have h1 := pos p hp
      have h2 := pos q hq
      have e1 : τ p = β (e.sign*p) := by simp only [β, side_sq]
      have e2 : τ q = β (e.sign*q) := by simp only [β, side_sq]
      have hlt' : e.sign*q < e.sign*p := by
        rw [e1, e2] at hpq
        exact (mβ.lt_iff_gt ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩).mp hpq
      rw [(ray_gap e hlt').2]
      exact turnB p q ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ hlt'
  have sideA : ∀ z : ℝ, e.sign*z ∈ Ioo (-r) 0 →
      Tendsto (fun w => M (ψ w) - chi k * A w) (𝓝[H] (z:ℂ))
        (𝓝 (sideValue k e a.offset + period k * (ja:ℝ))) := by
    intro z hz
    obtain ⟨hlt, hmem, hin⟩ := side_interval e
      (show -r < e.sign*z/2 by linarith [hz.1, hz.2])
    have neg : ∀ w ∈ Icc (min (e.sign*(-r)) (e.sign*(e.sign*z/2)))
        (max (e.sign*(-r)) (e.sign*(e.sign*z/2))), -(e.sign*w) ∈ Ioc 0 r :=
      fun w hw => ⟨by linarith [(hmem w hw).2, hz.2], by linarith [(hmem w hw).1]⟩
    have e1 : ∀ w, τa w = α (-(e.sign*w)) := fun w => by
      simp only [α, mul_neg, side_sq, neg_neg]
    refine hHa C ψ _ _ τa A ja hcomp (chart_restrict hchA hlt ?_) ?_ hlift
      (matched a τa ja _ _ ?_ ?_) z (hin z ⟨hz.1, by linarith [hz.2]⟩)
    · intro w hw
      have h := neg w hw
      have := range_receiving e hρ (-(e.sign*w)) ⟨h.1.le, h.2.trans hrρ⟩
      rwa [mul_neg, side_sq, neg_neg] at this
    · intro w hw
      have h := neg w hw
      rw [e1]
      exact rangeA _ h
    · intro w hw
      have h := neg w hw
      exact inρ w ⟨by linarith [h.2], by linarith [h.1]⟩
    · intro p hp q hq hpq
      have h1 := neg p hp
      have h2 := neg q hq
      have hlt' : e.sign*q < e.sign*p := by
        rw [e1, e1] at hpq
        have := (mα.lt_iff_lt ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩).mp hpq
        exact neg_lt_neg_iff.mp this
      rw [(ray_gap e hlt').2]
      exact turnA p q ⟨by linarith [h1.2], by linarith [h1.1]⟩
        ⟨by linarith [h2.2], by linarith [h2.1]⟩ hlt'
  have value : b.offset - a.offset + ((jb:ℝ) - ja) * period k =
      (sideValue k e b.offset + period k * (jb:ℝ)) -
      (sideValue k e a.offset + period k * (ja:ℝ)) := by
    have h1 := sideValue_sub k e b.offset a.offset
    linear_combination -h1
  cases e
  · refine ⟨A, hlift, r, hr0, _, _, fun z hz => sideA z ?_, fun z hz => sideB z ?_, ?_⟩
    · simp only [Side.sign, neg_one_mul]
      exact ⟨neg_lt_neg hz.2, neg_neg_of_pos hz.1⟩
    · simp only [Side.sign, neg_one_mul]
      exact ⟨neg_pos.mpr hz.2, neg_lt.mp hz.1⟩
    · rw [value]
      simp only [Side.sign]
      ring
  · refine ⟨A, hlift, r, hr0, _, _, fun z hz => sideB z ?_, fun z hz => sideA z ?_, ?_⟩
    · simpa only [Side.sign, one_mul] using hz
    · simpa only [Side.sign, one_mul] using hz
    · rw [value]
      simp only [Side.sign, one_mul]

end IGBlueprint.PrintedHeightJump
