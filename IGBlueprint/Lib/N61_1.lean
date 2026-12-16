import IGBlueprint.Geometry

/-!
# Node 61.1, the deterministic part of the dilation argument

The landings of strict record jumps that skip an open interval are countable on every curve:
a rational in the skipped interval determines the landing, because a later record jump skips an
interval beyond every earlier visit. Hence for a Lebesgue-null `N` almost every dilation
`c` keeps all landings off `N` (printed proof of 61.1, "by Fubini since the disjoint skipped
intervals are countable").
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N61_1

open IGBlueprint

/-- Restated with the body of `IGBlueprint.Curve.skips` (`S61Jump.lean`). -/
def skips (A : Curve) (s : Side) (t x : ℝ) :=
  t ∈ Ioc (0 : ℝ) 1 ∧ A.run t = realPt x ∧ x ∈ s.ray ∧
  ∃ y : ℝ, y < s.sign*x ∧
    ∀ z : ℝ, realPt z ∈ A.run '' Ico 0 t → s.sign*z ≤ y

theorem realPt_injective : Function.Injective realPt := fun a b h =>
  Complex.ofReal_injective (Option.some_injective _ h)

/-- **The skip landings are countable.** -/
theorem countable_landings (A : Curve) (s : Side) :
    {x : ℝ | ∃ t, skips A s t x}.Countable := by
  have key : ∀ p : {x : ℝ | ∃ t, skips A s t x}, ∃ q : ℚ, ∃ t y : ℝ,
      t ∈ Ioc (0 : ℝ) 1 ∧ A.run t = realPt p.1 ∧ y < q ∧ (q : ℝ) < s.sign * p.1 ∧
      ∀ z : ℝ, realPt z ∈ A.run '' Ico 0 t → s.sign*z ≤ y := by
    rintro ⟨x, t, ht, hrun, -, y, hy, hz⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hy
    exact ⟨q, t, y, ht, hrun, hq1, hq2, hz⟩
  choose f t y ht hrun hy hq hz using key
  have hlt : ∀ p₁ p₂ : {x : ℝ | ∃ t, skips A s t x}, f p₁ = f p₂ → t p₁ < t p₂ → False := by
    intro p₁ p₂ he hlt
    have hmem : realPt p₁.1 ∈ A.run '' Ico 0 (t p₂) :=
      ⟨t p₁, ⟨(ht p₁).1.le, hlt⟩, hrun p₁⟩
    have h1 := hz p₂ p₁.1 hmem
    have h2 := hq p₁
    have h3 := hy p₂
    rw [he] at h2
    linarith
  have hinj : Function.Injective f := by
    intro p₁ p₂ he
    rcases lt_trichotomy (t p₁) (t p₂) with h | h | h
    · exact (hlt p₁ p₂ he h).elim
    · apply Subtype.ext
      apply realPt_injective
      rw [← hrun p₁, ← hrun p₂, h]
    · exact (hlt p₂ p₁ he.symm h).elim
  exact Set.countable_coe_iff.1 hinj.countable

/-- Dilations sending one of countably many nonzero points into a null set form a null set. -/
theorem volume_dilations_null {X : Set ℝ} (hX : X.Countable) (h0 : (0 : ℝ) ∉ X) {N : Set ℝ}
    (hN : volume N = 0) : volume {c : ℝ | ∃ x ∈ X, c * x ∈ N} = 0 := by
  have hsub : {c : ℝ | ∃ x ∈ X, c * x ∈ N} ⊆ ⋃ x ∈ X, (fun c => x * c) ⁻¹' N := by
    rintro c ⟨x, hx, hc⟩
    exact mem_biUnion hx (show x * c ∈ N by rwa [mul_comm])
  refine measure_mono_null hsub ((measure_biUnion_null_iff hX).2 fun x hx => ?_)
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  rw [Real.volume_preimage_mul_left hx0, hN, mul_zero]

/-- **The Fubini integrand of 61.1**: for every curve and side, almost every dilation `c` sends
no skip landing into a given null set. -/
theorem ae_dilation_avoids (A : Curve) (s : Side) {N : Set ℝ} (hN : volume N = 0) :
    volume {c : ℝ | ∃ t x, skips A s t x ∧ c * x ∈ N} = 0 := by
  refine measure_mono_null ?_ (volume_dilations_null (countable_landings A s) ?_ hN)
  · rintro c ⟨t, x, hs, hc⟩
    exact ⟨x, ⟨t, hs⟩, hc⟩
  · rintro ⟨t, -, -, h0, -⟩
    have h1 : 0 < s.sign * 0 := h0
    rw [mul_zero] at h1
    exact lt_irrefl _ h1

end IGBlueprint.Lib.N61_1
