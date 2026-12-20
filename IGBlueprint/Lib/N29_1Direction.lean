import IGBlueprint.Meetings

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem difference_not_period {k d₁ d₂ : ℝ} (hχ : 0 < chi k) {j : ℤ}
    (h₁ : d₁ ∈ Ioo 0 (π * chi k)) (h₂ : d₂ ∈ Ioo (-(π * chi k)) 0)
    (he : d₁ - d₂ = (j : ℝ) * period k) : False := by
  have hp : 0 < period k := by unfold period; positivity
  have hpos : 0 < (j : ℝ) * period k := by rw [← he]; linarith [h₁.1, h₂.2]
  have hlt : (j : ℝ) * period k < period k := by
    rw [← he]; unfold period; linarith [h₁.2, h₂.1]
  have hj₀ : (0 : ℝ) < j := lt_of_mul_lt_mul_right (by simpa only [zero_mul] using hpos) hp.le
  have hj₁ : (j : ℝ) < 1 := lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) hp.le
  have hj₀' : 0 < j := by exact_mod_cast hj₀
  have hj₁' : j < 1 := by exact_mod_cast hj₁
  omega

/-- The opening rule cannot admit opposite crossing directions for the same offset difference. -/
theorem rule_excludes_opposite_crossing {k : ℝ} (hχ : 0 < chi k) {a b A B : Passage}
    {s t u v : ℝ} (hoff : b.offset - a.offset = B.offset - A.offset)
    (hr : a.rule b k s t) (hR : A.rule B k u v)
    (hl : a.crossesAt b s t .left) (hh : A.crossesAt B u v .right) : False := by
  obtain ⟨d₁, hs₁, hd₁⟩ := hr.2.2 .left hl
  obtain ⟨d₂, hs₂, hd₂⟩ := hR.2.2 .right hh
  have h₁ : d₁ ∈ Ioo 0 (π * chi k) := by
    simp only [Side.sign, neg_one_mul, mem_Ioo] at hd₁ ⊢
    exact ⟨by linarith [hd₁.2], by linarith [hd₁.1]⟩
  have h₂ : d₂ ∈ Ioo (-(π * chi k)) 0 := by
    simpa only [Side.sign, one_mul, neg_mul] using hd₂
  obtain ⟨j₁, hj₁⟩ := (hr.2.1 .left d₁ hs₁).2.1
  obtain ⟨j₂, hj₂⟩ := (hR.2.1 .right d₂ hs₂).2.1
  apply difference_not_period hχ h₁ h₂ (j := j₁ - j₂)
  rw [hj₁, hj₂, hoff]
  push_cast
  ring

/-- For families with the same offset difference, the rule excludes one direction uniformly on
all the contacts at which it is available. -/
theorem rule_uniform_crossing_direction {Ω : Type} {k D : ℝ} (hχ : 0 < chi k)
    {a b : Ω → Passage} {Eligible : Ω → ℝ → ℝ → Prop}
    (hoff : ∀ ω, (b ω).offset - (a ω).offset = D)
    (hRule : ∀ ω s t, Eligible ω s t → (a ω).rule (b ω) k s t) :
    (∀ ω s t, Eligible ω s t → ¬ (a ω).crossesAt (b ω) s t .left) ∨
      (∀ ω s t, Eligible ω s t → ¬ (a ω).crossesAt (b ω) s t .right) := by
  classical
  by_cases h : ∃ ω s t, Eligible ω s t ∧ (a ω).crossesAt (b ω) s t .left
  · right
    obtain ⟨ω, s, t, he, hc⟩ := h
    exact fun ω' u v he' hc' => rule_excludes_opposite_crossing hχ ((hoff ω).trans (hoff ω').symm)
      (hRule ω s t he) (hRule ω' u v he') hc hc'
  · exact Or.inl fun ω s t he hc => h ⟨ω, s, t, he, hc⟩

end IGBlueprint.Lib.N29_1
