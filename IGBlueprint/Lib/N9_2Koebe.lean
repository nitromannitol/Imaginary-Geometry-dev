import QuantumZipper.Proofs.Complex.BasicsReflection
import QuantumZipper.Proofs.Complex.KoebeCovering

/-!
# Node 9.2: the Koebe step at a boundary point

IG.tex 3594-3597: "The inverse reflects univalently across `(R, ∞)`. Koebe on the disk of radius
`H` about `g_τ(1)` gives `1/Q ≤ 4 dist(1, η[0,τ])`."

Abstract form (`koebe_boundary`). Let `f` be holomorphic and injective on `ℍ ∩ B(a, r)` with values
in `ℍ`, continuous on `ℍ̄ ∩ B(a, r)`, real and injective on the real diameter, and let `K ⊆ ℍ̄` avoid
`f(ℍ̄ ∩ B(a, r))`. Then the Schwarz reflection `G` of `f` is univalent on `B(a, r)` and
`c · r · |G'(a)| ≤ dist(f a, K)`, `c = koebeCovConst = 1/48` (instead of `1/4`).

For the Loewner chain, `f = g_τ⁻¹`, `a = g_τ(1)`, `r = H = g_τ(1) - R_τ`, `K` = the hull, and
`G'(a) = 1/g_τ'(1)`. This gives `dist(1, K_τ) ≥ c/Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_2Koebe

open QuantumZipper (H Hbar)

/-- The sign of the imaginary part of the reflection. -/
theorem im_reflect {f G : ℂ → ℂ} {a r : ℝ} (hEq : EqOn G f (Hbar ∩ ball (a : ℂ) r))
    (hconj : ∀ z ∈ ball (a : ℂ) r, G (conj z) = conj (G z))
    (hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0)
    (hmapH : MapsTo f (H ∩ ball (a : ℂ) r) H) {z : ℂ} (hz : z ∈ ball (a : ℂ) r) :
    (0 < z.im → 0 < (G z).im) ∧ (z.im = 0 → (G z).im = 0) ∧ (z.im < 0 → (G z).im < 0) := by
  have hcz : conj z ∈ ball (a : ℂ) r := QuantumZipper.CA.conj_mem_ball_ofReal hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hEq ⟨show (0 : ℝ) ≤ z.im from h.le, hz⟩]
    exact hmapH ⟨h, hz⟩
  · rw [hEq ⟨show (0 : ℝ) ≤ z.im from h.ge, hz⟩]
    exact hreal z hz h
  · have h1 : 0 < (conj z).im := by rw [conj_im]; linarith
    have h2 : 0 < (G (conj z)).im := by
      rw [hEq ⟨show (0 : ℝ) ≤ (conj z).im from h1.le, hcz⟩]
      exact hmapH ⟨h1, hcz⟩
    have h3 := hconj (conj z) hcz
    rw [conj_conj] at h3
    rw [h3, conj_im]
    linarith

/-- The reflection of a univalent map of the upper half-disk is univalent on the disk. -/
theorem injOn_reflect {f G : ℂ → ℂ} {a r : ℝ} (hEq : EqOn G f (Hbar ∩ ball (a : ℂ) r))
    (hconj : ∀ z ∈ ball (a : ℂ) r, G (conj z) = conj (G z))
    (hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0)
    (hmapH : MapsTo f (H ∩ ball (a : ℂ) r) H) (hinjH : InjOn f (H ∩ ball (a : ℂ) r))
    (hinjR : InjOn f {z | z ∈ ball (a : ℂ) r ∧ z.im = 0}) :
    InjOn G (ball (a : ℂ) r) := by
  intro z₁ h₁ z₂ h₂ h
  have s₁ := im_reflect hEq hconj hreal hmapH h₁
  have s₂ := im_reflect hEq hconj hreal hmapH h₂
  have hc₁ : conj z₁ ∈ ball (a : ℂ) r := QuantumZipper.CA.conj_mem_ball_ofReal h₁
  have hc₂ : conj z₂ ∈ ball (a : ℂ) r := QuantumZipper.CA.conj_mem_ball_ofReal h₂
  rcases lt_trichotomy z₁.im 0 with n₁ | z₁0 | p₁ <;>
    rcases lt_trichotomy z₂.im 0 with n₂ | z₂0 | p₂
  · -- both below: reflect
    have e : G (conj z₁) = G (conj z₂) := by
      rw [hconj z₁ h₁, hconj z₂ h₂, h]
    have m₁ : conj z₁ ∈ H ∩ ball (a : ℂ) r :=
      ⟨show (0 : ℝ) < (conj z₁).im by rw [conj_im]; linarith, hc₁⟩
    have m₂ : conj z₂ ∈ H ∩ ball (a : ℂ) r :=
      ⟨show (0 : ℝ) < (conj z₂).im by rw [conj_im]; linarith, hc₂⟩
    rw [hEq ⟨(show (0 : ℝ) < (conj z₁).im from m₁.1).le, hc₁⟩,
      hEq ⟨(show (0 : ℝ) < (conj z₂).im from m₂.1).le, hc₂⟩] at e
    have := hinjH m₁ m₂ e
    simpa using congrArg conj this
  · have := s₁.2.2 n₁; have := s₂.2.1 z₂0; rw [h] at *; linarith
  · have := s₁.2.2 n₁; have := s₂.1 p₂; rw [h] at *; linarith
  · have := s₁.2.1 z₁0; have := s₂.2.2 n₂; rw [h] at *; linarith
  · have e := h
    rw [hEq ⟨show (0 : ℝ) ≤ z₁.im from z₁0.ge, h₁⟩,
      hEq ⟨show (0 : ℝ) ≤ z₂.im from z₂0.ge, h₂⟩] at e
    exact hinjR ⟨h₁, z₁0⟩ ⟨h₂, z₂0⟩ e
  · have := s₁.2.1 z₁0; have := s₂.1 p₂; rw [h] at *; linarith
  · have := s₁.1 p₁; have := s₂.2.2 n₂; rw [h] at *; linarith
  · have := s₁.1 p₁; have := s₂.2.1 z₂0; rw [h] at *; linarith
  · have e := h
    rw [hEq ⟨show (0 : ℝ) ≤ z₁.im from p₁.le, h₁⟩,
      hEq ⟨show (0 : ℝ) ≤ z₂.im from p₂.le, h₂⟩] at e
    exact hinjH ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ e

/-- **The Koebe step at a boundary point** (IG.tex 3594-3597). -/
theorem koebe_boundary {f : ℂ → ℂ} {a r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (H ∩ ball (a : ℂ) r))
    (hc : ContinuousOn f (Hbar ∩ ball (a : ℂ) r))
    (hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (f z).im = 0)
    (hmapH : MapsTo f (H ∩ ball (a : ℂ) r) H) (hinjH : InjOn f (H ∩ ball (a : ℂ) r))
    (hinjR : InjOn f {z | z ∈ ball (a : ℂ) r ∧ z.im = 0})
    {K : Set ℂ} (hKne : K.Nonempty) (hKH : ∀ w ∈ K, 0 ≤ w.im)
    (hK : ∀ z ∈ Hbar ∩ ball (a : ℂ) r, f z ∉ K) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (a : ℂ) r) ∧ EqOn G f (Hbar ∩ ball (a : ℂ) r) ∧
      QuantumZipper.CA.Koebe.koebeCovConst * r * ‖deriv G a‖ ≤ infDist (f a) K := by
  obtain ⟨G, hGd, hEq, hconj⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  have hinj := injOn_reflect hEq hconj hreal hmapH hinjH hinjR
  refine ⟨G, hGd, hEq, ?_⟩
  have h1 := QuantumZipper.CA.Koebe.koebeCovConst_mul_le_infDist hr hGd hinj
  have ha : (a : ℂ) ∈ Hbar ∩ ball (a : ℂ) r :=
    ⟨show (0 : ℝ) ≤ (a : ℂ).im by simp, mem_ball_self hr⟩
  rw [hEq ha] at h1
  refine h1.trans (infDist_le_infDist_of_subset ?_ hKne)
  rintro w hw ⟨z, hz, rfl⟩
  rcases le_or_gt 0 z.im with h0 | h0
  · rw [hEq ⟨h0, hz⟩] at hw
    exact hK z ⟨h0, hz⟩ hw
  · have := (im_reflect hEq hconj hreal hmapH hz).2.2 h0
    linarith [hKH _ hw]

end IGBlueprint.Lib.N9_2Koebe
