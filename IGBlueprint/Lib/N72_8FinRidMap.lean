import IGBlueprint.Lib.N72_8FinGoiDefs
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N47_2FinLawBr
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Node 72.8, `Goi.TwinStep`: the map between the planes of two strands

`φ₁`, `φ₂` are conformal on discs about `p₁`, `p₂` with `φ₁ p₁ = φ₂ p₂`. `exists_map`: near `p₁` there is a conformal map `Ψ` with `φ₂ ∘ Ψ = φ₁`, and it carries the field of the
second strand to that of the first one, when both are one field `g` read in the two charts with one angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib

variable {k c : ℝ} {W : Window} {g : Fld W} {h₁ h₂ : HField} {φ₁ φ₂ : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ} {p₁ p₂ : ℂ} {ρ₁ ρ₂ : ℝ}

theorem ball_pts (p : ℂ) (r : ℝ) : points (win (ball p r)) = ball p r := isOpen_ball.interior_eq

theorem ball_le {p q : ℂ} {r s : ℝ} (h : ball p r ⊆ ball q s) : win (ball p r) ≤ win (ball q s) := by
  show points _ ⊆ points _; rw [ball_pts, ball_pts]; exact h

theorem ball_up {p : ℂ} {r : ℝ} (h : ball p r ⊆ H) : win (ball p r) ≤ hWin := by
  show points _ ⊆ points hWin; rw [ball_pts]; exact h

/-- **The map between the planes of two strands.** -/
theorem exists_map (h01 : 0 < ρ₁) (h02 : 0 < ρ₂) (up₁ : ball p₁ ρ₁ ⊆ H) (up₂ : ball p₂ ρ₂ ⊆ H) (d₁ : DifferentiableOn ℂ φ₁ (ball p₁ ρ₁)) (d₂ : DifferentiableOn ℂ φ₂ (ball p₂ ρ₂))
    (i₁ : InjOn φ₁ (ball p₁ ρ₁)) (i₂ : InjOn φ₂ (ball p₂ ρ₂)) (m₁ : MapsTo φ₁ (ball p₁ ρ₁) (points W)) (m₂ : MapsTo φ₂ (ball p₂ ρ₂) (points W)) (l₁ : Lift (ball p₁ ρ₁) φ₁ a₁)
    (l₂ : Lift (ball p₂ ρ₂) φ₂ a₂) (f₁ : restrictField (win (ball p₁ ρ₁)) h₁ = shift (coordField (win (ball p₁ ρ₁)) φ₁ a₁ (chi k) g) c)
    (f₂ : restrictField (win (ball p₂ ρ₂)) h₂ = shift (coordField (win (ball p₂ ρ₂)) φ₂ a₂ (chi k) g) c) (hp : φ₁ p₁ = φ₂ p₂) :
    ∃ δ > 0, δ ≤ ρ₁ ∧ ∃ (Ψ : ℂ → ℂ) (α : ℂ → ℝ), DifferentiableOn ℂ Ψ (ball p₁ δ) ∧ InjOn Ψ (ball p₁ δ) ∧ MapsTo Ψ (ball p₁ δ) (ball p₂ ρ₂) ∧ (∀ z ∈ ball p₁ δ, φ₂ (Ψ z) = φ₁ z) ∧
      Ψ p₁ = p₂ ∧ Lift (ball p₁ δ) Ψ α ∧ restrictField (win (ball p₁ δ)) h₁ = coordField (win (ball p₁ δ)) Ψ α (chi k) h₂ := by
  set O := φ₂ '' ball p₂ ρ₂ with hO
  have hOo : IsOpen O := QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_ball d₂ i₂ subset_rfl isOpen_ball
  have hc : ContinuousAt φ₁ p₁ := (d₁.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self h01))).continuousAt
  obtain ⟨δ₁, hδ₁, e₁⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (hOo.mem_nhds (show φ₁ p₁ ∈ O from ⟨p₂, mem_ball_self h02, hp.symm⟩)))
  set δ := min δ₁ ρ₁ with hδd
  have hδ : 0 < δ := lt_min hδ₁ h01
  have hsub : ball p₁ δ ⊆ ball p₁ ρ₁ := ball_subset_ball (min_le_right _ _)
  set G := Function.invFunOn φ₂ (ball p₂ ρ₂) with hG
  set Ψ : ℂ → ℂ := fun z => G (φ₁ z) with hΨ
  have hin : ∀ z ∈ ball p₁ δ, φ₁ z ∈ O := fun z hz => e₁ z (ball_subset_ball (min_le_left _ _) hz)
  have hm : MapsTo Ψ (ball p₁ δ) (ball p₂ ρ₂) := fun z hz => Function.invFunOn_mem (hin z hz)
  have he : ∀ z ∈ ball p₁ δ, φ₂ (Ψ z) = φ₁ z := fun z hz => Function.invFunOn_eq (hin z hz)
  have hd : ∀ z ∈ ball p₁ δ, HasDerivAt Ψ (deriv φ₁ z / deriv φ₂ (Ψ z)) z := fun z hz => by
    have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball d₂ i₂ (hm hz)
    rw [he z hz] at h1
    have h2 := h1.comp z (d₁.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    rwa [mul_comm, ← div_eq_mul_inv] at h2
  have hdo : DifferentiableOn ℂ Ψ (ball p₁ δ) := fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hi : InjOn Ψ (ball p₁ δ) := fun z hz w hw e => i₁ (hsub hz) (hsub hw) (by rw [← he z hz, ← he w hw, e])
  have hp0 : Ψ p₁ = p₂ := i₂ (hm (mem_ball_self hδ)) (mem_ball_self h02) ((he _ (mem_ball_self hδ)).trans hp)
  have hl : Lift (ball p₁ δ) Ψ (fun z => a₁ z - a₂ (Ψ z)) := by
    refine ⟨(l₁.1.mono hsub).sub (l₂.1.comp hdo.continuousOn hm), fun z hz => ?_⟩
    rw [(hd z hz).deriv]
    exact N47_2FinLaw.argDiv (l₁.2 z (hsub hz)) (l₂.2 _ (hm hz))
  refine ⟨δ, hδ, min_le_right _ _, Ψ, _, hdo, hi, hm, he, hp0, hl, ?_⟩
  -- the fields
  have w1 := ball_le hsub
  have hm' : MapsTo Ψ (points (win (ball p₁ δ))) (points (win (ball p₂ ρ₂))) := by rw [ball_pts, ball_pts]; exact hm
  have hcα : ContinuousOn (fun z => -chi k * (a₁ z - a₂ (Ψ z))) (points (win (ball p₁ δ))) := by rw [ball_pts]; exact continuousOn_const.mul hl.1
  have e1 : coordField (win (ball p₁ δ)) Ψ (fun z => a₁ z - a₂ (Ψ z)) (chi k) h₂ =
      pullAdd (win (ball p₁ δ)) Ψ (fun z => -chi k * (a₁ z - a₂ (Ψ z))) (restrictField (win (ball p₂ ρ₂)) h₂) :=
    (N25_6Fin.pullAdd_restr (by rw [ball_pts]; exact hdo) (by rw [ball_pts]; exact hi) hm' (ball_up up₂) hcα h₂).symm
  have e2 : coordField (win (ball p₁ δ)) Ψ (fun z => a₁ z - a₂ (Ψ z)) (chi k) (coordField (win (ball p₂ ρ₂)) φ₂ a₂ (chi k) g) = coordField (win (ball p₁ δ)) φ₁ a₁ (chi k) g :=
    N14_1.coordField_comp_on (chi k) (by rw [ball_pts]; exact d₂) (by rw [ball_pts]; exact i₂) (by rw [ball_pts]; exact m₂) (by rw [ball_pts]; exact l₂.1)
      (by rw [ball_pts]; exact hdo) (by rw [ball_pts]; exact hi) hm' (by rw [ball_pts]; exact hl.1) (by rw [ball_pts]; exact he) (fun z _ => by show a₂ (Ψ z) + (a₁ z - a₂ (Ψ z)) = a₁ z; ring) g
  rw [e1, f₂, N21_2.pullAdd_shift_window (by rw [ball_pts]; exact hdo) (by rw [ball_pts]; exact hi) hm' hcα, ← N21_2.restrictField_trans w1 (ball_up up₁) h₁, f₁, N21_2.restrict_shift w1]
  congr 1
  refine Eq.trans ?_ e2.symm
  exact N21_2.restrictField_pullAdd w1 (by rw [ball_pts]; exact d₁) (by rw [ball_pts]; exact i₁) (by rw [ball_pts]; exact m₁) (by rw [ball_pts]; exact continuousOn_const.mul l₁.1) g

/-- **The clock of a path on an injective path.** -/
theorem exists_clock_on {E : Type} [TopologicalSpace E] [T2Space E] {r γ : ℝ → E} {a b T T' : ℝ} (hab : a ≤ b) (hr : ContinuousOn r (Icc T T')) (hi : InjOn r (Icc T T'))
    (hγ : ContinuousOn γ (Icc a b)) (hγi : InjOn γ (Icc a b)) (hm : ∀ s ∈ Icc a b, γ s ∈ r '' Icc T T') (h1 : r T' = γ b) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc a b) ∧ StrictMonoOn κ (Icc a b) ∧ κ b = T' ∧ ∀ s ∈ Icc a b, κ s ∈ Icc T T' ∧ r (κ s) = γ s := by
  have hTT : T ≤ T' := by obtain ⟨t, ht, -⟩ := hm a ⟨le_rfl, hab⟩; exact ht.1.trans ht.2
  set κ : ℝ → ℝ := fun s => Function.invFunOn r (Icc T T') (γ s) with hκ
  have k1 : ∀ s ∈ Icc a b, κ s ∈ Icc T T' ∧ r (κ s) = γ s := fun s hs => ⟨Function.invFunOn_mem (hm s hs), Function.invFunOn_eq (hm s hs)⟩
  have k2 : ContinuousOn κ (Icc a b) := (N66_1Fin.cont_inv isCompact_Icc hr hi).comp hγ hm
  have k3 : κ b = T' := hi (k1 b ⟨hab, le_rfl⟩).1 ⟨hTT, le_rfl⟩ ((k1 b ⟨hab, le_rfl⟩).2.trans h1.symm)
  have k4 : InjOn κ (Icc a b) := fun s hs s' hs' e => hγi hs hs' (by rw [← (k1 s hs).2, ← (k1 s' hs').2, e])
  refine ⟨κ, k2, ?_, k3, k1⟩
  rcases hab.eq_or_lt with rfl | hlt
  · intro s hs s' hs' hss
    exact absurd (hs'.2.trans hs.1) (not_le.2 hss)
  rcases k2.strictMonoOn_of_injOn_Icc' hab k4 with h2 | h2
  · exact h2
  · have := h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlt
    rw [k3] at this
    exact absurd (k1 a ⟨le_rfl, hab⟩).1.2 (not_le.2 this)

end IGBlueprint.Lib.N72_8Fin.Rid
