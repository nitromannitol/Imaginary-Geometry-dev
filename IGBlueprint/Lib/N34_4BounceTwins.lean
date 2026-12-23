import IGBlueprint.Lib.N34_4BounceWorld
import IGBlueprint.Lib.N34_4BounceWall
import IGBlueprint.Lib.N34_4FrameCuts

/-!
# Node 34.4, B3: at a contact with a wall the two samples go on together

`bounce_twins` of the node's root. The words `PastEq`, `Beyond`, `SameOn`, `PairOrder`, `PairDir` of the root are
written out here, so this module defines no name of its own that the root or a supplier of those hypotheses defines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC neg Co)
open IGBlueprint.Lib.N28_4Fin (sd pass)
open IGBlueprint.Lib.N32_1Fin (World pth)

/-- B3. The wall is the ray of angle `θ` from `z`, the path the ray of angle π/2 from `u`, and `s` a time at which it
meets the wall. -/
theorem bounce_twins {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
    {h₁ h₂ : PlaneField}
    (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂)
    (O₁ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') → ∀ p q : ℝ,
      pth (N32_1Fin.rays F θ h₁) a q = pth (N32_1Fin.rays F θ' h₁) u p →
      (∀ r < p, pth (N32_1Fin.rays F θ' h₁) u p ∉ (pass (pth (N32_1Fin.rays F θ' h₁) u)).earlier r) →
      (∀ r < q, pth (N32_1Fin.rays F θ h₁) a q ∉ (pass (pth (N32_1Fin.rays F θ h₁) a)).earlier r) →
      ∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η), ∀ ρ' ∈ Icc (q - η) (q + η),
        pth (N32_1Fin.rays F θ' h₁) u r = pth (N32_1Fin.rays F θ h₁) a ρ →
        pth (N32_1Fin.rays F θ' h₁) u r' = pth (N32_1Fin.rays F θ h₁) a ρ' → r < r' → ρ < ρ')
    (O₂ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') → ∀ p q : ℝ,
      pth (N32_1Fin.rays F θ h₂) a q = pth (N32_1Fin.rays F θ' h₂) u p →
      (∀ r < p, pth (N32_1Fin.rays F θ' h₂) u p ∉ (pass (pth (N32_1Fin.rays F θ' h₂) u)).earlier r) →
      (∀ r < q, pth (N32_1Fin.rays F θ h₂) a q ∉ (pass (pth (N32_1Fin.rays F θ h₂) a)).earlier r) →
      ∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η), ∀ ρ' ∈ Icc (q - η) (q + η),
        pth (N32_1Fin.rays F θ' h₂) u r = pth (N32_1Fin.rays F θ h₂) a ρ →
        pth (N32_1Fin.rays F θ' h₂) u r' = pth (N32_1Fin.rays F θ h₂) a ρ' → r < r' → ρ < ρ')
    (Q₁ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') →
      ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ,
      Frm D₀ (pass (pth (N32_1Fin.rays F θ h₁) a)) (pass (pth (N32_1Fin.rays F θ' h₁) u)) s₀ s₁ t₀ t₁ →
      ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, pth (N32_1Fin.rays F θ h₁) a s' = pth (N32_1Fin.rays F θ' h₁) u t' →
      (∀ v ∈ Ioo (t₀ : ℝ) t', pth (N32_1Fin.rays F θ' h₁) u v ∉ pth (N32_1Fin.rays F θ h₁) a '' Icc (s₀ : ℝ) s₁) →
      ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (pth (N32_1Fin.rays F θ' h₁) u t') δ → ∀ N ∈ Kn,
        ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
        Lands D (pth (N32_1Fin.rays F θ h₁) a '' Ioc (s₀ : ℝ) s₁ ∪
            pth (N32_1Fin.rays F θ' h₁) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h₁) u) t' χ →
        Ahead D (pth (N32_1Fin.rays F θ h₁) a '' Ioc (s₀ : ℝ) s₁ ∪
            pth (N32_1Fin.rays F θ' h₁) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h₁) u) t' χ
          (pth (N32_1Fin.rays F θ h₁) a) s')
    (Q₂ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') →
      ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ,
      Frm D₀ (pass (pth (N32_1Fin.rays F θ h₂) a)) (pass (pth (N32_1Fin.rays F θ' h₂) u)) s₀ s₁ t₀ t₁ →
      ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, pth (N32_1Fin.rays F θ h₂) a s' = pth (N32_1Fin.rays F θ' h₂) u t' →
      (∀ v ∈ Ioo (t₀ : ℝ) t', pth (N32_1Fin.rays F θ' h₂) u v ∉ pth (N32_1Fin.rays F θ h₂) a '' Icc (s₀ : ℝ) s₁) →
      ∃ δ > 0, ∀ D ∈ regions, D ⊆ ball (pth (N32_1Fin.rays F θ' h₂) u t') δ → ∀ N ∈ Kn,
        ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
        Lands D (pth (N32_1Fin.rays F θ h₂) a '' Ioc (s₀ : ℝ) s₁ ∪
            pth (N32_1Fin.rays F θ' h₂) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h₂) u) t' χ →
        Ahead D (pth (N32_1Fin.rays F θ h₂) a '' Ioc (s₀ : ℝ) s₁ ∪
            pth (N32_1Fin.rays F θ' h₂) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h₂) u) t' χ
          (pth (N32_1Fin.rays F θ h₂) a) s')
    (hS : dyadicSeeds ⊤ ⊆ S)
    {W : Window} (hW : ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k))
    {u z : ℂ} (hu : u ∈ S) (hz : z ∈ S) {θ : ℝ}
    (hθ : θ = π/2 ∨ θ = -π/2) (hne : (z, θ) ≠ (u, π/2)) {s t r₁ r₂ : ℝ}
    (hp : ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s,
      pth (N32_1Fin.rays F (π/2) h₂) u (σ r) = pth (N32_1Fin.rays F (π/2) h₁) u r)
    (hc : pth (N32_1Fin.rays F θ h₁) z r₁ = pth (N32_1Fin.rays F (π/2) h₁) u s)
    (hwall : ∃ ε > 0, ∃ σ : ℝ ≃o ℝ, σ r₁ = r₂ ∧ ∀ r, |r - r₁| < ε →
      pth (N32_1Fin.rays F θ h₂) z (σ r) = pth (N32_1Fin.rays F θ h₁) z r)
    (hside : ∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) z)) r₁ ∧
      (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) z r₁), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
      ∀ᶠ r in 𝓝 s, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F (π/2) h₁) u r)).im)
    (hin : ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) z)) (neg (pth (N32_1Fin.rays F (π/2) h₁) u)) (-r₁) (-s)) :
    ∃ s' > s, ∃ t' > t, ∃ σ : Iic s' ≃o Iic t', ∀ r : Iic s',
      pth (N32_1Fin.rays F (π/2) h₂) u (σ r) = pth (N32_1Fin.rays F (π/2) h₁) u r := by
  have frames : FrameCuts := by
    intro x w p q xc wc xa wa hm hfx hfw hoff hmono ε hε
    exact frame_cuts xc wc xa wa hm hfx hfw hoff hmono hε
  have hN : fieldCongr (sd k).r (restrictField W h₁) (restrictField W h₂) := by
    rw [N29_11Fin.sd_r hk]
    exact hW
  obtain ⟨f, d, hf, hfW, hfs⟩ := id hside
  -- a helper ray, fresh at the contact
  obtain ⟨cu, hcu, -, sc, tc, hp', hg, hfx, hback⟩ :=
    ray_helper_of hS A₁ A₂ hN hθ (Or.inl rfl) hu hz hp hc hf hfW hfs hin
  -- a helper wall, fresh at the contact
  obtain ⟨av, hav, hne', r₁', r₂', hpair⟩ := wall_helper_of A₁ A₂ hS hW hz hθ hc hwall hside hin hg hfx
    (fun cu hcu av hav hne sc tc r₁' r₂' hp' hfx hpair =>
      fresh_of_world frames A₁.world A₂.world A₁.land A₁.land_neg A₂.land A₂.land_neg O₁ O₂ Q₁ Q₂
        hW hcu hav hθ hθ (fun h => hne (congrArg Prod.fst h)) hp' hfx hpair)
  exact hback (fresh_of_world frames A₁.world A₂.world A₁.land A₁.land_neg A₂.land A₂.land_neg O₁ O₂ Q₁ Q₂
    hW hcu hav hθ (Or.inl rfl) hne' hp' hfx hpair)

end IGBlueprint.Lib.N34_4
