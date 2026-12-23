import IGBlueprint.Lib.N34_4BounceFresh
import IGBlueprint.Lib.N31_7FinWorld

/-!
# Node 34.4, B3: `bounce_fresh` from the facts of the two samples

The statement of the root's `bounce_fresh`, with `RaySampleGood`, `PairOrder`, `PairDir` written out.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P5
open IGBlueprint.Lib.N28_2Fin (ratC neg Co)
open IGBlueprint.Lib.N28_4Fin (sd pass Nice)
open IGBlueprint.Lib.N32_1Fin (World pth)

theorem fresh_of_world (frames : FrameCuts) {k : ℝ} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
    {h₁ h₂ : PlaneField}
    (W₁ : World k (N32_1Fin.rays F (π/2) h₁) (N32_1Fin.rays F (-π/2) h₁) S)
    (W₂ : World k (N32_1Fin.rays F (π/2) h₂) (N32_1Fin.rays F (-π/2) h₂) S)
    (L₁ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, π/2) →
      PairLand Kn k h₁ (pass (pth (N32_1Fin.rays F θ h₁) a)) (pass (pth (N32_1Fin.rays F (π/2) h₁) u)))
    (L₁n : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, -π/2) →
      PairLand Kn k h₁ (pass (pth (N32_1Fin.rays F θ h₁) a)) (pass (pth (N32_1Fin.rays F (-π/2) h₁) u)))
    (L₂ : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, π/2) →
      PairLand Kn k h₂ (pass (pth (N32_1Fin.rays F θ h₂) a)) (pass (pth (N32_1Fin.rays F (π/2) h₂) u)))
    (L₂n : ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, -π/2) →
      PairLand Kn k h₂ (pass (pth (N32_1Fin.rays F θ h₂) a)) (pass (pth (N32_1Fin.rays F (-π/2) h₂) u)))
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
    {W : Window} (hW : ∃ n : ℤ, restrictField W h₂ = shift (restrictField W h₁) (n * period k))
    {cu av : ℂ} (hcu : cu ∈ S) (hav : av ∈ S) {θ : ℝ}
    (hθ : θ = π/2 ∨ θ = -π/2) {θ' : ℝ} (hθ' : θ' = π/2 ∨ θ' = -π/2) (hne' : (av, θ) ≠ (cu, θ')) {sc tc r₁' r₂' : ℝ}
    (hp' : ∃ σ : Iic sc ≃o Iic tc, ∀ r : Iic sc,
      pth (N32_1Fin.rays F θ' h₂) cu (σ r) = pth (N32_1Fin.rays F θ' h₁) cu r)
    (hfx : ∀ r < sc, pth (N32_1Fin.rays F θ' h₁) cu sc ∉ (pass (pth (N32_1Fin.rays F θ' h₁) cu)).earlier r)
    (hpair : pth (N32_1Fin.rays F θ h₁) av r₁' = pth (N32_1Fin.rays F θ' h₁) cu sc ∧
      (∃ ε > 0, ∃ σw : ℝ ≃o ℝ, σw r₁' = r₂' ∧ ∀ r, |r - r₁'| < ε →
        pth (N32_1Fin.rays F θ h₂) av (σw r) = pth (N32_1Fin.rays F θ h₁) av r) ∧
      (∀ r < r₁', pth (N32_1Fin.rays F θ h₁) av r₁' ∉ (pass (pth (N32_1Fin.rays F θ h₁) av)).earlier r) ∧
      (∀ r < r₂', pth (N32_1Fin.rays F θ h₂) av r₂' ∉ (pass (pth (N32_1Fin.rays F θ h₂) av)).earlier r) ∧
      (∃ (f : Flattening) (d : Side), f.straight (pass (pth (N32_1Fin.rays F θ h₁) av)) r₁' ∧
        (∀ᶠ p in 𝓝 (pth (N32_1Fin.rays F θ h₁) av r₁'), 0 < d.sign * (f.F p).im → p ∈ points W) ∧
        ∀ᶠ r in 𝓝 sc, 0 ≤ d.sign * (f.F (pth (N32_1Fin.rays F θ' h₁) cu r)).im) ∧
      ¬ Co (neg (pth (N32_1Fin.rays F θ h₁) av)) (neg (pth (N32_1Fin.rays F θ' h₁) cu)) (-r₁') (-sc)) :
    ∃ s' > sc, ∃ t' > tc, ∃ σ' : Iic s' ≃o Iic t', ∀ r : Iic s',
      pth (N32_1Fin.rays F θ' h₂) cu (σ' r) = pth (N32_1Fin.rays F θ' h₁) cu r := by
  obtain ⟨n, hW⟩ := hW
  obtain ⟨hm, hg, hfa, hfa2, ⟨f, d, hs, hWc, side⟩, hin⟩ := hpair
  have θm : ∀ {φ : ℝ}, φ = π/2 ∨ φ = -π/2 → φ ∈ ({π/2, -π/2} : Set ℝ) := fun h => by
    rcases h with rfl | rfl <;> simp
  have nice : ∀ {h : PlaneField}, World k (N32_1Fin.rays F (π/2) h) (N32_1Fin.rays F (-π/2) h) S → ∀ {φ : ℝ},
      φ = π/2 ∨ φ = -π/2 → ∀ u ∈ S, Nice (N32_1Fin.rays F φ h u) := by
    intro h Wd φ hφ u hu
    rcases hφ with rfl | rfl
    exacts [Wd.nL u hu, Wd.nR u hu]
  have cont : ∀ {h : PlaneField}, World k (N32_1Fin.rays F (π/2) h) (N32_1Fin.rays F (-π/2) h) S → ∀ {φ : ℝ},
      φ = π/2 ∨ φ = -π/2 → ∀ u ∈ S, Continuous (pth (N32_1Fin.rays F φ h) u) := fun Wd _ hφ u hu =>
    (nice Wd hφ u hu).cont.add continuous_const
  have arc : ∀ {h : PlaneField}, World k (N32_1Fin.rays F (π/2) h) (N32_1Fin.rays F (-π/2) h) S → ∀ {φ : ℝ},
      φ = π/2 ∨ φ = -π/2 → ∀ u ∈ S, ∀ t, N28_2Fin.LocArc (pth (N32_1Fin.rays F φ h) u) t := fun Wd _ hφ u hu t =>
    locArc_pos (nice Wd hφ u hu) u t
  have mem : ∀ (h : PlaneField) {φ : ℝ}, φ = π/2 ∨ φ = -π/2 →
      N32_1Fin.rays F φ h = N32_1Fin.rays F (π/2) h ∨ N32_1Fin.rays F φ h = N32_1Fin.rays F (-π/2) h := by
    intro h φ hφ
    rcases hφ with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  -- the second sample at the contact
  obtain ⟨σ, hσ⟩ := hp'
  obtain ⟨σg, σgs, σgv⟩ := past_extend σ
  have past : ∀ r ≤ sc, pth (N32_1Fin.rays F θ' h₂) cu (σg r) = pth (N32_1Fin.rays F θ' h₁) cu r := fun r hr => by
    rw [σgv r hr]
    exact hσ ⟨r, hr⟩
  have meet₂ : pth (N32_1Fin.rays F θ h₂) av r₂' = pth (N32_1Fin.rays F θ' h₂) cu tc := by
    obtain ⟨ε, ε0, σw, σr, germ⟩ := hg
    rw [← σr, germ r₁' (by simpa using ε0), hm, ← σgs, past sc le_rfl]
  have hfx2 : ∀ r < tc, pth (N32_1Fin.rays F θ' h₂) cu tc ∉ (pass (pth (N32_1Fin.rays F θ' h₂) cu)).earlier r := by
    intro r hr h
    have σsi : σg.symm tc = sc := by rw [← σgs, σg.symm_apply_apply]
    have r' : σg.symm r < sc := σsi ▸ σg.symm.strictMono hr
    refine hfx _ r' ?_
    have e1 : pth (N32_1Fin.rays F θ' h₂) cu tc = pth (N32_1Fin.rays F θ' h₁) cu sc := by
      rw [← σgs, past sc le_rfl]
    rw [e1] at h
    refine closure_mono ?_ h
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    refine ⟨σg.symm v, ⟨hv, σg.symm.monotone hv'⟩, ?_⟩
    have vs : σg.symm v ≤ sc := (σg.symm.monotone hv').trans r'.le
    have := past _ vs
    rw [σg.apply_symm_apply] at this
    exact this.symm
  -- the rules
  have rule : ((∀ s t, pth (N32_1Fin.rays F θ' h₁) cu s = pth (N32_1Fin.rays F θ h₁) av t →
        ¬ Co (pth (N32_1Fin.rays F θ' h₁) cu) (pth (N32_1Fin.rays F θ h₁) av) s t) ∧
      (∀ s t, pth (N32_1Fin.rays F θ' h₂) cu s = pth (N32_1Fin.rays F θ h₂) av t →
        ¬ Co (pth (N32_1Fin.rays F θ' h₂) cu) (pth (N32_1Fin.rays F θ h₂) av) s t)) ∨
      ((∀ s t, pth (N32_1Fin.rays F θ' h₁) cu s = pth (N32_1Fin.rays F θ h₁) av t →
        N28_4Fin.CR (pth (N32_1Fin.rays F θ' h₁) cu) (pth (N32_1Fin.rays F θ h₁) av) s t) ∧
      (∀ s t, pth (N32_1Fin.rays F θ' h₂) cu s = pth (N32_1Fin.rays F θ h₂) av t →
        N28_4Fin.CR (pth (N32_1Fin.rays F θ' h₂) cu) (pth (N32_1Fin.rays F θ h₂) av) s t) ∧
      N28_4Fin.CR (pth (N32_1Fin.rays F θ h₂) av) (pth (N32_1Fin.rays F θ' h₂) cu) r₂' tc) := by
    rcases hθ with rfl | rfl <;> rcases hθ' with rfl | rfl
    · exact Or.inr ⟨fun s t e => W₁.cL cu hcu av hav s t e, fun s t e => W₂.cL cu hcu av hav s t e,
        W₂.cL av hav cu hcu _ _ meet₂⟩
    · exact Or.inl ⟨fun s t e => (W₁.oR cu hcu av hav s t e).out, fun s t e => (W₂.oR cu hcu av hav s t e).out⟩
    · exact Or.inl ⟨fun s t e => (W₁.oL cu hcu av hav s t e).out, fun s t e => (W₂.oL cu hcu av hav s t e).out⟩
    · exact Or.inr ⟨fun s t e => W₁.cR cu hcu av hav s t e, fun s t e => W₂.cR cu hcu av hav s t e,
        W₂.cR av hav cu hcu _ _ meet₂⟩
  have L1 : PairLand Kn k h₁ (pass (pth (N32_1Fin.rays F θ h₁) av)) (pass (pth (N32_1Fin.rays F θ' h₁) cu)) := by
    rcases hθ' with rfl | rfl
    exacts [L₁ θ (θm hθ) av hav cu hcu hne', L₁n θ (θm hθ) av hav cu hcu hne']
  have L2 : PairLand Kn k h₂ (pass (pth (N32_1Fin.rays F θ h₂) av)) (pass (pth (N32_1Fin.rays F θ' h₂) cu)) := by
    rcases hθ' with rfl | rfl
    exacts [L₂ θ (θm hθ) av hav cu hcu hne', L₂n θ (θm hθ) av hav cu hcu hne']
  exact fresh_beyond frames W₁.flow (cont W₁ hθ av hav) (cont W₂ hθ av hav) (cont W₁ hθ' cu hcu)
    (cont W₂ hθ' cu hcu) L1 L2 hW ⟨σ, hσ⟩ hg hm (arc W₁ hθ' cu hcu sc) (arc W₁ hθ av hav r₁') (arc W₂ hθ' cu hcu tc)
    (arc W₂ hθ av hav r₂') hfx hfa hfa2 hfx2
    (O₁ θ (θm hθ) θ' (θm hθ') av hav cu hcu hne' sc r₁' hm hfx hfa)
    (O₂ θ (θm hθ) θ' (θm hθ') av hav cu hcu hne' tc r₂' meet₂ hfx2 hfa2)
    (Q₁ θ (θm hθ) θ' (θm hθ') av hav cu hcu hne') (Q₂ θ (θm hθ) θ' (θm hθ') av hav cu hcu hne')
    (fun s t e => norev_of W₁ (mem h₁ hθ') (mem h₁ hθ) hcu hav e)
    (fun s t e => norev_of W₂ (mem h₂ hθ') (mem h₂ hθ) hcu hav e)
    (norev_of W₁ (mem h₁ hθ) (mem h₁ hθ') hav hcu hm) (norev_of W₂ (mem h₂ hθ) (mem h₂ hθ') hav hcu meet₂)
    rule f d hs hWc side hin

end IGBlueprint.Lib.N34_4
