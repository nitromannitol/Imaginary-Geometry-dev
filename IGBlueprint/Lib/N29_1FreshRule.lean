import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.S27Common

/-!
# Node 29.1, (C1) at fresh contacts: the rule of 27.5

The application of 27.5 to the sheets of `N29_1Fresh`. It is kept apart from the other facts of
that file, so that their users do not import the root file of 27.5.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- **27.5 at the fresh contacts of a conic pair.** -/
theorem ae_localRule {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s →
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  have := hg.2.1
  have hflow : flowing p.q := ⟨hp.1, hq⟩
  have H : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
    n27_5 P p.q (sheetWin bN.1) (Background.plane p.r) (Background.plane p.r) p p
      (sheetAt bN.1 bN.2) (sheetAt bN.1 bN.2) (θ 0) (θ 1) h h (fun x => γ x 0) (fun x => γ x 1)
      hflow hg.2.1 (onSheet_conic hp hg 0 bN.1 bN.2) (onSheet_conic hp hg 1 bN.1 bN.2)
      (fun _ => univ) (typical_univ p.q)
  filter_upwards [H, ae_sample_shift hp hg (ae_logProps hp hq)] with x hx hS
  intro i j s t hst hfa hfb
  obtain ⟨e₀, he₀, k₀, hk₀⟩ := hS 0
  obtain ⟨e₁, he₁, k₁, hk₁⟩ := hS 1
  set w := (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s
  have hw0 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 0) s := by
    simp only [w, hk₀]
    exact exp_logLine he₀ k₀ i p (θ 0) s
  have hw1 : Complex.exp w = Ray.atPoint ⊤ 0 (γ x 1) t := by
    rw [hst]
    simp only [hk₁]
    exact exp_logLine he₁ k₁ j p (θ 1) t
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  obtain ⟨b, N, hmem, hlog⟩ := exists_sheet hne
  have hR := hx (b, N) rfl i j s t
  simp only [show (sheetAt b N).z = 0 from rfl, fromRay_plane] at hR
  refine ⟨sheetWin b, _, hR ⟨hfa, hfb, ?_⟩ ?_ ?_ ?_⟩
  · show Complex.exp w + 0 = Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t) + 0
    rw [hst]
  · show Complex.exp w + 0 ∈ _
    rw [add_zero]
    exact hmem
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 0) s) =
      deck i (Ray.logPath (around (Background.plane p.r).U 0) (γ x 0) s)
    rw [← hw0, hlog]
    show w = deck i (Ray.logPath (around ⊤ 0) (γ x 0) s)
    rw [around_top_zero]
    rfl
  · show sheetLog b N (Ray.atPoint ⊤ 0 (γ x 1) t) =
      deck j (Ray.logPath (around (Background.plane p.r).U 0) (γ x 1) t)
    rw [← hw1, hlog, hst]
    show _ = deck j (Ray.logPath (around ⊤ 0) (γ x 1) t)
    rw [around_top_zero]
    rfl

end IGBlueprint.Lib.N29_1
