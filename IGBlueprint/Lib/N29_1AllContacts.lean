import IGBlueprint.Lib.N29_1Contact
import IGBlueprint.Lib.N29_1FreshRule
import IGBlueprint.S28Returns

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Given the earlier two-visit rule in 28.2, the same countable sheet argument covers all
contacts in the touching regime. This includes visits that are not physically fresh. -/
theorem ae_localRule_of_return_node {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t := by
  have H : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
    (n28_2 p hp hq hc).2 (Background.plane p.r) P θ h γ hg (sheetWin bN.1) (sheetAt bN.1 bN.2)
      le_top rfl (sheetAt_over bN.1 bN.2) (fun _ => univ) (typical_univ p.q)
  filter_upwards [H, ae_sample_shift hp hg (ae_logProps hp hq), ae_isLine' hp hq hg] with x hx hS hL
  intro i j s t hst
  have hLa := hL 0 (θ 0) i
  have hLb := hL 1 (θ 1) j
  have hfa := project_localArc_of_logSecants hLa.1 (properLine_of_isLine hLa) rfl (0 : ℂ) s
  have hfb := project_localArc_of_logSecants hLb.1 (properLine_of_isLine hLb) rfl (0 : ℂ) t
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
  have hR := hx (b, N) i j s t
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
