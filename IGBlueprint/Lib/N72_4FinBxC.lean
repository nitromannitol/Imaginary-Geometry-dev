import IGBlueprint.Lib.N72_4FinBxB
import IGBlueprint.Lib.N52_1FinHeiTop

/-!
# Node 72.4, `SeenStep`: small gate pairs at the contacts of a conic pair, with the field

`boxesF`: the proof is that of `N52_1Fin.boxes`. The field is that of one of countably many sheets of the logarithm, which marks both lines.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N52_1Fin (ae_sheet)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}

/-- One of countably many sheets marks both lines at a lifted contact. -/
theorem ae_sheet (hp : p.good) (hq : p.q < 4) (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ bN : Fin 2 × ℤ, ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).pairedAt
          ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t ∧
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).pos s ∈ points (sheetWin bN.1) ∧
        (sheetAt bN.1 bN.2).marked (Background.plane p.r).U (γ x 0) s i ∧
        (sheetAt bN.1 bN.2).marked (Background.plane p.r).U (γ x 1) t j := by
  filter_upwards [N28_4Fin.Rk.ae_sample_shift hp hg (N28_4Fin.Rk.ae_logProps hp hq), N28_4Fin.Rk.ae_isLine' hp hq hg] with x hS hL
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
  obtain ⟨b, N, hmem, hlog⟩ := exists_sheet (Complex.exp_ne_zero w)
  refine ⟨(b, N), ⟨hfa, hfb, ?_⟩, ?_, ?_, ?_⟩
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

/-- **Small gate pairs with the field at all contacts of two lifted conic lines.** -/
theorem boxesF (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ) (T : GatePair → Set HField) (hT : Typical p.q T) :
    ∀ᵐ x ∂P, ∀ (i j : ℤ) (s t : ℝ),
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      let A := a.project 0
      let B := b.project 0
      a.pos s = b.pos t → ∃ bN : Fin 2 × ℤ, A.pos s ∈ points (sheetWin bN.1) ∧
        (sheetAt bN.1 bN.2).marked (Background.plane p.r).U (γ x 0) s i ∧ (sheetAt bN.1 bN.2).marked (Background.plane p.r).U (γ x 1) t j ∧
        LocalRule p.q T ((sheetAt bN.1 bN.2).field (sheetWin bN.1) p (h x)) A B s t ∧
        BoxRuleF p.q T ((sheetAt bN.1 bN.2).field (sheetWin bN.1) p (h x)) A B s t := by
  have hflow : flowing p.q := ⟨hp.1, hq⟩
  have hg' : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ := hg
  have hA := ae_sheet hp hq hg'
  have : IsProbabilityMeasure P := hg'.2.1
  by_cases hc : p.ρ < avoid p.q
  · have H1 : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
      (N28_2Proof.n28_2 p hp hq hc).2 (Background.plane p.r) P θ h γ hg' (sheetWin bN.1) (sheetAt bN.1 bN.2)
        le_top rfl (sheetAt_over bN.1 bN.2) T hT
    have H2 : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
      pair_boxesF (@N22_1Fin.n22_1_of) (@N23_1Fin.n23_1) (@N27_5Closed.n27_5) hp hq hc
        (N28_2Closing.persistence_open hflow (N28_2Proof.cone_land hflow) (N28_2P9.gate_ahead hflow))
        (N27_5Cnl.conicalHelpers hflow) hg' (O := sheetWin bN.1) (l := sheetAt bN.1 bN.2)
        le_top rfl (sheetAt_over bN.1 bN.2) hT
    filter_upwards [hA, H1, H2] with x h1 h2 h3 i j s t a b A B hst
    obtain ⟨bN, k1, k2, k3, k4⟩ := h1 i j s t hst
    have r1 := h2 bN i j s t
    have r2 := h3 bN i j s t
    simp only [fromRay_plane] at r1 r2
    exact ⟨bN, k2, k3, k4, r1 k1 k2 k3 k4, r2 k1 k2 k3 k4⟩
  · have hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η :=
      (N23_1.ae_simple_lift_of_avoid hp hq (not_lt.1 hc)).mono fun e he => he.2.1
    have H1 : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
      N27_5Closed.n27_5 P p.q (sheetWin bN.1) (Background.plane p.r) (Background.plane p.r) p p
        (sheetAt bN.1 bN.2) (sheetAt bN.1 bN.2) (θ 0) (θ 1) h h (fun x => γ x 0) (fun x => γ x 1)
        hflow this (onSheet_conic hp hg' 0 bN.1 bN.2) (onSheet_conic hp hg' 1 bN.1 bN.2) T hT
    have H2 : ∀ᵐ x ∂P, ∀ bN : Fin 2 × ℤ, _ := ae_all_iff.2 fun bN : Fin 2 × ℤ =>
      fresh_boxesF hflow P (sheetWin bN.1) (Background.plane p.r) (Background.plane p.r) p p
        (sheetAt bN.1 bN.2) (sheetAt bN.1 bN.2) (θ 0) (θ 1) h h (fun x => γ x 0) (fun x => γ x 1)
        this (onSheet_conic hp hg' 0 bN.1 bN.2) (onSheet_conic hp hg' 1 bN.1 bN.2) T hT
    filter_upwards [hA, H1, H2, N28_4Fin.Rk.ae_projected_fresh_of_injective_tips hp hq hg' hinj] with x h1 h2 h3 h4 i j s t a b A B hst
    obtain ⟨bN, k1, k2, k3, k4⟩ := h1 i j s t hst
    have r1 := h2 bN rfl i j s t
    have r2 := h3 bN rfl i j s t
    simp only [show (sheetAt bN.1 bN.2).z = 0 from rfl, fromRay_plane] at r1 r2
    have hf : (a.project 0).freshAt (b.project 0) s t := ⟨h4 0 i s, h4 1 j t, k1.2.2⟩
    exact ⟨bN, k2, k3, k4, r1 hf k2 k3 k4, r2 hf k2 k3 k4⟩

end IGBlueprint.Lib.N72_4Fin
