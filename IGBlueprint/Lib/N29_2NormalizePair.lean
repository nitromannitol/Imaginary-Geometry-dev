import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N29_2AngleNormalize
import IGBlueprint.Lib.N29_2AllDecks

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

/-- Comparison of all decks for ordered angles in the basic interval suffices to compare
any two sampled angles differing by strictly less than one period. The individual signed
period changes and, when necessary, swapping the samples preserve their common field and
conditional independence. -/
theorem ae_comparable_from_basic_interval {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hk : p.q < 4) {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hgen : ∀ᵐ y ∂entrance p, y.1.generated)
    (hordered : ∀ (φ : Fin 2 → ℝ) (δ : Ω → Fin 2 → Ray),
      RayFamily (.plane p.r) p P (fun _ => 0) φ h δ →
      0 ≤ φ 0 → φ 0 < φ 1 → φ 1 < p.r/p.σ →
      ∀ᵐ ω ∂P, ∀ i j : ℤ,
        let a := (Passage.logLine ⊤ (δ ω 0) p (φ 0) i).pos
        let b := (Passage.logLine ⊤ (δ ω 1) p (φ 1) j).pos
        Lt a b ∨ Lt b a) :
    ∀ᵐ ω ∂P, ∀ i j : ℤ,
      let a := (Passage.logLine ⊤ (γ ω 0) p (θ 0) i).pos
      let b := (Passage.logLine ⊤ (γ ω 1) p (θ 1) j).pos
      Lt a b ∨ Lt b a := by
  let T := p.r / p.σ
  have hσ := seed_sigma_pos hp hk
  have hT : 0 < T := div_pos (N21_2.seed_r_pos hp) hσ
  let n := fun i : Fin 2 => -⌊θ i / T⌋
  let φ := fun i : Fin 2 => θ i + (n i : ℝ) * T
  let δ := fun ω i => Ray.addIndex (γ ω i) (n i)
  have hδ : RayFamily (.plane p.r) p P (fun _ => 0) φ h δ := rayFamily_reindex hp hσ.ne' hg hgen n
  have hφ (i : Fin 2) : φ i ∈ Ico 0 T := angle_normalized_mem hT (θ i)
  have hne : φ 0 ≠ φ 1 := angle_normalized_ne hT hd
  have heq (ω : Ω) (i : Fin 2) (j : ℤ) :
      Passage.logLine ⊤ (δ ω i) p (φ i) (j - n i) = Passage.logLine ⊤ (γ ω i) p (θ i) j := by
    change Passage.logLine ⊤ (Ray.addIndex (γ ω i) (n i)) p
      (θ i + (n i : ℝ) * (p.r / p.σ)) (j - n i) = _
    rw [logLine_reindex hσ.ne', show n i + (j - n i) = j by omega]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [hordered φ δ hδ (hφ 0).1 hlt (hφ 1).2] with ω hc
    intro i j
    have h := hc (i - n 0) (j - n 1)
    dsimp only at h
    rwa [heq ω 0 i, heq ω 1 j] at h
  · let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hπ0 : π 0 = 1 := by simp [π]
    have hπ1 : π 1 = 0 := by simp [π]
    have hpδ : RayFamily (.plane p.r) p P (fun _ => 0) (φ ∘ π) h (fun ω i => δ ω (π i)) :=
      rayFamily_precomp hδ π π.injective
    have hpos : 0 ≤ (φ ∘ π) 0 := by simpa only [Function.comp_apply, hπ0] using (hφ 1).1
    have hangle : (φ ∘ π) 0 < (φ ∘ π) 1 := by simpa only [Function.comp_apply, hπ0, hπ1] using hgt
    have hlast : (φ ∘ π) 1 < T := by simpa only [Function.comp_apply, hπ1] using (hφ 0).2
    filter_upwards [hordered (φ ∘ π) (fun ω i => δ ω (π i)) hpδ hpos hangle hlast] with ω hc
    intro i j
    have h := hc (j - n 1) (i - n 0)
    dsimp only [Function.comp_apply] at h
    rw [hπ0, hπ1, heq ω 1 j, heq ω 0 i] at h
    exact h.symm

end IGBlueprint.Lib.N29_2
