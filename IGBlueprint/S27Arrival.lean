import IGBlueprint.Arrivals
import IGBlueprint.Capacity

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 27.1. The right trial uses the +λ wall, the reflected trial
the -λ wall. The selected sequence need not fill a cone. -/
theorem n27_1 (k : ℝ) (hk : flowing k) :
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
    ShrinkingTrials k := by
  sorry

def Passage.freshInterval (a : Passage) (u v : ℝ) :=
  u < v ∧ Icc u v ⊆ a.I ∧ ∀ s ∈ Icc u v, a.fresh s

def Passage.confinedHelper (a b : Passage) (k r u v : ℝ) (O : Set ℂ) :=
  ∃ s ∈ Ioo r u, ∃ t ∈ b.I, ∃ w ∈ b.I, t < w ∧ b.earlier t ⊆ O ∧
    a.agreesOn b k s v t w ∧ b.freshInterval t w ∧
    Disjoint (b.pos '' (b.I ∩ Iio t)) (a.earlier v)

def ShortHelpers (k : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ → denseList b.U (fun i : ℕ => z (i+1)) →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ r u v, r < u → u < v → (a 0).freshInterval r v →
        ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧ (a 0).confinedHelper (a i) k r u v O

/-- 27.3. Order the samples as receiver, incoming. At a first
contact both visits must be fresh. Persistence is stated at every
possible first split of a common directed stretch. -/
theorem n27_3 (k : ℝ) (hk : flowing k) :
    ShortHelpers k ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t := by
  sorry

end IGBlueprint
