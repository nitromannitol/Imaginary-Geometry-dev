import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N73_1FinGood

/-! Regularity of the rays with one and two switches. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 RadSew

variable {q ρ₀ μ₀ ρ₁ μ₁ : ℝ} {K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay}

theorem wp_good_col {q ρ : ℝ} (μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) (s : ℝ) :
    ∀ᵐ e ∂wpLaw q ρ μ, Good (avoid q ≤ ρ) e ∧ (avoid q ≤ ρ → Int0 e) ∧ (¬ avoid q ≤ ρ → Col s e) := by
  by_cases hb : avoid q ≤ ρ
  · filter_upwards [wp_good μ hq hρ] with e h
    exact ⟨h.1, h.2, fun h => (h hb).elim⟩
  · filter_upwards [wp_good μ hq hρ, wp_col μ hq.1 hρ hb s] with e h h'
    exact ⟨h.1, h.2, fun _ => h'⟩

/-- Regularity of the pair at one switch. -/
structure Pair (b b' : Prop) (s : ℝ) (e a : PlaneRay) : Prop where
  fst : Good b e
  snd : Good b' a
  state : st s e = st 0 a
  joined : Good b (join e s a)
  col : ¬ b → Col s e

namespace Data
variable (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁) (hq4 : q < 4) (hb : avoid q ≤ ρ₀ ↔ avoid q ≤ ρ₁)
include D hq4 hb

theorem one_good (s : ℝ) :
    ∀ᵐ x ∂one (wpLaw q ρ₀ μ₀) K₁ s, Pair (avoid q ≤ ρ₀) (avoid q ≤ ρ₁) s x.1 x.2 := by
  letI := D.p₀; letI := D.m₁
  have H := D.swit_one s
  filter_upwards [ae_fst (K := K₁) (hζ := H.hζ) (wp_good_col μ₀ ⟨D.hq, hq4⟩ D.h₀ s),
    H.ae_cont (wp_good_col μ₁ ⟨D.hq, hq4⟩ D.h₁ s), H.ae_good] with x h1 h2 h3
  exact ⟨h1.1, h2.1, h3.2.2, h1.1.join h2.1 h3.2.2 hb.1 ⟨fun h => h2.2.1 (hb.1 h), h1.2.2⟩, h1.2.2⟩

theorem two_good (n : ℕ) :
    ∀ᵐ x ∂two (wpLaw q ρ₀ μ₀) K₁ K₀ n, Pair (avoid q ≤ ρ₀) (avoid q ≤ ρ₁) (-(n : ℝ)) x.1.1 x.1.2 ∧
      Good (avoid q ≤ ρ₀) x.2 ∧ st (2 * n) x.1.2 = st 0 x.2 ∧ Good (avoid q ≤ ρ₀) (ray2 n x) ∧
      Good (avoid q ≤ ρ₁) (join x.1.2 (2 * n) x.2) := by
  letI := D.p₀; letI := D.m₁; letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  have H := D.swit_two n
  haveI := D.p₀
  filter_upwards [ae_fst (K := K₀) (hζ := H.hζ) (D.one_good hq4 hb (-(n : ℝ))),
    ae_fst (K := K₀) (hζ := H.hζ) ((D.swit_one (-(n : ℝ))).ae_cont (wp_good_col μ₁ ⟨D.hq, hq4⟩ D.h₁ (2 * n))),
    H.ae_cont (wp_good μ₀ ⟨D.hq, hq4⟩ D.h₀), H.ae_good, H.hK.ae_state (measurable_st 0) H.hac] with x h1 h5 h2 h3 h4
  have hn : -(n : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  exact ⟨h1, h2.1, h4, h1.joined.join h2.1 h3.2.2 id ⟨h2.2, fun h => (h1.col h).join hn⟩,
    h5.1.join h2.1 h4 hb.2 ⟨fun h => h2.2 (hb.2 h), h5.2.2⟩⟩

end Data

end IGBlueprint.Lib.N73_1Fin
