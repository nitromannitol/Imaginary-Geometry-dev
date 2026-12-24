import IGBlueprint.Lib.N78_MvqStp

/-!
# Node 78.1, `CornerStep`: the count of the turns

Four charts at the merge point: the cusp `φ` and the window `ψ₂` at the right bank, each seen in the chart `ψ` at the tip of `Y` and in the chart `F` on the
right side of `L`. One point of `Y` before the merge is compared in all of them; `fold` gives the half turn between the two banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvr
local notation "QH" => QuantumZipper.H

variable {φ ψ ψ₂ F ν μ ε κ : ℂ → ℂ} {a b b₂ B : ℂ → ℝ} {yl yr : ℝ → ℝ} {Tν Tμ Te Tκ : ℝ → ℂ} {σ u v α β s e s₂ e₂ s' t' x₀ w₀ x₁ w₁ y : ℝ}
  {c₁ d₁ c₂ d₂ c₃ d₃ c₄ d₄ : ℝ} {ξ : ℂ}

theorem count (hY : Folded ψ α β σ yl yr) (h1 : σ < v) (h2 : v < u) (h3 : u ≤ 1) (S1 : See φ ψ ν s e α β Tν x₀ (yl u) c₁ d₁)
    (S2 : See φ F μ s e s' t' Tμ x₀ y c₂ d₂) (S3 : See ψ₂ ψ ε s₂ e₂ α β Te w₀ (yr u) c₃ d₃) (S4 : See ψ₂ F κ s₂ e₂ s' t' Tκ w₀ y c₄ d₄)
    (la : Lift QH φ a) (lb : Lift QH ψ b) (l2 : Lift QH ψ₂ b₂) (lB : Lift QH F B) (hx₁ : x₁ ∈ Ioo s e) (hx : x₁ < x₀) (hw₁ : w₁ ∈ Ioo s₂ e₂) (hw : w₀ < w₁)
    (e1 : Tν x₁ = yl v) (e2 : Tμ x₁ = ξ) (hξ : 0 < ξ.im) (e3 : Te w₁ = yr v) (e4 : Tκ w₁ = ξ) : ∃ n₁ n₂ n₃ n₄ : ℤ,
    (∀ x ∈ Ioo c₁ d₁, Tendsto (fun w => a w - b (ν w)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n₁))) ∧
    (∀ x ∈ Ioo c₂ d₂, Tendsto (fun w => a w - B (μ w)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n₂))) ∧
    (∀ x ∈ Ioo c₃ d₃, Tendsto (fun w => b₂ w - b (ε w)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n₃))) ∧
    (∀ x ∈ Ioo c₄ d₄, Tendsto (fun w => b₂ w - B (κ w)) (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n₄))) ∧ (n₂ : ℝ) = n₁ + n₄ - n₃ + 1 := by
  obtain ⟨Λφ, hφ⟩ := exists_sec S1.mf la
  obtain ⟨Λψ, hψ⟩ := exists_sec S1.mF lb
  obtain ⟨Λ₂, hψ₂⟩ := exists_sec S3.mf l2
  obtain ⟨ΛF, hF⟩ := exists_sec S2.mF lB
  obtain ⟨n₁, p1, -, r1⟩ := S1.see la lb hφ hψ
  obtain ⟨n₂, p2, i2, -⟩ := S2.see la lB hφ hF
  obtain ⟨n₃, p3, -, r3⟩ := S3.see l2 lb hψ₂ hψ
  obtain ⟨n₄, p4, i4, -⟩ := S4.see l2 lB hψ₂ hF
  refine ⟨n₁, n₂, n₃, n₄, p1, p2, p3, p4, ?_⟩
  have mv : v ∈ Ioc σ 1 := ⟨h1, h2.le.trans h3⟩
  have mu : u ∈ Ioc σ 1 := ⟨h1.trans h2, h3⟩
  have hne : ψ (yl u) ≠ ψ (yl v) := fun h => h2.ne (hY.inj u mu v mv h).symm
  have hne' : ψ (yr u) ≠ ψ (yr v) := by rw [← hY.same u mu, ← hY.same v mv]; exact hne
  have f0 : F y = ψ (yl u) := by
    have q1 := S1.eq S1.hx (by rw [S1.hT]; exact cl_real S1.hy)
    have q2 := S2.eq S2.hx (by rw [S2.hT]; exact cl_real S2.hy)
    rw [S1.hT] at q1; rw [S2.hT] at q2; exact q2.symm.trans q1
  have f1 : F ξ = ψ (yl v) := by
    have q1 := S1.eq hx₁ (by rw [e1]; exact cl_real (hY.inL v mv))
    have q2 := S2.eq hx₁ (by rw [e2]; exact Or.inl hξ)
    rw [e1] at q1; rw [e2] at q2; exact q2.symm.trans q1
  have hneF : F y ≠ F ξ := by rw [f0, f1]; exact hne
  have a1 := r1 x₁ hx₁ (yl v) (hY.inL v mv) e1 hne (mul_pos_of_neg_of_neg (by linarith [hY.mono mv mu h2]) (by linarith))
  have a2 := i2 x₁ hx₁ (by rw [e2]; exact hξ) (by rw [e2]; exact hneF)
  have a3 := r3 w₁ hw₁ (yr v) (hY.inR v mv) e3 hne' (mul_pos (by linarith [hY.anti mv mu h2]) (by linarith))
  have a4 := i4 w₁ hw₁ (by rw [e4]; exact hξ) (by rw [e4]; exact hneF)
  have a5 := fold hY hψ h1 h2 h3
  have g1 : ((x₁ : ℂ) - x₀).arg = π := by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (by linarith)
  have g2 : ((w₁ : ℂ) - w₀).arg = 0 := by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)
  rw [e2, g1] at a2
  rw [e4, g2] at a4
  have h4 : (n₂ : ℝ) * (2 * π) = (n₁ + n₄ - n₃ + 1) * (2 * π) := by linarith
  exact mul_right_cancel₀ (by positivity) h4

end IGBlueprint.Lib.N78_Mvq
