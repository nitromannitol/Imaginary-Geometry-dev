import IGBlueprint.Lib.N27_1_NearVersion
import IGBlueprint.Lib.N27_1_TailTransfer

/-! 27.1: local success identities give the collar reading. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem LocalToCollar {Rc : Type} [mR : MeasurableSpace Rc] {xs ys : Rc → ℕ → ℝ} (hx : ∀ n, Measurable fun r => xs r n)
    (hy : ∀ n, Measurable fun r => ys r n) (hp : ∀ r n, 0 < ys r n)
    (hx0 : ∀ r, Tendsto (xs r) atTop (𝓝 0)) (hy0 : ∀ r, Tendsto (ys r) atTop (𝓝 0))
    {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R)
    {ρ : ℝ} (hr : 0 < ρ)
    (hi : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ (hWin : Set ℂ) → z ∈ points Ob)
    {D₁ : Set ℂ} (hd : D₁ ⊆ ball (0 : ℂ) 3)
    (h22 : H22) {k : ℝ} (hk : flowing k) (e' : Side) (δ : ℝ)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {b : Background} (P : Measure Ω)
    (K : Kernel (Fld b.U) (ℕ → Ray)) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (jf : Ray → ℕ → ℕ) (A : ℕ → Set (Ray × Ray)) (E : Set Ω)
    (rc : Ω → Rc) (col : Ω → Fld hWin)
    (hn : ∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
      (∀ r, gffLaw hWin (fun _ => e'.sign * lam k) {T | (r,T) ∈ B} = 0) →
      P (E ∩ {x | (rc x, col x) ∈ B}) = 0) (u : Fld hWin → ℝ≥0∞)
    (hu : Measurable[nearFld D₁] u)
    (hm : ∀ B, MeasurableSet[nearFld D₁] B →
      ∫⁻ T in B, u T ∂gffLaw hWin (fun _ => e'.sign * lam k) =
        wallLaw k e' ((moveI ∘ Prod.snd) ⁻¹' B ∩ wallSet k e' (Ioo (-δ) δ)))
    (hl : ∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
      K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} =
        u (pullField (isConformal_affChart (xs (rc x) n) (hp (rc x) n)) (col x))) :
    ∃ ps : ℕ → Rc × Fld hWin → ℝ≥0∞,
      (∀ n, Measurable[mR.prod (nearFld R)] (ps n)) ∧
      (∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
        K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} = ps n (rc x, col x)) ∧
      (∀ r, Tendsto (ys r) atTop (𝓝 0)) ∧ (∀ w ∈ D₁, w.im < 3) ∧
      (∀ r, ∀ᶠ n in atTop, ∀ᵐ T ∂gffLaw hWin (fun _ => e'.sign * lam k),
        ps n (r, T) = refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
          (pullField (isConformal_affChart (xs r n) (hp r n)) T)) := by

  refine ReadCollar hx hy hp hx0 hy0 ho hs hr hi hd h22 hk e' δ P K h γ jf A E rc col ?_
  have huv := NearVersion h22 hk e' δ u hu hm
  have hv := (refSucc_spec h22 hk e' (wallSet k e' (Ioo (-δ) δ)) D₁).1
  have ht := TailTransfer hx hy hp hx0 hy0 ho hs hr hi hd (mb := e'.sign * lam k) hn hu hv huv
  filter_upwards [hl, ht] with x h1 h2 hE
  filter_upwards [h1 hE, h2 hE] with n h3 h4
  exact h3.trans h4

end IGBlueprint.Lib.N27_1
