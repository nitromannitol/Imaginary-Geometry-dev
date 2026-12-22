import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1_ReadSucc

/-! 27.1: the collar readings from the local success identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem ReadCollar {Rc : Type} [mR : MeasurableSpace Rc] {xs ys : Rc → ℕ → ℝ} (hx : ∀ n, Measurable fun r => xs r n)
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
    (hl : ∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
      K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} =
        refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁ (pullField (isConformal_affChart (xs (rc x) n) (hp (rc x) n)) (col x))) :
    ∃ ps : ℕ → Rc × Fld hWin → ℝ≥0∞,
      (∀ n, Measurable[mR.prod (nearFld R)] (ps n)) ∧
      (∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
        K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} = ps n (rc x, col x)) ∧
      (∀ r, Tendsto (ys r) atTop (𝓝 0)) ∧ (∀ w ∈ D₁, w.im < 3) ∧
      (∀ r, ∀ᶠ n in atTop, ∀ᵐ T ∂gffLaw hWin (fun _ => e'.sign * lam k),
        ps n (r, T) = refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
          (pullField (isConformal_affChart (xs r n) (hp r n)) T)) := by
  obtain ⟨ps, hps, heq⟩ := ReadSucc hx hy hp hx0 hy0 ho hs hr hi hd h22 hk e' δ
  refine ⟨ps, hps, ?_, hy0, fun w hw => ?_, fun r => ?_⟩
  · filter_upwards [hl] with x hx' hxE
    filter_upwards [hx' hxE, heq (rc x)] with n h1 h2
    rw [h1, h2 (col x)]
  · have h3 : ‖w‖ < 3 := by simpa using hd hw
    exact lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm w)) h3
  · filter_upwards [heq r] with n h
    exact ae_of_all _ h

end IGBlueprint.Lib.N27_1
