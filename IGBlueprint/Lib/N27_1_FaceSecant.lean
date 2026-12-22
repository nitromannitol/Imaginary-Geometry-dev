import IGBlueprint.Lib.N27_1_LandCarry
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
namespace Items

variable {U : Window} {b : PlaneRay} {T s q : ℝ}
variable {e : Side} {c r : ℚ} {g ψ : ℂ → ℂ} {p : ℝ → ℝ} {A : ℂ × ℂ → ℝ}

open N4_2

/-- IG 27.1 piece 7.19: the old secant angle is read on the bank. -/
theorem faceSecant (h : ExitReg U b T) (hq : q ≤ T) (hl : LogExterior b q ψ)
    (ha : Attached b q ψ A) (hf : SmallFace U b T s q e c r g p ψ) :
    ∀ x ∈ Ioo (-(r:ℝ)) r, ∀ y ∈ Ioo (-(r:ℝ)) r, p x < p y →
      (oldLine b T).arg (p x) (p y) = e.select 0 π + bankL b q c ψ A x y := by
  intro x hx y hy hxy
  obtain ⟨hfd, -, -, hψp⟩ := hf
  obtain ⟨-, -, -, -, -, -, -, -, hmp, -, hedge, hord⟩ := hfd
  have hti : InjOn b.tipLog (Iic T) := h.2.2.2.2.1
  have hexpt : ∀ t ≤ T, Complex.exp (b.tipLog t) = b.η t := h.2.2.2.2.2.1
  have hpT : ∀ z ∈ Ioo (-(r:ℝ)) r, p z ≤ T := fun z hz => (le_of_lt (hmp hz)).trans hq
  have hre : ∀ z : ℝ, (faceW b q c z).re = 0 := by
    intro z
    simp [faceW]
  have hnz : ∀ z ∈ Ioo (-(r:ℝ)) r, diskLogPt b q (faceW b q c z) ≠ 0 := by
    intro z hz
    have h1 : b.inv q (cpt ((c:ℝ) + z)) = pt (b.η (p z)) := (hedge z hz).2.2
    have h2 : Complex.exp (-(b.U q : ℂ)*Complex.I - faceW b q c z) =
        cis ((c:ℝ) + z) := by
      show _ = Complex.exp ((((c:ℝ) + z : ℝ) : ℂ) * Complex.I)
      congr 1
      simp only [faceW]
      push_cast
      ring
    have h3 : diskLogPt b q (faceW b q c z) = b.η (p z) := by
      show value (b.inv q (pt (Complex.exp (-(b.U q : ℂ)*Complex.I - faceW b q c z)))) = _
      rw [h2, show pt (cis ((c:ℝ) + z)) = cpt ((c:ℝ) + z) from rfl, h1]
      rfl
    rw [h3, ← hexpt _ (hpT z hz)]
    exact Complex.exp_ne_zero _
  have hψx := hψp x hx
  have hψy := hψp y hy
  have hne : ψ (faceW b q c x) ≠ ψ (faceW b q c y) := by
    rw [hψx, hψy]
    intro h1
    exact hxy.ne (hti (hpT x hx) (hpT y hy) h1)
  have hatt := ha.2 _ (hre x) (hnz x hx)
  have hcarry := landCarry h hq hl ha.1 (hre x) (hre y) (hnz x hx) (hnz y hy) hatt.1
    (hatt.2 _ (hre y) (hnz y hy) hne).2 hxy (le_of_lt (hmp hy)) hψx hψy
  have harg : (faceW b q c y - faceW b q c x).arg = e.select 0 π - π/2 := by
    have h1 : faceW b q c y - faceW b q c x = ((x - y : ℝ) : ℂ) * Complex.I := by
      simp only [faceW]
      push_cast
      ring
    have h2 := (hord x hx y hy).1 hxy
    rw [h1]
    cases e
    · rw [show Side.left.select (0:ℝ) π = 0 from rfl]
      simp only [Side.sign] at h2
      have h3 : x - y < 0 := by linarith
      have h4 : ((x - y : ℝ) : ℂ) * Complex.I = ((y - x : ℝ) : ℂ) * -Complex.I := by
        push_cast
        ring
      rw [h4, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]
      ring
    · rw [show Side.right.select (0:ℝ) π = π from rfl]
      simp only [Side.sign] at h2
      have h3 : 0 < x - y := by linarith
      rw [Complex.arg_real_mul _ h3, Complex.arg_I]
      ring
  show logSecants (Iic T) b.tipLog (p x) (p y) +
      expTurn (b.tipLog (p x)) (b.tipLog (p y)) = _
  rw [hcarry, harg]
  unfold bankL
  simp only [hψx, hψy]
  ring

end Items
end IGBlueprint.Lib.N27_1.Q025
