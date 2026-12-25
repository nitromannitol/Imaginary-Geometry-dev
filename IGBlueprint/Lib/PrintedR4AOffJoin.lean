import IGBlueprint.Lib.PrintedR4AOffTurns
import IGBlueprint.Lib.PrintedR4AOffEnds

/-! # `LineTurnsFinitely` from a sample of the ray from zero -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

theorem lineTurnsFinitely_of (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (γ : Fld (around hWin z) → Ray)
    (hs : RaySample (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))) (.flow k α β)
      (Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law 0 0 id γ)
    (hwin : ∀ᵐ x ∂(Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law,
      ∀ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) → ContinuousOn c (Ioi 0) → StrictMonoOn c (Ioi 0) →
        c '' Ioi 0 = (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).I →
        (∀ t : ℝ, 0 < t →
          (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).pos (c t) = Complex.exp (V t)) →
        ∀ δ : ℝ, 0 < δ → δ < z.im → ∃ A B : ℝ,
          ∀ t : ℝ, 0 < t → Real.log δ ≤ (V t).re → (V t).im ∈ Icc A B)
    (hF : FiniteStrands k α β θ z u b) : LineTurnsFinitely k α β θ z u b := by
  let m := mirrorMean b α β z
  let V := around hWin z
  let moved : Background := .proper V (fun w => m (w + z))
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits (Seed.flow k α β) := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hdom : points moved.U = {w : ℂ | -z.im < w.im} := by
    ext w
    refine (IGBlueprint.Lib.N25_6Fin.mem_around_hWin (z := z) (w := w)).trans ?_
    change 0 < (w + z).im ↔ -z.im < w.im
    rw [Complex.add_im]
    constructor <;> intro h <;> linarith
  exact turns_finitely moved (.flow k α β) u (θ * chi k) 0 z hz hdom hp hk.2 hfit h0 hu γ hs hwin hF

end IGBlueprint.R4AOff
