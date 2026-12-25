import IGBlueprint.Lib.PrintedR4AOffJoin
import IGBlueprint.Lib.N72_0FinSrc
import IGBlueprint.Lib.N72_8FinOryTrn

/-! # The sample of the ray from zero, and `LineTurnsFinitely` without it -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

/-- The ray from zero of the regular field is a measurable function of the field. -/
theorem exists_ray_sample (k α β : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) :
    ∃ γ : Fld (around hWin z) → Ray, Measurable γ ∧
      RaySample (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))) (.flow k α β)
        (Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law 0 0 id γ := by
  let m := mirrorMean b α β z
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU : properData (around hWin z) (fun w => (Background.proper hWin m).m (w + z) + 0) :=
    IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hcap : IGBlueprint.Lib.N72_0FinSrc.Cps (around (around hWin z) 0) := by
    refine IGBlueprint.Lib.N72_8Fin.Ory.cps_half (z := z) ?_
    ext w
    refine (IGBlueprint.Lib.N25_1Fin.mem_around (U := around hWin z) (z := 0) (w := w)).trans ?_
    rw [add_zero]
    exact IGBlueprint.Lib.N25_6Fin.mem_around_hWin
  have hgood := n28_3 k α β hk hα
  have e : (Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law =
      gffLaw (around hWin z) (fun w => mirrorMean b α β z (w + z)) := ite_eq_right hU.2.2.2.1
  rw [e]
  exact IGBlueprint.Lib.N72_0FinSrc.ray_known_of hgood.1 hgood.2.2.2.1 hU.1 hU.2.2.2.1 hU.2.1
    hU.2.2.2.2 hU.2.2.1 hcap 0

/-- `LineTurnsFinitely` from the bound on the argument of the ray from zero and from `FiniteStrands`. -/
theorem lineTurnsFinitely_of_ray_bound (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (hwin : ∀ γ : Fld (around hWin z) → Ray,
      RaySample (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))) (.flow k α β)
        (Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law 0 0 id γ →
      ∀ᵐ x ∂(Background.proper (around hWin z) (fun w => mirrorMean b α β z (w + z))).law,
      ∀ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) → ContinuousOn c (Ioi 0) → StrictMonoOn c (Ioi 0) →
        c '' Ioi 0 = (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).I →
        (∀ t : ℝ, 0 < t →
          (Passage.fromRay (around hWin z) 0 (γ x) (.flow k α β) 0).pos (c t) = Complex.exp (V t)) →
        ∀ δ : ℝ, 0 < δ → δ < z.im → ∃ A B : ℝ,
          ∀ t : ℝ, 0 < t → Real.log δ ≤ (V t).re → (V t).im ∈ Icc A B)
    (hF : FiniteStrands k α β θ z u b) : LineTurnsFinitely k α β θ z u b := by
  obtain ⟨γ, -, hs⟩ := exists_ray_sample k α β z hk hα hz b hb
  exact lineTurnsFinitely_of k α β θ z u hk hα hz b hb hu γ hs (hwin γ hs) hF

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.exists_ray_sample
#print axioms IGBlueprint.R4AOff.lineTurnsFinitely_of_ray_bound
