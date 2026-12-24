import IGBlueprint.Lib.N78_MspStp
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 78.1, the Markov step: `seedLine_spec`

The flow ray from an interior point, with its integer, is a function of the field in a proper window (`N43_1Fin.ray_known`, from 27.3 and 28.3). For the half-plane, the seed `z` and
the angle `θ` this is `SeedLine`, for each word and each angle. Neither `RayIndexStep` nor `RayGraphStep` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Msp

open IGBlueprint IGBlueprint.E3

/-- **`SeedLine` for each word and each angle.** -/
theorem seedLine_all {q : ℝ} (hq : flowing q) (w : Word) {z : ℂ} (hz : z ∈ H) (θ : ℝ) : SeedLine q w z θ (seedLine q w z θ) := by
  obtain ⟨G, hG, -, -, hs⟩ := N43_1Fin.ray_known N29_12Fin.frozen27_3 N43_2Fin.frozen28_3 hq N6_4Fin.greenian_hWin N25_6Fin.hWin_ne_top
    ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩) (mean_harmonic q w) hz θ
  have h1 := (ite_eq_right N25_6Fin.hWin_ne_top ▸ hs : HasLawOn (gffLaw hWin (w.mean q)) _ _)
  exact Classical.epsilon_spec (p := SeedLine q w z θ) ⟨G, hG, h1⟩

/-- **`SeedLineSpec`**: `seedLine_spec` of the other group. -/
theorem seedLineSpec : SeedLineSpec := fun p hp j σ _ hz =>
  ⟨graphStep p hp j, seedLine_all hp.1 (movingWord p j) hz 0, seedLine_all hp.1 (movingWord p j) hz (turn p j σ)⟩

/-- The words of `seedLine_spec` in `MarkovStep.lean`. -/
theorem seedLine_spec (p : PairParameters) (hp : p.good) (j σ : Bool) (z : ℂ) (hz : z ∈ H) :
    FieldGraph p.q (movingWord p j) (graphPath p.q (movingWord p j)) ∧
    SeedLine p.q (movingWord p j) z 0 (seedLine p.q (movingWord p j) z 0) ∧
    SeedLine p.q (movingWord p j) z (turn p j σ) (seedLine p.q (movingWord p j) z (turn p j σ)) := seedLineSpec p hp j σ z hz

end IGBlueprint.Lib.N78_Msp
