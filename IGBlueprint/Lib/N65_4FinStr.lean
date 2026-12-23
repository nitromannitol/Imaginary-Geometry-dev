import IGBlueprint.Lib.N65_4FinTrs
import IGBlueprint.Lib.N65_4FinAng

/-!
# Node 65.4: the turned strand in the witness of 65.1

`first_stage`: the first stage of the program `[cut, i]` is the first stage of `[cut]`. `ae_witness`: for countably many candidates, cuts and all angles
`turnAngle s σ m` at once, the strand which is launched behind the cut (`run 1` in `N65_1Fin.body`) lies in a given set of full measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N47_3Fin (shiftT)

/-- **The first stage reads only the first turn.** -/
theorem first_stage (k : ℝ) (b : Steps) (cut i : BoundaryTurn) (h : HField) :
    Outward.atStage k b [cut, i] h 1 = Outward.atStage k b [cut] h 1 := by
  have h1 : ∀ v : BoundaryPlan, v[0]? = some cut → v ≠ [] → Outward.atStage k b v h 1 =
      if (Outward.initial k b h).state.runs k cut.θ then (Outward.initial k b h).flow k cut else (Outward.initial k b h).goAlong k cut := by
    intro v hv hn
    show (Outward.initial k b h).step k v = _
    have he : ¬ (Outward.initial k b h).ended v := by
      rintro (e | e)
      · exact Bool.noConfusion (show false = true from e)
      · exact hn (List.length_eq_zero_iff.1 (Nat.le_zero.1 e))
    unfold Outward.step
    rw [ite_eq_right he, show v[(Outward.initial k b h).index]? = some cut from hv]
  rw [h1 [cut, i] rfl (by simp), h1 [cut] rfl (by simp)]

/-- **The turned strands behind the cuts of 65.1.** -/
theorem ae_witness {K : ℝ} {w : Word} (hK : 4 < K) (hw : w.branching K) {B : Set Candidate} (hB : B.Countable) (hv : ∀ c ∈ B, c.valid K w)
    {C : Set BoundaryTurn} (hC : C.Countable) (hCv : ∀ τ ∈ C, τ.valid ∧ ∃ s : Side, τ.θ = s.θ ∧ τ.atTie = s)
    {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E) (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ B, c.available K w g → ∀ τ ∈ C, ∀ (s σ : Side) (m : ℕ) (i : BoundaryTurn),
      let L := c.slit K w g
      LaunchAt (dual K) (turnAngle s σ m) E (Outward.atStage (dual K) (L.stepMean (dual K)) [shiftT L.log τ, i] L.state.h 1) := by
  have key : ∀ᵐ g ∂w.field K, ∀ c ∈ B, ∀ τ ∈ C, ∀ (s σ : Side) (m : ℕ), c.available K w g →
      ∀ n, LaunchAt (dual K) (turnAngle s σ m) E (runOf (dual K) [shiftT (c.slit K w g).log τ] (c.slit K w g) n) := by
    refine (ae_ball_iff hB).2 fun c hc => (ae_ball_iff hC).2 fun τ hτ => ?_
    obtain ⟨h1, s₀, h2, -⟩ := hCv τ hτ
    exact ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ae_all_iff.2 fun m => slit_launchAt hK hw (hv c hc) h1 h2 _ hE hf
  filter_upwards [key] with g hg c hc ha τ hτ s σ m i L
  rw [first_stage]
  exact hg c hc τ hτ s σ m ha 1

end IGBlueprint.Lib.N65_4Fin
