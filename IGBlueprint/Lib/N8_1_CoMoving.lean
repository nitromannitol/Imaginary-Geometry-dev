import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N8_1_RemRead
/-! 8.1/102: coalesced walls move with their positions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem CoMoving {m : ℕ} {b : Fin m → ℝ} {a : ℕ → Fin m → ℝ} (L : Fin (m+1) → ℝ)
    (hm : StrictMono b) (hp : ∀ j, 0 < b j) (hn : ∀ n, StrictMono (a n))
    (hq : ∀ n j, 0 < a n j) (ht : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (b j))) :
    WallMoving (coWall8 b L) (fun n => coWall8 (a n) L) := by
  have key : ∀ (m : ℕ) (b : Fin m → ℝ) (a : ℕ → Fin m → ℝ) (L : Fin (m+1) → ℝ),
      (∀ j, Tendsto (fun n => a n j) atTop (𝓝 (b j))) →
      (∀ n, (coalesceSteps (a n) L).map Prod.snd = (coalesceSteps b L).map Prod.snd) ∧
      ∀ i : ℕ, Tendsto (fun n => ((coalesceSteps (a n) L).getD i (0, 0)).1) atTop
        (𝓝 ((coalesceSteps b L).getD i (0, 0)).1) := by
    intro m
    induction m with
    | zero =>
      intro b a L _
      refine ⟨fun n => rfl, fun i => ?_⟩
      simp only [coalesceSteps, List.getD_nil]
      exact tendsto_const_nhds
    | succ m ih =>
      intro b a L ht
      obtain ⟨h1, h2⟩ := ih (fun i => b i.succ) (fun n i => a n i.succ) (fun i => L i.succ)
        (fun j => ht j.succ)
      by_cases hd : L 1 - L 0 = 0
      · have e : ∀ c : Fin (m+1) → ℝ, coalesceSteps c L =
            coalesceSteps (fun i => c i.succ) (fun i => L i.succ) := fun c => by
          rw [coalesceSteps]; simp only [if_pos hd]
        simp only [e]
        exact ⟨h1, h2⟩
      · have e : ∀ c : Fin (m+1) → ℝ, coalesceSteps c L =
            (c 0, L 1 - L 0) :: coalesceSteps (fun i => c i.succ) (fun i => L i.succ) := fun c => by
          rw [coalesceSteps]; simp only [if_neg hd]
        refine ⟨fun n => ?_, fun i => ?_⟩
        · rw [e, e, List.map_cons, List.map_cons, h1 n]
        · simp only [e]
          cases i with
          | zero => simpa using ht 0
          | succ i => simpa using h2 i
  have hb := (coalesceSteps_spec b L hm hp).1
  obtain ⟨h1, h2⟩ := key m b a L ht
  exact ⟨hb, fun n => ⟨(coalesceSteps_spec (a n) L (hn n) (hq n)).1, rfl, h1 n⟩, h2⟩

end IGBlueprint.Lib.N8_1StageAlign
