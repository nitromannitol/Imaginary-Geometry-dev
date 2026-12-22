import IGBlueprint.Lib.N8_1FinAlign
import IGBlueprint.Lib.N8_1FinFit

/-!
# Node 8.1: continuity under motion of vertices

`n8_1_of`: node 8.1 from the frozen statement of node 7.3. The first clause (the stages of moving words
are aligned with high probability) holds without it (`clause_one`). The second clause (the shields of
moving walls converge weakly) uses only that the two passes end with chords and that their fields are
fresh (`Base`, `n8_1_of_base`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint

/-- Node 8.1 from the part of node 7.3 that is used. -/
theorem n8_1_of_base (k : ℝ) (hk : ordinary k) (H : ∀ (s : Side) (u : Wall), u.valid → Base k s u) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), u.moving v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → u.shieldLimit v k s c) :=
  ⟨fun _ _ hM hA => clause_one hk hM hA, fun _ _ s hv => clause_two (H s) hk (aeFit hk) hv⟩

/-- **Node 8.1**, continuity under motion of vertices, from node 7.3. -/
theorem n8_1_of
    (h73 : ∀ (k : ℝ) (s : Side) (u : Wall), ordinary k → u.valid →
      let P := (passWord k s u).field k
      let A := upPass k s u
      Sampler sampleStage ∧ IsProbabilityMeasure P ∧
      (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
        (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
      Pass.fresh P k (fun _ => ()) A ∧
      Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
      ∀ M, Middle M →
        IsProbabilityMeasure (bufferedWalks k s u M) ∧
        (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W))
    (k : ℝ) (hk : ordinary k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), u.moving v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → u.shieldLimit v k s c) :=
  n8_1_of_base k hk fun _ _ hu => base_of h73 hk hu

end IGBlueprint.Lib.N8_1Fin
