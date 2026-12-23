import IGBlueprint.Lib.Stm43_2
import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N17_2Far

/-!
# Node 43.2: the assembly

`n43_2_of_steps`: the frozen statement from `LandStep`, `NullStep`, `PoleStep` and `CloseStep`. The first clause is the first
clause of 43.1 (`half_version`), which needs no condition on the heights at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (half_version half_fits half_greenian)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem frozen27_3 : type_of% @IGBlueprint.n27_3 := N29_12Fin.frozen27_3

theorem frozen28_3 : type_of% @IGBlueprint.n28_3 := N28_4Fin.n28_3_of N29_12Fin.frozen27_5 N28_2Proof.n28_2

/-- **The first clause.** -/
theorem version (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : HalfVersion k θ b z (halfRay k θ b z) :=
  half_version frozen27_3 frozen28_3 hk hb hz

theorem isProb_law (hk : flowing k) (hb : b.valid) : IsProbabilityMeasure b.law := by
  rw [← N42_1Fin.field_word hk.1 hb]; exact N7_1F.isProb_word k _

/-- The regularity of the ray. -/
theorem ae_fine_half (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, N28_2Fin.Fine (around hWin z) (halfRay k θ b z h) := by
  have := N43_1Fin.ae_fine_proper (h := id) hk (half_fits hb) (version (θ := θ) hk hb hz).2
  exact this

theorem isCompact_closure_half : IsCompact (closure half) := isClosed_closure.isCompact

attribute [local instance] CurveBorel.sphMetric in
attribute [-instance] curveTopology in
/-- Directed limits pass through a map which is continuous on the closed half-plane. -/
theorem map_limit {G : ℕ → Curve} {c : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hG : ∀ n, (G n).trace ⊆ closure half) (hc : c.trace ⊆ closure half) (h : directedLimit atTop G c) :
    directedLimit atTop (fun n => (G n).map f) (c.map f) := by
  rw [CurveMeas.directedLimit_iff] at h ⊢
  have h1 := N17_2Chart.continuousOn_map isCompact_closure_half hf c hc
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hG⟩)

theorem frontier_sub : frontier half ⊆ closure half := frontier_subset_closure

/-- **The frozen statement from the steps.** -/
theorem n43_2_of_steps (hL : LandStep) (hN : NullStep) (hP : PoleStep) (hC : CloseStep) :
    IGBlueprint.Lib.Stm.n43_2 := by
  intro k θ b z hk hb hz
  have hF : ∀ᵐ h ∂b.law, ∃ q ∈ frontier half, Lands k θ b z h q ∧
      Ray.closedAt hWin z (halfRay k θ b z h) (halfPath k θ b z h) ∧ (halfPath k θ b z h).finish = q ∧
        (halfPath k θ b z h).trace ⊆ closure half ∧
          ∀ n, (Ray.geometry hWin z (halfRay k θ b z h) n).trace ⊆ closure half := by
    filter_upwards [hL k θ b z hk hb hz, ae_fine_half (θ := θ) hk hb hz] with h ⟨q, hq, h1⟩ h2
    exact ⟨q, hq, h1, hC z _ q hz h2 hq h1⟩
  refine ⟨version hk hb hz, ?_, ?_, ?_⟩
  · filter_upwards [hF] with h ⟨q, _, _, h1, _⟩
    exact h1
  · intro U a d f hf
    have hfc : ContinuousOn f (closure half) := hf.1.1.2
    refine ⟨?_, fun A hA hA0 => ?_⟩
    · filter_upwards [hF] with h ⟨q, _, _, h1, _, h2, h3⟩
      exact map_limit hfc h3 h2 h1.1
    · filter_upwards [hF, hN k θ b z hk hb hz A hA hA0] with h ⟨q, hq, h1, _, h2, _⟩ h3
      rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      have h4 : realPt x = q := by
        have h5 := hf.2 (frontier_sub (N17_2Far.pt_real_mem x)) (frontier_sub (h2 ▸ hq)) he
        exact h5.trans h2
      exact h3 x hx (h4 ▸ h1)
  · intro h2 hl
    filter_upwards [hF, hP k θ b z hk hb hz h2 hl] with h ⟨q, _, h1, _, h3, _⟩ h4 h5
    exact h4 (h5 ▸ h3 ▸ h1)

end IGBlueprint.Lib.N43_2Fin
