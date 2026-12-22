import IGBlueprint.Lib.N28_2P2Scene
import IGBlueprint.Lib.N28_2P2Strands
import IGBlueprint.Lib.N28_2P2cBehind
import IGBlueprint.Lib.N28_2P2Step
import IGBlueprint.Lib.N28_2P2FamAll
import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P2Edge

/-!
# Node 28.2, piece P2: the path after a landing is read from the field

`gate_strands`: a countable family of fresh strands serves every landing of the second line of a gate that ends an
excursion. `gate_land`: at every such landing the path is read from the field in the chart of its cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- **The strands behind the landings of a gate.** -/
theorem gate_strands {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side} (hg : (gateOf k 0 e.sign α β).ordered k e) :
    ∃ (m : ℝ) (Z : Type) (_ : MeasurableSpace Z) (E : ℕ → Set HField) (z : ℕ → HField → Z) (f : ℕ → Z → ℂ → ℂ)
      (a : ℕ → Z → ℂ → ℝ) (x : ℕ → HField → Curve × HField), -2 < m ∧
      (∀ i, Fresh (gateOf k 0 e.sign α β).steps.law k m e.opp (β * chi k) id (E i) (z i) (f i) (a i) (x i)) ∧
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
        ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
          ∃ i, h ∈ E i ∧ Behind (a.earlier 1 ∪ b.earlier τ) b.pos τ (f i (z i h)) (x i h).1 :=
  gate_strands_of sceneGoal step_goal familyGoal gate_goal hk hg

/-- **The path after a landing is read from the field**, almost surely at every landing which ends an excursion. -/
theorem gate_land {k : ℝ} (hk : flowing k) : GateLand k := by
  intro α β e hg Y _ ν _ D hD hDm u hu N hN
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk hg.1.1
  obtain ⟨m, Z, hZ, E, z, f, a, x, hm, hF, hS⟩ := gate_strands hk hg
  have h1 : ∀ i, ∀ᵐ q ∂ν.prod (gateOf k 0 e.sign α β).steps.law, q.2 ∈ E i →
      ∀ (W : Set ℂ) (p : ℝ → ℂ) (τ : ℝ), τ ∈ Ioo (0 : ℝ) 1 →
      Behind W p τ (f i (z i q.2)) (x i q.2).1 → ∀ (e' : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ),
        Lands (D q.1) W (u q.1) N e' p τ χ →
        Lift H χ ω → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N e.opp χ ω q.2 p τ τ' := fun i => by
    have h2 := read_behind hk hm ν hD hDm hu hN (hF i)
    have h3 : ν.prod ((gateOf k 0 e.sign α β).steps.law.restrict (E i)) =
        (ν.prod (gateOf k 0 e.sign α β).steps.law).restrict (univ ×ˢ E i) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3] at h2
    have h4 : NullMeasurableSet ((univ : Set Y) ×ˢ E i) (ν.prod (gateOf k 0 e.sign α β).steps.law) := by
      rw [univ_prod]
      exact (hF i).me.preimage Measure.quasiMeasurePreserving_snd
    rw [ae_restrict_iff'₀ h4] at h2
    exact h2.mono fun q h5 h6 => h5 ⟨mem_univ _, h6⟩
  have h2 : ∀ᵐ q ∂ν.prod (gateOf k 0 e.sign α β).steps.law, _ := Measure.quasiMeasurePreserving_snd.ae hS
  filter_upwards [ae_all_iff.2 h1, h2] with q h3 h4 a b τ hτ h5 h6 χ ω h7 h8
  obtain ⟨i, h9, h10⟩ := h4 τ hτ h5 h6
  exact h3 i h9 _ _ τ hτ h10 _ χ ω h7 h8

end IGBlueprint.Lib.N28_2P2
