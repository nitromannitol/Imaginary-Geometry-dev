import IGBlueprint.S29Banks
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N34_4_MarkLaw

/-! Node 34.4: the ground ray and the companion of a conic pair have continuous terms. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

private lemma goodRays_addIndex {a : Ray} (ha : a ∈ goodRays) (i : ℤ) : a.addIndex i ∈ goodRays :=
  fun n => ⟨(ha n).1.add continuous_const, (ha n).2.1, (ha n).2.2⟩

private lemma goodRays_sequence {e : PlaneRay}
    (he : Continuous e.U ∧ Continuous e.η ∧ Continuous e.X) : e.sequence ∈ goodRays := by
  intro n
  have h : Continuous fun s : ℝ => min (e.exitTime (exhauster ⊤ n)) s :=
    continuous_const.min continuous_id
  exact ⟨he.1.comp h, he.2.1.comp h, he.2.2.comp h⟩

theorem conic_continuous (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
    (γ : Ω → Fin 2 → Ray) (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, (γ x 0).ground ∈ goodRays ∧ (γ x 0).companion (γ x 1) ∈ goodRays := by
  have hQ : ∀ᵐ e ∂p.rayLaw, Continuous e.U ∧ Continuous e.η ∧ Continuous e.X := by
    filter_upwards [(N21_3.rayLaw_planeLaw _ hp).2.1] with e he
    exact ⟨(N20_0.continuous_of_generated he.1).1, (N20_0.continuous_of_generated he.1).2, he.2.1⟩
  have key : ∀ i : Fin 2, ∀ᵐ x ∂P, γ x i ∈ goodRays := by
    intro i
    filter_upwards [N34_3.ae_sample hp (hg.2.2.2.1 i) hQ] with x ⟨e, he, j, hj⟩
    rw [hj, ← Lib.PlaneTurn.sequence_addIndex]
    exact goodRays_addIndex (goodRays_sequence he) j
  filter_upwards [key 0, key 1] with x h0 h1
  exact ⟨goodRays_addIndex h0 _, goodRays_addIndex h1 _⟩

end IGBlueprint.Lib.N34_4
