import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.N29_11LiftRules

/-!
# Node 29.11: the lifted pair

Two rays with different seeds in the plane give two towers about one seed and a lift of the
other ray, obeying the rules. The contact rule for two seeds is taken as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1
open IGBlueprint.Lib.N28_4 (TwoSeedRule)

theorem liftPair_of_rule {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {k : ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U}
    {γ : Ω → Fin 2 → Ray} (hf : SameField b k P z θ h γ)
    (hu : b.U = ⊤) (hz : z 0 ≠ z 1)
    (h01 : TwoSeedRule k (θ 0) (θ 1)) (h11 : TwoSeedRule k (θ 1) (θ 1)) :
    ∀ᵐ x ∂P, ∃ (F G : ℤ → ℝ → ℂ) (q : ℝ → ℂ),
      Arrangement (Pairs b.U k z θ (γ x)) F G q ∧ Rules F G q := by
  obtain ⟨hk, hfit, hP, hh, hs⟩ := hf
  obtain ⟨Y, hY⟩ := aux_sample (θ 1) hk hfit hu hP hh (hs 0)
  filter_upwards [towers hk hfit hu hP hh (hs 0) hY,
    ae_tame hk hfit hu hP hh (hs 0), ae_tame hk hfit hu hP hh (hs 1),
    ae_tame hk hfit hu hP hh hY, lift_path hz hk hfit hu hP hh (hs 1),
    h01 b P h hfit hu hP hh (z 0) (z 1) _ _ hz (hs 0) (hs 1),
    h11 b P h hfit hu hP hh (z 0) (z 1) _ _ hz hY (hs 1)]
    with x ht t0 t1 t2 hlift m01 m21
  obtain ⟨q, hq, hqb⟩ := hlift
  obtain ⟨hF, hG, hj⟩ := ht
  have rF := rules_lift hk t0 t1 hF hq hqb m01.2.2
  have rG := rules_lift hk t2 t1 hG hq hqb m21.2.2
  refine ⟨fun i t => deck i (Ray.logPath ⊤ (γ x 0) t), fun i t => deck i (Ray.logPath ⊤ (Y x) t),
    q, ⟨hF, hG, hq, hj, ?_⟩, fun i => ⟨(rG i).1, (rG i).2.2 rfl⟩,
    fun i => ⟨(rF i).1, (rF i).2.1⟩⟩
  intro p hp
  unfold Pairs at hp
  rw [hu] at hp
  exact pairs_lift t0 t1 hF hq hqb p hp

end IGBlueprint.Lib.N29_11
