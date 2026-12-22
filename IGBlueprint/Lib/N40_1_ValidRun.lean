import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1_PrefixLaw
import IGBlueprint.Lib.N40_1_TurnSample
import IGBlueprint.Lib.N40_1_PrefixSnoc
import IGBlueprint.Lib.N40_1_NextChart
import IGBlueprint.Lib.N40_1_HeadChart
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem ValidRun (k x α : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary)
    (hk : flowing k) (hb : b.valid) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hd : D.valid A) (p : List Switch) (θ : ℝ)
    (hp : (∀ j ∈ p, j.1 ∈ A ∧ OwnTest.valid j.2)) (hθ : θ ∈ A) :
    ∀ᵐ h ∂b.law, let c := SwitchState.start k b x h
    let d := c.run k p
    (∀ a j b, p = a ++ j::b → (c.run k a).available k j) → (ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
      d.past.finish = d.chart (pt 0)) ∧
    (d.runs k θ → let a := d.strand k θ; a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life) := by
  have : IsProbabilityMeasure b.law := N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
    (ContinuousOn.locallyIntegrableOn (N42_1WordField.steps_mean_spec hb).1.continuousOn
      QuantumZipper.isOpen_H.measurableSet)
  have hsample : ∀ q : List Switch, (∀ j ∈ q, j.1 ∈ A ∧ OwnTest.valid j.2) → ∀ φ : ℝ,
      ∀ᵐ h ∂b.law, Prefix40 k (SwitchState.start k b x h) q →
        (((SwitchState.start k b x h).run k q).runs k φ →
          let a := ((SwitchState.start k b x h).run k q).strand k φ
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life) := by
    intro q hq φ
    obtain ⟨hE,hG⟩ := PrefixLaw k x α b A D hk hb ha hw hd q hq
    exact (ae_restrict_iff'₀ hE).1
      (TurnSample (b.law.restrict _) k φ hk
        (fun h => (SwitchState.start k b x h).run k q) hG)
  have hchart : ∀ q : List Switch, (∀ j ∈ q, j.1 ∈ A ∧ OwnTest.valid j.2) →
      ∀ᵐ h ∂b.law, Prefix40 k (SwitchState.start k b x h) q →
        let d := (SwitchState.start k b x h).run k q
        ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
          d.past.finish = d.chart (pt 0) := by
    intro q
    induction q using List.reverseRecOn with
    | nil => exact fun _ => ae_of_all _ fun h _ => HeadChart k x b h
    | append_singleton q i ih =>
      intro hq
      have hq' : ∀ j ∈ q, j.1 ∈ A ∧ OwnTest.valid j.2 :=
        fun j hj => hq j (List.mem_append_left _ hj)
      filter_upwards [ih hq', hsample q hq' i.1] with h h1 h2 hpre
      have hs := (PrefixSnoc k _ q i).1.1 hpre
      have hn := NextChart _ k i ⟨h1 hs.1,h2 hs.1⟩ hs.2
      have hrun : (SwitchState.start k b x h).run k (q ++ [i]) =
          SwitchState.step k ((SwitchState.start k b x h).run k q) i := by
        simp [SwitchState.run, List.foldl_append]
      rw [hrun]
      exact hn
  filter_upwards [hchart p hp, hsample p hp θ] with h h1 h2
  intro _ _ hpre
  exact ⟨h1 hpre,h2 hpre⟩

#print axioms ValidRun
end IGBlueprint.Lib.N40_1
