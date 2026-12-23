import IGBlueprint.Lib.N5_2FinV

/-!
# Node 5.2 from node 4.1

`n5_2_of` is conditional: its only hypothesis is the frozen statement of node 4.1, written out in
full. Its conclusion is the frozen statement of node 5.2. Only the first clause of 4.1 (the
comparison of two launches in one nest) is used, at the parameter `k` of 5.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-- **Node 5.2 from node 4.1.** -/
theorem n5_2_of
    (h41 : ∀ (q : ℝ) (hq : 0 < q),
      (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
        Equivalent (A.experiment N q) (B.experiment N q) ∧
        ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
      (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
        w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k u v θ : ℝ) (hk : flowing k) (huv : u ≠ v) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ((b.word k u θ).legal → (b.word k v θ).legal →
      ∀ᵐ ω ∂P, NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω)) ∧
    (∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p) :=
  ⟨fun hu hv => clause1 hk (h41 k hk.1).1 hb hh huv hA hB hu hv,
    clause2 hk (h41 k hk.1).1 hb hh hA hB⟩

end IGBlueprint.Lib.N5_2Fin
