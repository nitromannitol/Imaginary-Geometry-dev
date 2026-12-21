import IGBlueprint.Lib.N26_3Root

-- Imported axiom probe for conditional Node 26.3 root theorem (standard axioms only!).
#print axioms IGBlueprint.Lib.N26_3.scDomain_imp_thickBoundary
#print axioms IGBlueprint.Lib.N26_3.capacity_ge_of_double_crossing
#print axioms IGBlueprint.Lib.N26_3.recovers_plane
#print axioms IGBlueprint.Lib.N26_3.n26_3_of_premises

-- Check exact signature compatibility with frozen `IGBlueprint.n26_3` (modulo `scDomain` unfolding).
example {Ω : Type} [MeasurableSpace Ω] (b : IGBlueprint.Background) (k : ℝ)
    (P : MeasureTheory.Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → IGBlueprint.Fld b.U)
    (γ : Ω → ℕ → IGBlueprint.Ray)
    (hd : IGBlueprint.denseList b.U z)
    (hs : IGBlueprint.SameField b k P z (fun _ => θ) h γ)
    (hExitPrem : b.U ≠ ⊤ → ∀ i, IGBlueprint.Lib.N26_3.ProperExitPremise (IGBlueprint.Seed.flow k 0 0)
      (IGBlueprint.around b.U (z i)) (fun w => b.m (w + z i) + θ * (IGBlueprint.Seed.flow k 0 0).σ))
    (hIdxPrem : b.U ≠ ⊤ → ∀ i, IGBlueprint.Lib.N26_3.IndicesRecoverPremise k
      (IGBlueprint.around b.U (z i)) (fun w => b.m (w + z i) + θ * (IGBlueprint.Seed.flow k 0 0).σ)) :
    let Z := fun x => IGBlueprint.geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, IGBlueprint.divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → IGBlueprint.Recovers P Z h) ∧
    (b.U ≠ ⊤ → (((∃ f, IGBlueprint.IsUniformization f IGBlueprint.disc (IGBlueprint.onSphere b.U)) →
      IGBlueprint.thickBoundary b.U) ∧
      (IGBlueprint.thickBoundary b.U → large))) :=
  IGBlueprint.Lib.N26_3.n26_3_of_premises b k P z θ h γ hd hs hExitPrem hIdxPrem
