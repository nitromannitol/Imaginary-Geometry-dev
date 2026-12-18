import IGBlueprint.Lib.N30_1PairTests

/-! The deterministic conclusion of the finite-arc argument of 30.1
with its geometric inputs stated as finite common-interval ends,
absence of opposite-side switches at other contacts, and circular
uniformization of every complementary face. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_1FiniteRecordGeometry

/-- A finite simple recorded network with the stated local contact
geometry has the exact frozen finite-exception property in every
face of a smooth bounded window. -/
theorem finiteExceptions_of_no_switch {m : ℕ} {V : Window}
    (hV : smoothBoundary V) (hVc : IsCompact (closure (points V)))
    (c : Fin m → Curve) (hSimple : ∀ i, (c i).Simple)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (hVtrace : ∀ i, (c i).finiteTrace ⊆ points V)
    (hUniform : ∀ (S : Finset (Fin m)) (A : Set ℂ),
      IsComp (points V \ ⋃ i ∈ S, (c i).finiteTrace) A →
      ∃ (O : Set ℂ) (F : SphereMap), circularDomain O ∧ Extended F (pt '' O) (pt '' A))
    (hShared : ∀ i j : Fin m, i ≠ j →
      (frontier (interior ((value ∘ (c i).run) ⁻¹' (c j).finiteTrace))).Finite)
    (hCross : ∀ i j : Fin m, i ≠ j → ∃ Bad : Set ℂ, Bad.Finite ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, value ((c i).run τ) ∈ (c j).finiteTrace →
        value ((c i).run τ) ∉ Bad →
        ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value ((c i).run τ) ∧ IsOpen N ∧ F 0 ∈ N ∧
          (∀ z ∈ N, z ∈ (c j).finiteTrace ↔ (F.symm z).im = 0) ∧
          ¬ ((∃ᶠ v in 𝓝[<] τ, 0 < (F.symm (value ((c i).run v))).im) ∧
              ∃ᶠ v in 𝓝[>] τ, (F.symm (value ((c i).run v))).im < 0) ∧
          ¬ ((∃ᶠ v in 𝓝[<] τ, (F.symm (value ((c i).run v))).im < 0) ∧
              ∃ᶠ v in 𝓝[>] τ, 0 < (F.symm (value ((c i).run v))).im))
    {A : Set ℂ} (hA : IsComp (points V \ ⋃ i, (c i).finiteTrace) A) :
    finiteExceptions c V A := by
  have hA' : IsComp (points V \ ⋃ i ∈ (Finset.univ : Finset (Fin m)), (c i).finiteTrace) A := by
    simpa using hA
  obtain ⟨O,F,hO,hF,hE⟩ := N30_1LocalSideInduction.finiteExceptions_of_pairwise_side_tests
    hV hVc c hSimple hfin hVtrace hUniform (N30_1PairTests.pairwise_tests_of_no_switch
      c hSimple hfin hShared hCross) Finset.univ A hA'
  refine ⟨O,F,hO,hF,hE.subset ?_⟩
  rintro x ⟨hx,hfr,hbad⟩
  exact ⟨hx,hfr,fun ⟨i,_,hi⟩ => hbad ⟨i,hi⟩⟩

end IGBlueprint.Lib.N30_1FiniteRecordGeometry
