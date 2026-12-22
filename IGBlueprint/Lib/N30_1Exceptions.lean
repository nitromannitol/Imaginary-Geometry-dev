import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1CircularFiber

/-! Finitely many exceptional physical points give the finite exceptional prime ends in 30.1. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1Exceptions

/-- Given a circular extended chart, a finite set of exceptional physical values is enough
for the frozen conclusion. The punctured target cover is needed only at those values. -/
theorem finiteExceptions_of_bad_values {m : ℕ} {c : Fin m → Curve} {V : Window}
    {O A : Set ℂ} {F : SphereMap} {L B : Region}
    (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A))
    (hAc : IsCompact (closure A)) (hL : IsClosed L) (hLfr : pt '' frontier A ⊆ L)
    (hLdis : Disjoint (pt '' A) L) (hB : B.Finite)
    (hcover : ∀ p ∈ B, ∃ T : Set Region, T.Finite ∧ (∀ C ∈ T, IsPreconnected C) ∧
      L \ {p} = ⋃₀ T)
    (hgood : ∀ x ∈ frontier O, F (pt x) ∉ B →
      localCoord F x ∈ frontier (points V) ∨ ∃ i, oneSidedAccess (c i) A O (localCoord F) x) :
    finiteExceptions c V A := by
  have hA : IsOpen A := OnePoint.isOpen_image_coe.mp hF.1.2.1.1
  have hfin : ∀ p ∈ B, (frontier O ∩ (F ∘ pt) ⁻¹' {p}).Finite := by
    intro p hp
    obtain ⟨T, hT, hpre, he⟩ := hcover p hp
    letI := hT.fintype
    obtain ⟨l, a, r, hpos, hdis, hEq⟩ := hO
    have hF' := hF
    rw [hEq] at hF' ⊢
    exact N30_1CircularFiber.finite_fiber_of_circular_chart a r hpos hdis
      hF' hA hAc hL hLfr hLdis p (fun C : T => C.1) (fun C => hpre C C.2)
      (he.trans sUnion_eq_iUnion)
  refine ⟨O, F, hO, hF, (hB.biUnion hfin).subset ?_⟩
  rintro x ⟨hx, hfr, hbad⟩
  have hFx : F (pt x) ∈ B := by
    by_contra hn
    exact (hgood x hx hn).elim hfr hbad
  exact mem_iUnion₂.mpr ⟨F (pt x), hFx, hx, mem_singleton _⟩

end IGBlueprint.Lib.N30_1Exceptions
