import IGBlueprint.Lib.N72_8FinDefs

/-!
# Node 72.8: `GoStep` from its two halves

`GoInner`: the common start ends over the half-plane. `GoReal`: it ends on the real line, not at the source. The two halves are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin (Clear)
open IGBlueprint.Lib.N59_1Fin (Ahead)

/-- **Two seen curves go on together** at the common starts which end in `Q`. -/
def GoAt (Q : Set Sph) : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∃ S : WalkTests, Full (dual p.K) S ∧ ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧
  ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), Held p S x s X → Held p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → X.run t ∈ Q → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- The half of `GoStep` for the points over the half-plane. -/
def GoInner : Prop := GoAt half

/-- The half of `GoStep` for the points of the real line, not the source. -/
def GoReal : Prop := GoAt (realPt '' {y | y ≠ 0})

theorem Held.mono {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {s : Side} {X : Curve} (hS : ∀ b u, S b u ⊆ S' b u) (h : Held p S x s X) : Held p S' x s X := by
  refine ⟨h.simple, h.half, fun t ht => ?_⟩
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, q⟩ := h.seen t ht
  exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, hS _ _ p13, q⟩

/-- **`GoStep`** from the two halves. -/
theorem goStep_of (h1 : GoInner) (h2 : GoReal) : GoStep := by
  intro p hp hr
  obtain ⟨S, hS, A, hA, k1⟩ := h1 p hp hr
  obtain ⟨S', hS', A', hA', k2⟩ := h2 p hp hr
  refine ⟨fun b u => S b u ∩ S' b u, fun b u hb hu hk => (hS b u hb hu hk).and (hS' b u hb hu hk), A ∩ A', hA.and hA', ?_⟩
  intro x hx y hy s X Y hX hY U e t ht v hv e1 hU
  have hXi := hX.mono fun b u => (inter_subset_left : S b u ∩ S' b u ⊆ S b u)
  have hYi := hY.mono fun b u => (inter_subset_left : S b u ∩ S' b u ⊆ S b u)
  have hXr := hX.mono fun b u => (inter_subset_right : S b u ∩ S' b u ⊆ S' b u)
  have hYr := hY.mono fun b u => (inter_subset_right : S b u ∩ S' b u ⊆ S' b u)
  have hne : ∀ r ∈ Icc (0:ℝ) 1, r ≠ t → X.run t ≠ X.run r := fun r hr' h h' => h (hX.simple (Ioo_subset_Icc_self ht) hr' h').symm
  rcases N7_3Fin.closed_cases (hX.half.2.2 ⟨t, Ioo_subset_Icc_self ht, rfl⟩) with h | h | ⟨z, h⟩
  · exact k1 x hx.1 y hy.1 s X Y hXi hYi U e t ht v hv e1 h hU
  · exact absurd (h.trans hX.half.2.1.symm) (hne 1 ⟨zero_le_one, le_rfl⟩ ht.2.ne')
  · refine k2 x hx.2 y hy.2 s X Y hXr hYr U e t ht v hv e1 ⟨z, fun h0 => ?_, h.symm⟩ hU
    refine hne 0 ⟨le_rfl, zero_le_one⟩ ht.1.ne (h.trans (Eq.trans ?_ hX.half.1.symm))
    rw [h0]; exact congrArg pt Complex.ofReal_zero

end IGBlueprint.Lib.N72_8Fin
