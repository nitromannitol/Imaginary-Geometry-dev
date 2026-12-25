import IGBlueprint.Lib.N76_5InitBase
import IGBlueprint.Lib.N76_5Tail

/-! Two cone samples with the beads of the bridge pull back to one field where both charts are
defined. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (pt_continuous pt_injective)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The strip chart of a welded disk of the bridge. -/
theorem bridge_strip {T : ℝ} {D' : BeadSequence} {E : ℕ → QuantumBead} {A : Curve} {n₁ : ℕ}
    (X : Bridge T D' E A n₁) {i : ℕ} (hi : (D' i).1 ∈ Ioo 0 T) :
    DifferentiableOn ℂ (localCoord (E i).strip) stripArea ∧
      InjOn (localCoord (E i).strip) stripArea ∧
      (∀ z ∈ stripArea, (E i).strip (pt z) = pt (localCoord (E i).strip z)) ∧
      pt '' (localCoord (E i).strip '' stripArea) = (E i).openDisk := by
  have := strip_conformal X.M i
  rwa [diag_in (D := D') (E := E) (n₁ := n₁) hi] at this

/-- A cone field pulled back through its chart carries the fields of the bridge beads. -/
theorem cone_bead {γ T : ℝ} {D' : BeadSequence} {E : ℕ → QuantumBead} {A : Curve} {n₁ : ℕ}
    (X : Bridge T D' E A n₁) {D : BeadSequence} {B : Curve} {h : PlaneField} (G : Good γ D B h)
    {m n : ℕ} {yL yR : ℝ} {f : SphereMap} (S : SideChart γ T D' E A D B m yL yR f n)
    {V : Window} (hV : ∀ z ∈ points V, pt z ∈ initSide (E m) yL yR)
    (hgd : DifferentiableOn ℂ (localCoord f) (points V)) (hgi : InjOn (localCoord f) (points V))
    {i : ℕ} (hi : (D' i).1 ∈ Ioo 0 T) (him : (D' i).1 ≤ (D' m).1) :
    BeadOn γ V (pulled hgd hgi (dens γ (localCoord f)) h) (localCoord (E i).strip)
      (D' i).2.field := by
  obtain ⟨M'⟩ := maps_exist G.chain
  obtain ⟨i', ht, hf⟩ := S.beads i hi him
  obtain ⟨d1, i1, e1, -⟩ := bridge_strip X hi
  obtain ⟨d2, i2, -, -⟩ := strip_conformal M' i'
  have P := (G.res i').1.2
  rw [hf] at P
  refine pulled_bead hgd hgi ⟨d1, i1⟩ ⟨d2, i2⟩ P fun z hz hs => ?_
  have e : pt (localCoord (E i).strip z) = (E i).strip (pt z) := (e1 z hz).symm
  have key := S.strip i i' ht.symm him z (subset_closure hz)
    (subset_closure (e ▸ hV _ hs))
  change value (f (pt (localCoord (E i).strip z))) = value ((D i').2.strip (pt z))
  rw [e, key]

/-- Two cone samples pull back to the same field where both charts are defined. -/
theorem cone_agree {γ T : ℝ} {D' : BeadSequence} {E : ℕ → QuantumBead} {A : Curve} {n₁ : ℕ}
    (X : Bridge T D' E A n₁) {D : BeadSequence} {B : Curve} {h : PlaneField} (G : Good γ D B h)
    {m n : ℕ} {yL yR : ℝ} {f : SphereMap} (S : SideChart γ T D' E A D B m yL yR f n)
    {D₂ : BeadSequence} {B₂ : Curve} {h₂ : PlaneField} (G₂ : Good γ D₂ B₂ h₂)
    {m₂ n₂ : ℕ} {yL₂ yR₂ : ℝ} {f₂ : SphereMap}
    (S₂ : SideChart γ T D' E A D₂ B₂ m₂ yL₂ yR₂ f₂ n₂) (V : Window)
    (hV : ∀ z ∈ points V, pt z ∈ initSide (E m) yL yR ∧ pt z ∈ initSide (E m₂) yL₂ yR₂ ∧ z ≠ 0)
    (hgd : DifferentiableOn ℂ (localCoord f) (points V)) (hgi : InjOn (localCoord f) (points V))
    (hgd₂ : DifferentiableOn ℂ (localCoord f₂) (points V))
    (hgi₂ : InjOn (localCoord f₂) (points V)) :
    pulled hgd hgi (dens γ (localCoord f)) h =
      pulled hgd₂ hgi₂ (dens γ (localCoord f₂)) h₂ := by
  have dis : ∀ i j : ℕ, (D' i).1 ∈ Ioo 0 T → (D' j).1 ∈ Ioo 0 T → ∀ p, p ∈ (E i).openDisk →
      p ∈ (E j).openDisk → i = j := fun i j hi hj p h1 h2 =>
    X.P.disj i hi j hj p
      (by rwa [diag_in (D := D') (E := E) (n₁ := n₁) hi])
      (by rwa [diag_in (D := D') (E := E) (n₁ := n₁) hj])
  refine eq_of_beads (γ := γ) (E := pt ⁻¹' A.trace) ?_ ?_
    (ι := {i // (D' i).1 ∈ Ioo 0 T ∧ (D' i).1 ≤ (D' m).1 ∧ (D' i).1 ≤ (D' m₂).1})
    (fun i => localCoord (E i.1).strip) (fun i => (D' i.1).2.field)
    (fun i => ⟨(bridge_strip X i.2.1).1, (bridge_strip X i.2.1).2.1⟩)
    (fun i => cone_bead X G S (fun z hz => (hV z hz).1) hgd hgi i.2.1 i.2.2.1)
    (fun i => cone_bead X G₂ S₂ (fun z hz => (hV z hz).2.1) hgd₂ hgi₂ i.2.1 i.2.2.2) ?_ ?_
  · refine null_transport G.null hgd hgi fun z hz hA => ?_
    have h1 := (hV z hz).1
    have e : pt (localCoord f z) = f (pt z) := pt_value (side_ne_pole S h1)
    change pt (localCoord f z) ∈ B.trace
    rw [e]
    exact S.trace _ h1 hA
  · exact neg_sub
      (pulled_sob hgd hgi G.sob V le_rfl
        (fun z hz => side_coord_ne_zero S (hV z hz).1 (hV z hz).2.2) _
        fun φ => (pulled_restrict le_rfl hgd hgi hgd hgi h φ).symm)
      (pulled_sob hgd₂ hgi₂ G₂.sob V le_rfl
        (fun z hz => side_coord_ne_zero S₂ (hV z hz).2.1 (hV z hz).2.2) _
        fun φ => (pulled_restrict le_rfl hgd₂ hgi₂ hgd₂ hgi₂ h₂ φ).symm)
  · intro i j
    by_cases hd : Disjoint (localCoord (E i.1).strip '' stripArea)
        (localCoord (E j.1).strip '' stripArea)
    · exact Or.inr hd
    obtain ⟨w, h1, h2⟩ := not_disjoint_iff.1 hd
    have e : i.1 = j.1 := dis i.1 j.1 i.2.1 j.2.1 (pt w)
      ((bridge_strip X i.2.1).2.2.2 ▸ mem_image_of_mem _ h1)
      ((bridge_strip X j.2.1).2.2.2 ▸ mem_image_of_mem _ h2)
    exact Or.inl (by rw [e])
  · intro w hw hA
    obtain ⟨i, hi, him, h1⟩ := S.cover _ (hV w hw).1 hA
    obtain ⟨j, hj, hjm, h2⟩ := S₂.cover _ (hV w hw).2.1 hA
    have e : i = j := dis i j hi hj _ h1 h2
    refine ⟨⟨i, hi, him, e ▸ hjm⟩, ?_⟩
    rw [← (bridge_strip X hi).2.2.2] at h1
    exact pt_injective.mem_set_image.1 h1

end IGBlueprint.Lib.N76_5Tail.Init
