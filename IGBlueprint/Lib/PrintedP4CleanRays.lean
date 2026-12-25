import IGBlueprint.Lib.PrintedP4SharedProof
import IGBlueprint.Lib.PrintedP4K5Rule
import IGBlueprint.Lib.N29_11Towers
import IGBlueprint.Lib.PrintedP4SharedAt

/-!
# Theorem 1.9, shared stretches: two lines of one ordinary field

The rule and the matching of Theorem 1.7 at every common point of two interior lines, in the plane
and in a proper domain, and from it: two such lines which run together do not separate.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}

/-- Two rays of one whole-plane field: the rule and the matching at every common point. -/
theorem plane_ray_rule (hk : flowing k) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray} (hh : HasLawOn P h (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k)))
    (hs : ∀ i, RaySample (.plane (IGBlueprint.Lib.N28_4Fin.sd k).r) (IGBlueprint.Lib.N28_4Fin.sd k) P
      (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, ∀ s t,
      let A := Passage.ray ⊤ (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray ⊤ (z 1) (γ x 1) k (θ 1)
      A.pairedAt B s t → MeetRule k A B s t ∧ MeetRule k B A t s := by
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N27_5Closed.n27_5
  have h28 : IGBlueprint.Lib.N28_4Fin.Frozen28_2 := IGBlueprint.Lib.N28_2Proof.n28_2
  obtain ⟨-, ⟨F, hF⟩, -⟩ := IGBlueprint.Lib.N28_4Fin.graph28_3 h27 h28 hk
  have hp := IGBlueprint.Lib.N28_4Fin.good hk
  have H : ∀ i, ∃ S, K5.Aligned k F (θ i) (z i) S ∧ ∀ᵐ x ∂P, γ x i = S (h x) := fun i => by
    obtain ⟨S, -, -, hSa⟩ := IGBlueprint.Lib.N28_4Fin.exists_sample hp hF (z i) (θ i)
    obtain ⟨R, -, h1, h2⟩ := IGBlueprint.Lib.N28_4Fin.exists_ray_sample hk hF (θ i) (z i)
    refine ⟨R, ⟨h1, h2⟩, ?_⟩
    have e : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), R g = S g :=
      IGBlueprint.Lib.N28_4Fin.sample_eq hF hSa (h := id) ⟨aemeasurable_id, Measure.map_id⟩ h1
    rw [← hh.2] at e
    filter_upwards [IGBlueprint.Lib.N28_4Fin.sample_eq hF hSa hh (hs i), ae_of_ae_map hh.1 e] with x a b
    rw [a, b]
  choose S hS hγ using H
  have l := K5.plane_local h27 h28 hk hF (hS 0) (hS 1)
  have l' := K5.plane_local h27 h28 hk hF (hS 1) (hS 0)
  rw [← hh.2] at l l'
  filter_upwards [hγ 0, hγ 1, ae_of_ae_map hh.1 l, ae_of_ae_map hh.1 l'] with x e0 e1 r r'
  intro s t A B hpair
  have eA : A = K5.pas k (θ 0) (z 0) (S 0) (h x) := by
    show Passage.ray ⊤ (z 0) (γ x 0) k (θ 0) = _
    rw [e0]; rfl
  have eB : B = K5.pas k (θ 1) (z 1) (S 1) (h x) := by
    show Passage.ray ⊤ (z 1) (γ x 1) k (θ 1) = _
    rw [e1]; rfl
  have hpair' : B.pairedAt A t s := ⟨hpair.2.1, hpair.1, hpair.2.2.symm⟩
  rw [eA, eB] at hpair hpair' ⊢
  obtain ⟨O, G, c⟩ := r s t hpair
  obtain ⟨O', G', c'⟩ := r' t s hpair'
  exact ⟨K5.meetRule_of_local (IGBlueprint.Lib.N27_5.transfer hk hpair c),
    K5.meetRule_of_local (IGBlueprint.Lib.N27_5.transfer hk hpair' c')⟩

/-- Two interior lines of one ordinary field, in any domain: the rule at every common point. -/
theorem ordinary_ray_rule (b : Background) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin 2 → Ray) (hf : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ s t,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      A.pairedAt B s t → MeetRule k A B s t ∧ MeetRule k B A t s := by
  obtain ⟨hk, hfits, -, hh, hs⟩ := hf
  by_cases hU : b.U = ⊤
  · have hb := IGBlueprint.Lib.N29_11.flow_plane hk hfits hU
    subst hb
    exact plane_ray_rule hk z θ hh hs
  · obtain ⟨U, m, g⟩ := b
    obtain ⟨hv, hc, -⟩ := hfits
    obtain ⟨hG, -, hm, hg⟩ := hv.resolve_right fun h => hU h.1
    change g = .absolute at hg
    subst hg
    change U ≠ ⊤ at hU
    have hh' : HasLawOn P h (gffLaw U m) := by
      have e : (⟨U, m, .absolute⟩ : Background).law = gffLaw U m := ite_eq_right hU
      exact e ▸ hh
    exact two_ray_rule (P := P) (k := k) (U := U) (m := m) hk z θ hG hU hc hm (h := h) (γ := γ) hh' hs

/-- Two interior lines of one ordinary field which run together do not separate. -/
theorem ordinary_noLeaving (b : Background) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin 2 → Ray) (hf : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      NoLeaving univ A B ∧ NoLeaving univ B A := by
  have hr := ordinary_ray_rule b z θ h γ hf
  obtain ⟨hk, hfits, -, -, hs⟩ := hf
  have hp : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
  have hfine : ∀ i, ∀ᵐ x ∂P, Fine (around b.U (z i)) (γ x i) := fun i =>
    ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits (hs i)
  filter_upwards [hr, hfine 0, hfine 1] with x r f0 f1
  intro A B
  have pA : IsPath A := f0.isPath
  have pB : IsPath B := f1.isPath
  constructor
  · refine noLeavingOfRule k univ A B isOpen_univ pA.ord pB.ord pA.arc pB.arc fun s hs' t ht he _ => ?_
    have q := (r s t ⟨pA.arc s hs', pB.arc t ht, he⟩).1
    exact ⟨q.1, q.2.1⟩
  · refine noLeavingOfRule k univ B A isOpen_univ pB.ord pA.ord pB.arc pA.arc fun s hs' t ht he _ => ?_
    have q := (r t s ⟨pA.arc t ht, pB.arc s hs', he.symm⟩).2
    exact ⟨q.1, q.2.1⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.ordinary_noLeaving
