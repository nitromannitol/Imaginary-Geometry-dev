import MoT.Pf.S01_M10
import MoT.Pf.S01_M11

/-!
# Proposition 1.1 (Moore)

The quotient of the sphere by a closed relation with connected classes is a sphere if and only if no
class separates. Necessity is `compl_connected_of_sphere`. For sufficiency the quotient and the quotient
by equality are both sphere-like, so they are homeomorphic, and the second one is the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Function Topology MoT.Top MoT.Top.Moore

namespace MoT.Pf.S01_T1

/-- **Proposition 1.1.** The form of the proof map, without the hypothesis that no class is everything:
if one is, both sides are false. -/
theorem prop_1_1_of_nodes (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ := by
  refine ⟨fun h a => MoT.Pf.S01_M11.compl_connected_of_sphere r hclosed hconn h a, fun h => ?_⟩
  have hs : ∀ a : S2, {b | (⊥ : Setoid S2) a b} = {a} := fun a => by
    ext b; exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  have h₀ : SphereLike (Quotient (⊥ : Setoid S2)) := MoT.Pf.S01_M1.sphereLike_quotient ⊥
    isClosed_diagonal (fun a => hs a ▸ isConnected_singleton)
    (fun a => hs a ▸ MoT.Pf.S01_M1.isConnected_compl_point a)
  let e : S2 ≃ Quotient (⊥ : Setoid S2) :=
    Equiv.ofBijective (Quotient.mk _) ⟨fun a b h => Quotient.exact h, Quotient.mk_surjective⟩
  have he : IsInducing e := ⟨by
    refine le_antisymm (continuous_quotient_mk').le_induced fun U hU => ?_
    refine ⟨Quotient.mk _ '' U, ?_, e.injective.preimage_image U⟩
    change IsOpen (Quotient.mk _ ⁻¹' (Quotient.mk _ '' U))
    exact (e.injective.preimage_image U).symm ▸ hU⟩
  obtain ⟨f⟩ := MoT.Pf.S01_M10.SphereLike.homeomorph
    (MoT.Pf.S01_M1.sphereLike_quotient r hclosed hconn h) h₀
  exact ⟨f.trans (e.toHomeomorphOfIsInducing he).symm⟩

/-- **Proposition 1.1** (Moore; DMS 1.8). For a closed equivalence relation on the sphere with
connected classes, none of them the whole sphere, the quotient is a sphere if and only if every class
has connected complement. -/
theorem prop_1_1 (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (_hproper : ∀ a, {b | r a b} ≠ univ) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ :=
  prop_1_1_of_nodes r hclosed hconn

end MoT.Pf.S01_T1
