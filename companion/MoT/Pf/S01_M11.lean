import MoT.Pf.S01_M1

/-!
# Necessity: a class of a sphere quotient does not separate

The complement of a point of the sphere is connected, and a closed map with connected fibres has
    connected
preimages of open connected sets.
-/

open Set Function Topology MoT.Top MoT.Top.Moore

namespace MoT.Pf.S01_M11

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed surjection with preconnected fibres pulls a preconnected set back to a preconnected
    set. -/
theorem isPreconnected_preimage {f : X → Y} (hf : IsClosedMap f) (hs : Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) {C : Set Y} (hC : IsPreconnected C) :
    IsPreconnected (f ⁻¹' C) := by
  intro u v hu hv hsub hnu hnv
  by_contra hne
  have one : ∀ y ∈ C, f ⁻¹' {y} ⊆ u ∨ f ⁻¹' {y} ⊆ v := by
    intro y hy
    have hF : f ⁻¹' {y} ⊆ f ⁻¹' C := preimage_mono (singleton_subset_iff.2 hy)
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨a, ha, hau⟩ := not_subset.1 h1
    obtain ⟨b, hb, hbv⟩ := not_subset.1 h2
    obtain ⟨c, hc, hcu⟩ := hfib y u v hu hv (hF.trans hsub)
      ⟨b, hb, (hsub (hF hb)).resolve_right hbv⟩ ⟨a, ha, (hsub (hF ha)).resolve_left hau⟩
    exact hne ⟨c, hF hc, hcu⟩
  have side : ∀ w : Set X, ∀ y, f ⁻¹' {y} ⊆ w → y ∈ (f '' wᶜ)ᶜ := by
    rintro w y h ⟨x, hx, rfl⟩
    exact hx (h rfl)
  have back : ∀ w : Set X, ∀ x, f x ∈ (f '' wᶜ)ᶜ → x ∈ w := fun w x h =>
    by_contra fun hx => h ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hau⟩ := hnu
  obtain ⟨b, hb, hbv⟩ := hnv
  obtain ⟨y, hyC, hyu, hyv⟩ := hC (f '' uᶜ)ᶜ (f '' vᶜ)ᶜ (hf _ hu.isClosed_compl).isOpen_compl
    (hf _ hv.isClosed_compl).isOpen_compl
    (fun y hy => (one y hy).imp (side u y) (side v y))
    ⟨f a, ha, side u _ ((one _ ha).resolve_right fun h => hne ⟨a, ha, hau, h rfl⟩)⟩
    ⟨f b, hb, side v _ ((one _ hb).resolve_left fun h => hne ⟨b, hb, h rfl, hbv⟩)⟩
  obtain ⟨x, rfl⟩ := hs y
  exact hne ⟨x, hyC, back u x hyu, back v x hyv⟩

/-- **M11.** Necessity: if the quotient is a sphere, no class separates. -/
theorem compl_connected_of_sphere (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (h : IsTopSphere (Quotient r)) (a : S2) :
    IsConnected {b | r a b}ᶜ := by
  obtain ⟨e⟩ := h
  have : T2Space (Quotient r) := e.symm.t2Space
  have hfib : ∀ b, Quotient.mk r ⁻¹' {Quotient.mk r b} = {c | r b c} := fun b => by
    ext c
    exact ⟨fun h => r.symm (Quotient.exact h), fun h => Quotient.sound (r.symm h)⟩
  have hC : IsConnected ({Quotient.mk r a}ᶜ : Set (Quotient r)) := by
    have himg : e.symm '' {e (Quotient.mk r a)}ᶜ = {Quotient.mk r a}ᶜ := by
      rw [image_compl_eq e.symm.bijective, image_singleton, e.symm_apply_apply]
    exact himg ▸ (MoT.Pf.S01_M1.isConnected_compl_point _).image _ e.symm.continuous.continuousOn
  have hpre : {b | r a b}ᶜ = Quotient.mk r ⁻¹' {Quotient.mk r a}ᶜ := by
    rw [preimage_compl, hfib]
  rw [hpre]
  refine ⟨?_, isPreconnected_preimage (Continuous.isClosedMap (continuous_quotient_mk' : Continuous
      (Quotient.mk r)))
    Quotient.mk_surjective (fun y => ?_) hC.isPreconnected⟩
  · obtain ⟨y, hy⟩ := hC.nonempty
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    exact ⟨x, hy⟩
  · obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
    exact (hfib b).symm ▸ (hconn b).isPreconnected

end MoT.Pf.S01_M11
