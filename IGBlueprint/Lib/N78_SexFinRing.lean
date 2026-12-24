import IGBlueprint.Lib.N78_SexFinMod
import IGBlueprint.Lib.N78_StubHull

/-!
# 78.1, the lift of the second path: the ring data of a marked cut

`ring_data`: the map of a marked cut is the `cutMap` of a `RingData` with the modulus of the cut, so `N78_RingLift.lift_closed` applies to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CutMap

/-- The ring chart of a cut, in the plane. -/
theorem ring_chart {I : AnnularCut} (hgood : I.outer.good)
    (hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region) :
    InjOn (localCoord I.map) (Rg I.modulus) ∧ DifferentiableOn ℂ (localCoord I.map) (Rg I.modulus) ∧
      localCoord I.map '' Rg I.modulus = value '' I.region := by
  have hfin : ∀ z ∈ Rg I.modulus, I.map (pt z) ≠ pole := fun z hz h =>
    pole_notMem_region hgood (h ▸ hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩ : pole ∈ I.region).1
  refine ⟨fun a ha b hb hab => ?_, fun z hz => ?_, ?_⟩
  · have h : I.map (pt a) = I.map (pt b) := by
      rw [← pt_value (hfin a ha), ← pt_value (hfin b hb)]; exact congrArg pt hab
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h)
  · exact (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt
  · apply Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨_, hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩, rfl⟩
    · rintro w ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hext.1.2.2.1.surjOn hx
      exact ⟨z, hz, rfl⟩

/-- Two cuts with one region have one modulus. -/
theorem modulus_eq {I I' : AnnularCut} (hg : I.outer.good) (hg' : I'.outer.good) (hm : 0 < I.modulus) (hm' : 0 < I'.modulus)
    (h : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region)
    (h' : Extended I'.map (pt '' AnnularCut.ring I'.modulus) I'.region) (hreg : I'.region = I.region) :
    I'.modulus = I.modulus := by
  obtain ⟨hi, hd, him⟩ := ring_chart hg h
  obtain ⟨hi', hd', him'⟩ := ring_chart hg' h'
  rw [hreg] at him'
  set g := localCoord I.map with hgdef
  set g' := localCoord I'.map with hgdef'
  set A := Rg I.modulus with hA
  set A' := Rg I'.modulus with hA'
  have himg : g '' A = g' '' A' := him.trans him'.symm
  have m1 : MapsTo g A (g' '' A') := fun z hz => himg ▸ mem_image_of_mem g hz
  have m2 : MapsTo g' A' (g '' A) := fun z hz => himg.symm ▸ mem_image_of_mem g' hz
  refine ring_unique (m := I.modulus) (m' := I'.modulus) (h := Function.invFunOn g' A' ∘ g)
    (k := Function.invFunOn g A ∘ g') ⟨hm, hm', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd' hi').comp hd m1
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd hi).comp hd' m2
  · exact fun z hz => Function.invFunOn_mem (m1 hz)
  · exact fun z hz => Function.invFunOn_mem (m2 hz)
  · intro z hz
    have h1 : g' (Function.invFunOn g' A' (g z)) = g z := Function.invFunOn_eq (m1 hz)
    show Function.invFunOn g A (g' (Function.invFunOn g' A' (g z))) = z
    rw [h1]
    exact hi.leftInvOn_invFunOn hz
  · intro z hz
    have h1 : g (Function.invFunOn g A (g' z)) = g' z := Function.invFunOn_eq (m2 hz)
    show Function.invFunOn g' A' (g (Function.invFunOn g A (g' z))) = z
    rw [h1]
    exact hi'.leftInvOn_invFunOn hz

/-- **The ring data of a marked cut.** -/
theorem ring_data {I : AnnularCut} (hI : I.marked) (h0 : I.stub.start = pt 0) (hne : I.stub.finish ≠ pt 0) :
    ∃ f : ℂ → ℂ, RingData (chartSet I.outer I.stub) I.modulus f ∧ I.map = cutMap I.outer I.modulus f := by
  obtain ⟨hM, hF, -, hm, hext, -⟩ := hI
  have hFF : stubFill I.stub ⊆ I.outer.region := hF
  obtain ⟨hK, hKc, hnt, hsub, hD, hl⟩ := N78_StubHull.stub_hull hM h0 hne hFF
  obtain ⟨L, hL, f, f1, f2, f3, f4, f5, f6⟩ :=
    N78_RingMap.ring_uniformization (chartSet I.outer I.stub) hK hKc hsub hnt hD hl
  have hR : RingData (chartSet I.outer I.stub) L f := ⟨hL, f1, f2, f3, f4, f5, f6⟩
  set J : AnnularCut := { I with modulus := L } with hJ
  have hJm := cut_map hM hFF hR J rfl rfl rfl
  have hLm : L = I.modulus := modulus_eq (I := I) (I' := J) hM hM hm hL hext hJm.2.1 rfl
  subst hLm
  exact ⟨f, hR, (cut_map hM hFF hR I rfl rfl rfl).1⟩

end IGBlueprint.Lib.N78_SexFin
