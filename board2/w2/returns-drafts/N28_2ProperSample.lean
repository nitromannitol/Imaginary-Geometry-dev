import IGBlueprint.Lib.N28_2ActualLocalArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The conic sample is already centered at its singular seed. -/
theorem around_zero (U : Window) : around U 0=U := by
  by_cases h : U=⊤
  · subst U
    simp [around]
  · ext w
    change w∈points (around U 0) ↔ w∈points U
    unfold around
    rw [if_neg h]
    change w∈interior {v : ℂ | v+0∈points U} ↔ _
    simpa only [add_zero,U.isOpen.interior_eq]

/-- The frozen proper background and sample hypotheses imply the
simultaneous geometric and normalized local-arc assertions on the
true ray, through all recorded compact exits. -/
theorem ae_proper_sample_geometry {Ω : Type*} [MeasurableSpace Ω] {p : Seed}
    (hp : p.good) (hk : p.q<4) {b : Background} (hb : b.fits p) (hU : b.U≠⊤)
    {P : Measure Ω} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hs : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, ∀ j : ℤ,
      let a := Passage.fromRay b.U 0 (γ x) p θ j
      IsOpen a.I ∧ OrdConnected a.I ∧ ContinuousOn a.pos a.I ∧ ∀ s∈a.I,a.localArc s := by
  have hProper := hb.1.resolve_right fun hh => hU hh.1
  have hDat : properData (around b.U 0) (fun w => b.m (w+0)+θ*p.σ) := by
    rw [around_zero]
    refine ⟨hProper.1,hb.2.1,hs.1,hU,?_⟩
    intro w hw
    simpa only [add_zero] using (hProper.2.2.1 w hw).add (InnerProductSpace.harmonicAt_const (θ*p.σ))
  have hsample := hs.2.2
  simp only [if_neg hU] at hsample
  have hG := (ae_reference_passage_geometry hp hk hDat θ).and (ae_maximal_localArc hp hk hDat θ)
  have hAE := ae_of_ae_map hsample.1 (hsample.2.symm ▸ hG)
  filter_upwards [hAE] with x hx
  intro j
  exact ⟨(hx.1 j).1,(hx.1 j).2.1,(hx.1 j).2.2,hx.2 j⟩

end IGBlueprint.Lib.N28_2
