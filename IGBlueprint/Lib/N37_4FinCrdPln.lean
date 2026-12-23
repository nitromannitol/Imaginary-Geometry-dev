import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N37_4FinPsC

/-!
# Node 37.4, `LensStep`: a property of the field in all lenses of the plane at once

`T` is a measurable set of fields which has full measure for the field of the cone. `plane_tests`: for the plane pair, almost surely the
grounded field in the coordinate of every based scaled lens of the first ray is in `T`. The proof is the one of the graph statement of 29.8 in
the plane, for a graph which is changed off `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane

/-- A measurable map which agrees with `G` exactly on `T`. -/
theorem exists_mark {G : HField → Curve} (hG : Measurable G) {T : Set HField} (hT : MeasurableSet T) :
    ∃ F : HField → Curve, Measurable F ∧ ∀ f, F f = G f ↔ f ∈ T := by
  classical
  have := N1_2.curve_msc
  let c₀ : Curve := Curve.const (pt 0)
  let c₁ : Curve := Curve.const (pt 1)
  have h0 : ∀ z : ℂ, (Curve.const (pt z)).finish = pt z := fun z => finish_ofFun (F := fun _ => pt z) continuousOn_const
  have h01 : c₀ ≠ c₁ := fun h => by
    have h1 := (h0 0).symm.trans ((congrArg Curve.finish h).trans (h0 1))
    exact zero_ne_one (OnePoint.coe_injective h1)
  let K : HField → Curve := (G ⁻¹' {c₀}).piecewise (fun _ => c₁) fun _ => c₀
  have hK : ∀ f, K f ≠ G f := fun f => by
    by_cases h : f ∈ G ⁻¹' {c₀}
    · rw [show K f = c₁ from piecewise_eq_of_mem _ _ _ h, show G f = c₀ from h]; exact h01.symm
    · rw [show K f = c₀ from piecewise_eq_of_notMem _ _ _ h]; exact fun h2 => h h2.symm
  refine ⟨T.piecewise G K, hG.piecewise hT (measurable_const.piecewise (hG (measurableSet_singleton _)) measurable_const), fun f => ?_⟩
  by_cases h : f ∈ T
  · rw [piecewise_eq_of_mem _ _ _ h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact ⟨fun h2 => absurd h2 (hK f), fun h2 => absurd h2 h⟩

/-- **A property of the cone field holds in all lenses of the plane at once.** -/
theorem plane_tests {p : Seed} {θ : Fin 2 → ℝ} {T : Set HField} (hT : MeasurableSet T)
    (hT1 : ∀ᵐ f ∂(coneHeights p ((θ 1 - θ 0) * p.σ)).law, f ∈ T) (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ l : Lens, l.based p (θ 0) (γ x 0).ground → l.scaled → l.field p (θ 1) ((γ x 0).groundField p (h x)) ∈ T := by
  obtain ⟨F, hF1, hF2⟩ := exists_mark (measurable_graph hp ((θ 1 - θ 0) * p.σ)) hT
  have h1 := @N29_2Closed.n29_1_of @N27_5Closed.n27_5 N28_2Proof.n28_2
  have h2 := @N29_2Closed.n29_2_of @N27_5Closed.n27_5 N28_2Proof.n28_2
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  obtain ⟨ν, κ, Z, hν, hκ, hZ, hdis, hread, hF⟩ := exists_fibres h1 h2
    (@N29_5Closed.n29_5_of @N27_5Closed.n27_5 N28_2Proof.n28_2) banks S' hstd hd
  have a1 := all_lenses hasCode (p := p) (θ := θ 0) (φ := θ 1) (measurable_graph hp ((θ 1 - θ 0) * p.σ)) (ν := ν) (κ := κ)
    (hF.mono fun a ha => ⟨ha.clean, ha.pair, fun l hl hs => N29_8Fib.fibre_graph hp hk hd ha l hl hs⟩)
  have a2 := all_lenses hasCode (p := p) (θ := θ 0) (φ := θ 1) hF1 (ν := ν) (κ := κ)
    (hF.mono fun a ha => ⟨ha.clean, ha.pair, fun l hl hs => by
      have b1 := (ha.law l hl)
      rw [← b1.2] at hT1
      filter_upwards [N29_8Fib.fibre_graph hp hk hd ha l hl hs, ae_of_ae_map b1.1 hT1] with y b2 b3
      rw [b2]; exact ((hF2 _).2 b3).symm⟩)
  rw [← hdis] at a1 a2
  have h3 : ∀ᵐ x ∂P.map R, ∀ l : Lens, l.based p (θ 0) (we x 0).sequence → l.scaled →
      l.field p (θ 1) (gr p Prod.fst wj x) ∈ T := by
    filter_upwards [ae_of_ae_map hZ.aemeasurable a1, ae_of_ae_map hZ.aemeasurable a2, hread,
      N29_8Geo.ae_pair h1 h2 hp hk S'.fam hd, S'.frozen, S'.nice, S'.nu_fine] with x h4 h4' h5 h6 h7 h8 h9 l hl hs
    rw [h5.1, h5.2.1, h5.2.2] at h4 h4'
    have h10 := h6 _ _ (h8 0).2 h9 h7.1 h7.2.1
    exact (hF2 _).1 ((h4' h10 l hl hs).symm.trans (h4 h10 l hl hs))
  filter_upwards [ae_of_ae_map hR.aemeasurable h3, hRe, S.frozen] with x h4 h5 h6 l hl hs
  rw [h5] at h4
  rw [h6.1] at hl
  rw [h6.2.2]
  exact h4 l hl hs

end IGBlueprint.Lib.N37_4Fin
