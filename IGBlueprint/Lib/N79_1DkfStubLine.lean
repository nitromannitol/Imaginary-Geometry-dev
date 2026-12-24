import IGBlueprint.Lib.N79_1DkfStubRoot
import IGBlueprint.Lib.N28_1FinGood

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubLine.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-! 79.1, piece (b) of `stub_along`: `PartLine`. -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib

theorem partLine (p : PairParameters) (hp : p.good) : PartLine p := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  filter_upwards [hcan] with x hx
  have hg : x.1.generated := fun T => (hx.2 T).1
  have htr : recTrace (x.1.record p.ρ 1) = x.1.trace 1 := by
    change insert 0 ((fun s => x.1.η (min s 1)) '' Iic 1) = insert 0 (x.1.η '' Iic 1)
    congr 1
    refine image_congr fun s hs => ?_
    rw [min_eq_left hs]
  have hchart : ∀ u ∈ D \ {0}, sChart p x u = localCoord (x.1.inv 1) u := by
    intro u hu
    change (D \ {0}).indicator (localCoord (exteriorInverse (recTrace (x.1.record p.ρ 1)) 1)) u = _
    rw [indicator_of_mem hu, htr]
    rfl
  have h1 := (hg 1).2.2.2 1 le_rfl
  obtain ⟨⟨hext, hpole, -⟩, -⟩ := h1.2.1
  have hbij : BijOn (x.1.inv 1) disc (PlaneRay.domain x.1 1) := hext.1.2.2.1
  refine ⟨?_, ?_, N28_1Fin.inward_allGen hg 1⟩
  · intro u hu v hv huv
    rw [hchart u hu, hchart v hv] at huv
    have hd : ∀ w ∈ D \ {0}, pt w ∈ disc ∧ x.1.inv 1 (pt w) ≠ pole := by
      intro w hw
      have hwd : pt w ∈ disc := ⟨w, hw.1, rfl⟩
      have h0d : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      refine ⟨hwd, fun h => hw.2 ?_⟩
      have := hbij.injOn hwd h0d (h.trans hpole.symm)
      exact OnePoint.coe_injective this
    have hval : ∀ a b : Sph, a ≠ pole → b ≠ pole → value a = value b → a = b := by
      intro a b ha hb h
      induction a using OnePoint.rec with
      | infty => exact absurd rfl ha
      | coe a =>
        induction b using OnePoint.rec with
        | infty => exact absurd rfl hb
        | coe b => exact congrArg _ h
    have h := hbij.injOn (hd u hu).1 (hd v hv).1 (hval _ _ (hd u hu).2 (hd v hv).2 huv)
    exact OnePoint.coe_injective h
  · intro r hr htip
    rw [hchart _ htip]
    have h := ((hg (1 + (r : ℝ))).2.2.2 1 (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl
    have e : x.1.inv 1 (pt (radialTip (x.1.inward 1).W r)) = pt (x.1.η (1 + (r : ℝ))) := h.2.1
    change value (x.1.inv 1 (pt (radialTip (x.1.inward 1).W r))) = _
    rw [e]
    rfl


end IGBlueprint.QLines
