import IGBlueprint.Lib.N48_5FinRot
import IGBlueprint.Lib.N49_2FinOrd
import IGBlueprint.Lib.HydroBdry

/-!
# Node 48.5: the order in a block which is a loop

`ord_loop`: the order of two points of a block is their order in the chart, for a curve with the root at both ends.
`ext_exch`: the exchange in front of a chart gives a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin.Res

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Prior NC)
open IGBlueprint.Lib.N49_1Fin (crd_eq pt_inj)
open IGBlueprint.Lib.N49_2Fin (nc_of_ne block_clock0 Bl ne_zero_H)

theorem ord_loop {G B : Curve} {f : SphereMap} {U : Region} (hG : G.trace = closure half) (hB : B.trace = closure half) (sB : N36_2Fin.Sparse B)
    (hf : Extended f half U) (hU : U ⊆ half) (h1 : G.singleBlock U) (h2 : G.inBlock U = B.map f) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    Prior G (localCoord f w) (localCoord f v) ↔ Prior B w v := by
  have hn : NC G.run := by
    have a1 : pt 0 ∈ G.trace := hG ▸ N17_2Chart.pt_zero_mem
    have a2 : pt v ∈ G.trace := hG ▸ subset_closure ⟨v, hv, rfl⟩
    obtain ⟨a, ha, e⟩ := a1
    obtain ⟨b, hb, e'⟩ := a2
    refine nc_of_ne (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) ?_
    show G.run a ≠ G.run b
    rw [e, e']; exact fun h' => ne_zero_H hv (pt_inj h').symm
  obtain ⟨ι, i1, i2, i3, i4⟩ := block_clock0 hn sB hB hf h1 h2
  have h : Bl f U G B ι := ⟨hf, hU, hB, i1, i3, i4⟩
  unfold N36_2Fin.Prior
  rw [← (crd_eq hf hU hv).1, ← (crd_eq hf hU hw).1, h.first hv, h.first hw]
  exact i1.lt_iff_lt

/-- The exchange as a map of the sphere. -/
def exh : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

theorem exch_pt {z : ℂ} (hz : z ∈ H) : exchange (pt z) = pt (-z⁻¹) ∧ -z⁻¹ ∈ H := by
  have hw' : 0 < z.im := hz
  have h0 : z ≠ 0 := fun e => by rw [e] at hw'; simp at hw'
  refine ⟨N6_3.exchange_pt h0, ?_⟩
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw' (Complex.normSq_pos.2 h0)

theorem ext_exch {f : SphereMap} {U : Region} (hf : Extended f half U) : Extended (f ∘ exchange) half U := by
  refine HydroBdry.extended_comp (S := exh) hf ?_ hf.1.1 ?_
  · ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, (exch_pt hz).2, (exch_pt hz).1.symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨exchange (pt z), ⟨_, (exch_pt hz).2, (exch_pt hz).1.symm⟩, N3_2.exchange_exchange _⟩
  · rintro z ⟨y, hy, e⟩
    obtain rfl := pt_inj e
    have hy' : 0 < y.im := hy
    have h0 : y ≠ 0 := fun e => by rw [e] at hy'; simp at hy'
    refine ⟨_, N6_3.exchange_pt h0, ?_⟩
    have h1 : DifferentiableAt ℂ (fun z : ℂ => -z⁻¹) y := (differentiableAt_inv h0).neg
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with x hx
    show value (exchange (pt x)) = _
    rw [N6_3.exchange_pt hx]; rfl

end IGBlueprint.Lib.N48_5Fin.Res
