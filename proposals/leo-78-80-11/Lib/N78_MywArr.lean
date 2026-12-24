import IGBlueprint.Lib.N78_MywLns
import IGBlueprint.Lib.N78_MxiGat

/-!
# Node 78.1, `HeadStep`: the seed line ends in the lens

`finish_phys`: the end of the auxiliary of the moving path is in the open lens of its seed. `region_before`: so there is an inner time `θ` of the lens before which the
moving path is in the region of the observation, and at `θ` it is not. `entry_free`: the entry of the lens is not on the edge.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myw

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look edgeOf)
open IGBlueprint.Lib.N78_SlnFin (phys)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one Clk exists_clk)

local notation "I" => unitInterval

variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
include hB

theorem finish_held (δ : Decor) (j : Bool) : (E3.aux e x γ (!j)).finish ∉ (pr x j).trace := by
  rintro ⟨t, ht, et⟩
  rcases lt_or_ge t (arrive e x γ j) with h | h
  · exact N78_Mxi.finish_off (δ := δ) hB (!j) (et ▸ N78_Mxi.inside (δ := δ) hB j t ⟨ht.1, h⟩)
  · have h1 : (E3.aux e x γ (!j)).finish ∈ (line e x γ j).trace := by
      rw [(N78_Mxi.arr hB j).2.2]; exact Or.inr ⟨t, ⟨h, ht.2⟩, et⟩
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13, -, -, c16, -⟩ := h7 (!j)
    rw [Bool.not_not] at c16
    exact disjoint_left.1 c16 c13 h1

theorem finish_phys (δ : Decor) (j : Bool) {a b : Passage} (h : orderedLifts a b (pr x j, pr x (!j))) {l : Lens} (hl : l.incident a (a.translate 1))
    (hs : pt (e.seed (!j)) ∈ phys l) : (E3.aux e x γ (!j)).finish ∈ phys l := by
  have h7 := hB.2.2.2.2.2.2.1 (!j)
  obtain ⟨-, -, -, -, c5, -, -, -, c9, -⟩ := h7
  have hsub : (pr x j).trace ⊆ x.1.trace ∪ x.2.trace := by cases j; exacts [subset_union_left, subset_union_right]
  have h1 : (E3.aux e x γ (!j)).trace ⊆ phys l := by
    refine N78_Mxi.sub_phys h hl (isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn) ?_ ?_
    · refine disjoint_left.2 fun z hz hF => ?_
      by_cases hz' : z = (E3.aux e x γ (!j)).finish
      · exact finish_held hB δ j (hz' ▸ hF)
      · exact disjoint_left.1 c9 ⟨hz, hz'⟩ (hsub hF)
    · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, c5⟩, hs⟩
  exact h1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The arrival is at an inner time of the lens of the seed.** -/
theorem region_before (j : Bool) (ho : Ov (pr x j) (pr x (!j))) {i : lensIdx (pr x j)} {s t : ℝ} (S : Span (Lf (pr x j) i) (lf (pr x j) (pr x (!j))) s t)
    (hs : pt (e.seed (!j)) ∈ phys (Lf (pr x j) i)) :
    ∃ θ ∈ Ioo s t, (∀ y ∈ I, y < θ → ex (lf (pr x j) (pr x (!j))) y ∈ (obs e δ x γ).region) ∧
      ex (lf (pr x j) (pr x (!j))) θ ∉ (obs e δ x γ).region := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk ho.2.1
  have hc : Clk (pr x (!j)) (lf (pr x j) (pr x (!j))) φ ψ := hc
  obtain ⟨a1, a2, -⟩ := N78_Mxi.arr hB (!j)
  have e1 : ex (lf (pr x j) (pr x (!j))) (ψ (arrive e x γ (!j))) = (E3.aux e x γ (!j)).finish := by
    rw [← hc.run _ (hc.mψ a1), hc.φψ _ a1, a2]
  have hp := finish_phys hB δ j ho (Lf_inc i).1 hs
  refine ⟨ψ (arrive e x γ (!j)), (mem_time ho S (hc.mψ a1) (e1 ▸ hp)).1, fun y hy hlt => ?_, e1 ▸ N78_Mxi.finish_off hB (!j)⟩
  have h1 := hc.mono hy (hc.mψ a1) hlt
  rw [hc.φψ _ a1] at h1
  rw [← hc.run y hy]
  exact N78_Mxi.inside hB (!j) _ ⟨(hc.mφ hy).1, h1⟩

omit hB in
/-- A point of the region is not on the edge. -/
theorem off_edge {l : Lens} {z : Sph} (h0 : z ≠ pole) (h : look l z ∈ (obs e δ x γ).region) : z ∉ edgeOf l (obs e δ x γ) := by
  rintro ⟨-, h1 | h1 | h1⟩
  · exact h0 h1
  · exact N78_Mwd.Twin.off h false h1
  · exact N78_Mwd.Twin.off h true h1

theorem entry_free (j : Bool) (ho : Ov (pr x j) (pr x (!j))) {i : lensIdx (pr x j)} (hs : pt (e.seed (!j)) ∈ phys (Lf (pr x j) i)) :
    pt 0 ∉ edgeOf (Lf (pr x j) i) (obs e δ x γ) := by
  obtain ⟨s, t, S⟩ := span ho i
  obtain ⟨θ, hθ, h1, -⟩ := region_before (δ := δ) hB j ho S hs
  exact off_edge (OnePoint.coe_ne_infty _) (by rw [look_zero S]; exact h1 s S.s0 hθ.1)

end IGBlueprint.Lib.N78_Myw
