import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N27_1_BankAxis
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 248: the bank integer. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem BankInteger {b : PlaneRay} {s : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H)
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet (frontAt b s) q d) U) (hf : Extended F half U)
    {y : ℝ} (hy : F (realPt y) = pt 0) (hb : (seg q d 1).re ≠ 0) (hq : 0 < q.im)
    (hd : DifferentiableOn ℂ (fun z => localCoord F z - Complex.I) IGBlueprint.H)
    (hi : InjOn (fun z => localCoord F z - Complex.I) IGBlueprint.H)
    {a : ℂ → ℝ} (hl : Lift IGBlueprint.H (fun z => localCoord F z - Complex.I) a) :
    ∃ n : ℤ, ∀ᶠ t : ℝ in 𝓝 y,
      Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 ((n : ℝ)*fullTurn)) := by
  have hUh : U ⊆ half := by
    obtain ⟨z, _, rfl⟩ := hu
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have hax := BankAxis hu hf hy hk hh hb hq
  obtain ⟨ε, hε, hax'⟩ := Metric.eventually_nhds_iff.1 hax
  have hI : ∀ t ∈ Ioo (y - ε) (y + ε), ∃ r : ℝ, F (realPt t) = realPt r := by
    intro t ht
    refine hax' ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hin : ∀ z ∈ IGBlueprint.H, ∃ v ∈ IGBlueprint.H, F (pt z) = pt v := by
    intro z hz
    have h : F (pt z) ∈ half := hUh (hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv, e.symm⟩
  set f : ℂ → ℂ := fun z => localCoord F z - Complex.I with hfdef
  have hfv : ∀ z v, F (pt z) = pt v → f z = v - Complex.I := by
    intro z v h
    show value (F (pt z)) - Complex.I = _
    rw [h]
    rfl
  have hc : ContinuousOn f (IGBlueprint.H ∪ Complex.ofReal '' Ioo (y - ε) (y + ε)) := by
    have hpt : MapsTo pt (IGBlueprint.H ∪ Complex.ofReal '' Ioo (y - ε) (y + ε))
        (closure half) := by
      rintro z (hz | ⟨t, _, rfl⟩)
      · exact subset_closure ⟨z, hz, rfl⟩
      · exact N9_8.realPt_mem_closure_half t
    have hFp : ContinuousOn (F ∘ pt)
        (IGBlueprint.H ∪ Complex.ofReal '' Ioo (y - ε) (y + ε)) :=
      hf.2.comp OnePoint.continuous_coe.continuousOn hpt
    intro z hz
    have hfin : ∃ v : ℂ, F (pt z) = pt v := by
      rcases hz with hz | ⟨t, ht, rfl⟩
      · obtain ⟨v, _, e⟩ := hin z hz
        exact ⟨v, e⟩
      · obtain ⟨r, e⟩ := hI t ht
        exact ⟨r, e⟩
    obtain ⟨v, e⟩ := hfin
    have hval : ContinuousAt value ((F ∘ pt) z) := by
      rw [Function.comp_apply, e]
      exact N1_1.continuousAt_value v
    exact (hval.comp_continuousWithinAt (hFp z hz)).sub continuousWithinAt_const
  have hreal : ∀ x ∈ Ioo (y - ε) (y + ε), (f x).im = -1 := by
    intro x hx
    obtain ⟨r, e⟩ := hI x hx
    rw [hfv x r e]
    simp
  have hm : ∀ z ∈ IGBlueprint.H, -1 < (f z).im := by
    intro z hz
    obtain ⟨v, hv, e⟩ := hin z hz
    rw [hfv z v e, Complex.sub_im, Complex.I_im]
    have : 0 < v.im := hv
    linarith
  obtain ⟨n, hn⟩ := CorridorPlace.bank_turn (f := f) (a := a) (I := Ioo (y - ε) (y + ε))
    isOpen_Ioo (-1) hc hd hreal hm hi hl (l := y - ε) (r := y + ε) (by linarith)
    Subset.rfl
  refine ⟨n, ?_⟩
  filter_upwards [Ioo_mem_nhds (show y - ε < y by linarith) (show y < y + ε by linarith)]
    with t ht
  exact hn t ht

end IGBlueprint.Lib.N27_1
