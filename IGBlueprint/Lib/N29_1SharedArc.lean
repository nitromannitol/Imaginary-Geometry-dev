import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N1_2Clock

set_option autoImplicit false
noncomputable section

open Filter Set Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- A continuous injective time correspondence on a closed unit interval becomes an
increasing reparametrization after rescaling its two endpoint values. The endpoints may
be in either order. -/
private theorem exists_normalized_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval)
    (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval,
      R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Function.Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- Inclusion of the first log passage's unit-time arc in a proper second log passage gives
an actual matched piece in their projections, with possibly reversed orientation. -/
theorem sharedAny_of_unit_arc {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (hsub : a.pos '' unitInterval ⊆ range b.pos) : (a.project z).sharedAny (b.project z) := by
  let R := Function.invFun b.pos ∘ a.pos
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos u :=
    Function.invFun_eq (hsub (mem_image_of_mem _ hu))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp ha.cont.continuousOn fun u hu => hsub (mem_image_of_mem _ hu)
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    apply ha.inj
    rw [← hR u hu, ← hR v hv, he]
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_normalized_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (Complex.exp (a.pos u) + z),
    hpt.comp ((Complex.continuous_exp.comp (ha.cont.comp continuous_subtype_val)).add continuous_const)⟩
  let B : RawCurve := ⟨fun u => pt (Complex.exp (b.pos (R 0 + (R 1 - R 0) * u)) + z),
    hpt.comp ((Complex.continuous_exp.comp (hb.cont.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))).add continuous_const)⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (Complex.exp (a.pos u) + z) = pt (Complex.exp (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ))) + z)
    rw [← he u, hR u u.2]
  have haeq : (a.project z).piece 0 1 = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => by
    simp [A, Passage.project]
  have hbeq : (b.project z).piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  refine ⟨0, by simp [Passage.project, hIa], 1, by simp [Passage.project, hIa], R 0,
    by simp [Passage.project, hIb], R 1, by simp [Passage.project, hIb], zero_lt_one, ?_, ?_⟩
  · exact fun h => zero_ne_one (hRi h0 h1 h)
  · rw [haeq, hbeq]
    exact Quot.sound hcost

/-- Equal proper lifted ranges imply a nondegenerate common projected piece. -/
theorem sharedAny_of_equal_ranges {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (he : range a.pos = range b.pos) : (a.project z).sharedAny (b.project z) :=
  sharedAny_of_unit_arc ha hb hIa hIb (he ▸ image_subset_range _ _)

end IGBlueprint.Lib.N29_1
