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

/-- Inclusion of a closed lifted arc identifies the actual projected pieces at the
corresponding endpoints of the two proper lines. -/
theorem piece_eq_of_closed_arc {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) :
    let R := Function.invFun b.pos ∘ a.pos
    (a.project z).piece s t = (b.project z).piece (R s) (R t) := by
  intro R'
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Function.Injective ATime := by
    intro u v he
    exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have hst' : 0 ≤ t-s := sub_nonneg.2 hst.le
    have h1 : 0 ≤ (t-s)*u := mul_nonneg hst' hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right hst' hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := Function.invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    Function.invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu =>
      hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    apply hAi
    apply ha.inj
    rw [← hR u hu, ← hR v hv, he]
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_normalized_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (Complex.exp (a.pos (ATime u)) + z),
    hpt.comp ((Complex.continuous_exp.comp (ha.cont.comp (hAc.comp continuous_subtype_val))).add continuous_const)⟩
  let B : RawCurve := ⟨fun u => pt (Complex.exp (b.pos (R 0 + (R 1 - R 0) * u)) + z),
    hpt.comp ((Complex.continuous_exp.comp (hb.cont.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))).add continuous_const)⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (Complex.exp (a.pos (ATime u)) + z) = pt (Complex.exp (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ))) + z)
    rw [← he u, hR u u.2]
  have haeq : (a.project z).piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : (b.project z).piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  have e0 : R 0 = R' s := by simp [R, R', ATime]
  have e1 : R 1 = R' t := by
    have he : ATime 1 = t := by dsimp [ATime]; ring
    exact congrArg (Function.invFun b.pos ∘ a.pos) he
  rw [← e0, ← e1, haeq, hbeq]
  exact Quot.sound hcost

/-- Inclusion of any nondegenerate closed lifted arc in a proper second log passage gives
an actual matched piece of their projections, with possibly reversed orientation. -/
theorem sharedAny_of_closed_arc {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) :
    (a.project z).sharedAny (b.project z) := by
  let R := Function.invFun b.pos ∘ a.pos
  have hs : b.pos (R s) = a.pos s := Function.invFun_eq (hsub (mem_image_of_mem _ ⟨le_rfl, hst.le⟩))
  have ht : b.pos (R t) = a.pos t := Function.invFun_eq (hsub (mem_image_of_mem _ ⟨hst.le, le_rfl⟩))
  refine ⟨s, by simp [Passage.project, hIa], t, by simp [Passage.project, hIa], R s,
    by simp [Passage.project, hIb], R t, by simp [Passage.project, hIb], hst, ?_,
    piece_eq_of_closed_arc ha hb hst hsub⟩
  intro he
  exact hst.ne (ha.inj (by rw [← hs, ← ht, he]))

/-- Inclusion of a unit-time arc in another proper passage gives a matched projected piece. -/
theorem sharedAny_of_unit_arc {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (hsub : a.pos '' unitInterval ⊆ range b.pos) : (a.project z).sharedAny (b.project z) :=
  sharedAny_of_closed_arc ha hb hIa hIb zero_lt_one hsub

/-- Distinct projected pieces preclude running along any nondegenerate lifted arc. -/
theorem no_runAlong_of_no_sharedAny {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (h : ¬ (a.project z).sharedAny (b.project z)) {s t : ℝ} (hst : s < t) :
    ¬ a.pos '' Icc s t ⊆ range b.pos :=
  fun hs => h (sharedAny_of_closed_arc ha hb hIa hIb hst hs)

/-- Equal proper lifted ranges imply a nondegenerate common projected piece. -/
theorem sharedAny_of_equal_ranges {a b : Passage} {z : ℂ}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ) (hIb : b.I = univ)
    (he : range a.pos = range b.pos) : (a.project z).sharedAny (b.project z) :=
  sharedAny_of_unit_arc ha hb hIa hIb (he ▸ image_subset_range _ _)

end IGBlueprint.Lib.N29_1
