import IGBlueprint.Lib.N4_1ClosedLevLimit

/-! A valid launch has a positive finite first inner-cap edge visit or
terminal lifetime, whichever occurs first. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1Hit CurveBorel PathMeasurable
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

theorem zero_notMem_capE {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    pt 0 ∉ capE N A := by
  rintro ⟨x,hx,hxe⟩
  have hcl : x ∈ closure (onSphere N.outer.inside) := by
    apply closure_inner_subset hN
    apply frontier_subset_closure
    rw [frontier_of_valid hN.1]
    exact Or.inl hx
  have hzero : pt 0 ∈ closure (onSphere N.outer.inside) := by
    exact realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have he := hA.2.2.2.1 hcl hzero (hxe.trans hA.2.1.symm)
  rw [he] at hx
  obtain ⟨t,ht,ht0⟩ := hx
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    change N.inner.edge.start = pt 0 at ht0
    rw [hN.1.2.2.2.1] at ht0
    have hh : N.inner.l = 0 := by
      exact_mod_cast Complex.ofReal_injective (OnePoint.coe_injective ht0)
    exact hN.1.1.ne hh
  rcases ht.2.eq_or_lt with h1|h1
  · subst t
    change N.inner.edge.finish = pt 0 at ht0
    rw [hN.1.2.2.2.2.1] at ht0
    have hh : N.inner.r = 0 := by
      exact_mod_cast Complex.ofReal_injective (OnePoint.coe_injective ht0)
    exact hN.1.2.1.ne' hh
  have hh := hN.1.2.2.1.1.2.1 ⟨t,⟨h0,h1⟩,ht0⟩
  have h : 0 < (0:ℂ).im := (N17_2Chart.mem_half).1 hh
  simp at h

theorem exists_closed_cap_terminal {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {a : Stage} (ha : a.generated) (hpos : 0 < a.life) :
    ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤a.life ∧
      (∀ t<T, pt (a.η t)∉capE N A) ∧
      ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈capE N A) := by
  have hη := N4_3Start.eta_continuous ha
  let S := {t : ℝ≥0 | pt (a.η t) ∈ capE N A}
  have hS : IsClosed S := (isClosed_E hN hA).preimage (OnePoint.continuous_coe.comp hη)
  have h0 : (0:ℝ≥0) ∉ S := by
    intro h
    change pt (a.η 0) ∈ capE N A at h
    rw [eta_zero ha] at h
    exact zero_notMem_capE hN hA h
  by_cases hhit : ∃ t : ℝ≥0, (t:ℝ≥0∞)<a.life ∧ pt (a.η t) ∈ capE N A
  · obtain ⟨t,ht,hmem⟩ := hhit
    let T := sInf S
    have hT : T ∈ S := hS.csInf_mem ⟨t,hmem⟩ (OrderBot.bddBelow S)
    have hmin (r : ℝ≥0) (hr : r ∈ S) : T ≤ r := csInf_le (OrderBot.bddBelow S) hr
    have hTpos : 0<T := pos_iff_ne_zero.2 fun h => h0 (h ▸ hT)
    exact ⟨T,hTpos,((ENNReal.coe_le_coe.2 (hmin t hmem)).trans_lt ht).le,
      fun r hr hrE => hr.not_ge (hmin r hrE),Or.inr hT⟩
  · push_neg at hhit
    have hl : a.life≠⊤ := by
      intro h
      obtain ⟨t,ht⟩ := exit_of_life_top hN hA ha h
      exact hhit t (by rw [h]; exact ENNReal.coe_lt_top) ht
    let T := a.life.toNNReal
    have hT : (T:ℝ≥0∞)=a.life := ENNReal.coe_toNNReal hl
    refine ⟨T,ENNReal.toNNReal_pos hpos.ne' hl,hT.le,fun t ht => ?_,Or.inl hT⟩
    exact hhit t (by rw [← hT]; exact ENNReal.coe_lt_coe.2 ht)

end IGBlueprint.Lib.N4_1
