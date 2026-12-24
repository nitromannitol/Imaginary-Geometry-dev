import IGBlueprint.Lib.N78_MywHed

/-!
# Node 78.1, `SeenStep`: two paths with the same chords in all lenses but one

`init_part`: the two paths are the same curve up to the lens. `pre_same`: a stub which ends before the lens is the stub of both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt IGBlueprint.Lib.N78_Myw
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk arc)

attribute [-instance] IGBlueprint.curveTopology

/-- **The two paths are the same up to the lens.** -/
theorem init_part {F M M' : Curve} (hF : Full F) (ho : Ov F M) (ho' : Ov F M') {i : lensIdx F} {s t s' t' : ℝ} (S : Span (Lf F i) (lf F M) s t)
    (S' : Span (Lf F i) (lf F M') s' t') (e : ∀ j : lensIdx F, j ≠ i → lensPart F (Lf F j) M = lensPart F (Lf F j) M') {φ ψ φ' ψ' : ℝ → ℝ}
    (hc : Clk M (lf F M) φ ψ) (hc' : Clk M' (lf F M') φ' ψ') : M.part 0 (φ s) = M'.part 0 (φ' s') := by
  have h0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have a := (trip ho).hb
  have a' := (trip ho').hb
  rw [part_arc a hc S.s0, part_arc a' hc' S'.s0]
  congr 1
  rcases S.s0.1.eq_or_lt with hs | hs
  · have hs' := init_zero ho' S S' hs.symm
    subst hs'
    rw [← hs]
    refine N1_2.ofFun_congr fun u _ => ?_
    simp only [sub_self, zero_mul, add_zero, lineArc_zero]
  · have hs' : 0 < s' := S'.s0.1.lt_of_ne fun h => hs.ne (init_zero ho S' S h.symm).symm
    obtain ⟨p1, p2, p3, p4⟩ := arc_facts a h0 S.s0 hs.le
    obtain ⟨q1, q2, q3, q4⟩ := arc_facts a' h0 S'.s0 hs'.le
    refine N15_8Fin.ext_trace (p4 hs) (q4 hs') ?_ ?_
    · rw [p1, q1, lineArc_zero, lineArc_zero]
    · rw [p3, q3, init_eq ho S hF, init_eq ho' S' hF]
      congr 2
      refine iUnion₂_congr fun j hj => ?_
      rw [← N77_5FinFst.Len.back (fam ho hF) (lift ho) j, ← N77_5FinFst.Len.back (fam ho' hF) (lift ho') j]
      exact congrArg (fun c : Curve => (c.map (Lf F j).chart).trace) (e j hj.1)

/-- The same curve, on the two clocks. -/
theorem run_same {M M' : Curve} {ρ ρ' : ℝ} (h : M.part 0 ρ = M'.part 0 ρ') (hρ : ρ ∈ unitInterval) (hρ' : ρ' ∈ unitInterval) {u : ℝ} (hu : u ∈ unitInterval) :
    M.run (ρ * u) = M'.run (ρ' * u) := by
  rw [← N1_1.part_run M hρ hu, h, N1_1.part_run M' hρ' hu]

/-- **A stub which ends before the lens.** -/
theorem pre_same {M M' : Curve} (h1 : M ∈ properCurves) (h2 : stubGeometry M) (h1' : M' ∈ properCurves) (h2' : stubGeometry M') {ρ ρ' : ℝ}
    (h : M.part 0 ρ = M'.part 0 ρ') (hρ : 0 < ρ ∧ ρ < 1) (hρ' : 0 < ρ' ∧ ρ' ≤ 1) {σ : ℝ} (hc : (coordinateRay M').capTime M' σ ≤ ρ') :
    orderedPrefix M σ = orderedPrefix M' σ := by
  have k := N77_5RayMeas.capTime_mem h2' σ
  set T := (coordinateRay M').capTime M' σ with hT
  have hu : T / ρ' ∈ unitInterval := ⟨div_nonneg k.1.le hρ'.1.le, (div_le_one hρ'.1).2 hc⟩
  have hv : ρ * (T / ρ') ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hρ.1 (div_pos k.1 hρ'.1), (mul_le_of_le_one_right hρ.1.le hu.2).trans_lt hρ.2⟩
  have e1 : M.part 0 (ρ * (T / ρ')) = M'.part 0 T := by
    have := congrArg (fun c : Curve => c.part 0 (T / ρ')) h
    rwa [N1_1.part_part M ⟨hρ.1.le, hρ.2.le⟩ hu, N1_1.part_part M' ⟨hρ'.1.le, hρ'.2⟩ hu, mul_div_cancel₀ _ hρ'.1.ne'] at this
  obtain ⟨σ', e2⟩ := time_cap h2 hv
  have hT1 : T ∈ unitInterval := ⟨k.1.le, k.2.le⟩
  have hnp : ∀ t ∈ unitInterval, M'.run (T * t) ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, show M'.run 0 = pt 0 from h1'.1]; exact OnePoint.coe_ne_infty _
    · exact (proper_open h1' ⟨mul_pos k.1 h0, (mul_le_of_le_one_right k.1.le ht.2).trans_lt k.2⟩).1
  have hcont : ContinuousOn (fun t => value (M'.run (T * t))) unitInterval :=
    value_cont.comp ((N17_2Window.continuous_run M').comp (by fun_prop : Continuous fun t : ℝ => T * t)).continuousOn fun t ht => hnp t ht
  let K : NonemptyCompacts ℂ := ⟨⟨(fun t => value (M'.run (T * t))) '' unitInterval, isCompact_Icc.image_of_continuousOn hcont⟩, ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hK : pt '' (K : Set ℂ) = (M'.part 0 T).trace := by
    show pt '' ((fun t => value (M'.run (T * t))) '' unitInterval) = (M'.part 0 T).run '' unitInterval
    rw [image_image]
    exact image_congr fun t ht => by rw [pt_value (hnp t ht), N1_1.part_run M' hT1 ht]
  have c1 := (cap_prefix h1' h2' (s := σ) hK).2
  have c2 := (cap_prefix h1 h2 (s := σ') (by rw [hK, e2, e1])).2
  have e3 : σ' = σ := c2.symm.trans c1
  rw [show orderedPrefix M σ = _ from (prefix_cap h1 h2 σ).symm, show orderedPrefix M' σ = _ from (prefix_cap h1' h2' σ).symm, ← e3, e2, e1, e3]

end IGBlueprint.Lib.N78_Mzq
