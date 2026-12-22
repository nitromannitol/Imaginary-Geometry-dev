import IGBlueprint.Lib.N8_3FinFar
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N4_1PartsCurve
import IGBlueprint.Lib.N9_2Path

/-!
# Node 8.3: stages with the same path up to the exit from a ball

`agree_of_cut`: if the paths of `a` (of infinite lifetime) and `b` have the same part up to the
exit from the ball of radius `R`, and `a` stays in the ball up to time `T`, then `T` is before the
lifetime of `b` and the two stages have the same trace and driver up to `T`.
`eq_of_cut`: a path that stays in the ball is determined by its part up to the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N6_3Fin

theorem eq_of_cut {R : ℝ} {c d : Curve} (hc : c ∈ Miss (farSet R)) (h : cut R c = cut R d) :
    d = c := by
  have h1 : cut R c = c := through_miss hc
  by_cases hd : d ∈ Miss (farSet R)
  · rw [← h1, h]
    exact (through_miss hd).symm
  · refine absurd ?_ (through_hit (isClosed_farSet R) hd)
    show cut R d ∈ _
    rw [← h, h1]
    exact hc

/-- The first time at which a path that meets the outside of the ball does so. -/
theorem exists_first {b : Stage} (hb : b.generated) {R : ℝ}
    (h : b.path ∉ Miss (farSet R)) : ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ b.life ∧ R ≤ ‖b.η s‖ ∧
      ∀ r < s, ‖b.η r‖ < R := by
  have hc := N2_5.continuous_eta_of_generated hb
  have hex : ∃ v : ℝ≥0, R ≤ ‖b.η v‖ := by
    obtain ⟨x, hx, hxU⟩ := Set.not_disjoint_iff.1 h
    rw [N9_2Path.trace_path hb] at hx
    obtain ⟨u, -, rfl⟩ := hx
    unfold Stage.fromTime Stage.endPoint at hxU
    split_ifs at hxU with h1 h2
    · exact ⟨_, pt_mem_farSet.1 hxU⟩
    · obtain ⟨v, hv⟩ := ((N2_8Transfer.tendsto_norm_of_pole (hb.2.2.2 h2)).eventually_ge_atTop R).exists
      exact ⟨v, hv⟩
    · exact ⟨_, pt_mem_farSet.1 hxU⟩
  set S := {v : ℝ≥0 | R ≤ ‖b.η v‖} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hc.norm
  have hsS : sInf S ∈ S := hSc.csInf_mem hex (OrderBot.bddBelow S)
  refine ⟨sInf S, ?_, hsS, fun r hr => ?_⟩
  · by_contra hlt
    push Not at hlt
    have hfin : b.life ≠ ⊤ := (hlt.trans ENNReal.coe_lt_top).ne
    have h1 : b.life.toNNReal ∈ S := by
      show R ≤ ‖b.η b.life.toNNReal‖
      rw [← hb.2.2.1 _ hlt.le]
      exact hsS
    have h2 := csInf_le (OrderBot.bddBelow S) h1
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin] at h2
    exact absurd h2 (not_le.2 hlt)
  · by_contra hlt
    exact notMem_of_lt_csInf hr (OrderBot.bddBelow S) (not_lt.1 hlt)

theorem agree_of_cut {a b : Stage} (hag : a.generated) (hal : a.life = ⊤) (haW : Continuous a.W)
    (ha0 : a.W 0 = 0) (hbg : b.generated) (hbW : Continuous b.W) (hb0 : b.W 0 = 0) {R : ℝ}
    (h : cut R a.path = cut R b.path) {T : ℝ≥0} (hT : ∀ u ≤ T, ‖a.η u‖ < R) :
    (T : ℝ≥0∞) < b.life ∧ ∀ u ≤ T, a.η u = b.η u ∧ a.W u = b.W u := by
  have hca := N2_5.continuous_eta_of_generated hag
  have hcb := N2_5.continuous_eta_of_generated hbg
  have hahit : a.path ∉ Miss (farSet R) := by
    obtain ⟨v, hv⟩ := ((N2_8Transfer.tendsto_norm_of_pole
      (hag.2.2.2 hal)).eventually_ge_atTop R).exists
    refine Set.not_disjoint_iff.2 ⟨pt (a.η v), ?_, pt_mem_farSet.2 hv⟩
    rw [N9_2Path.trace_path hag]
    have h0 : (0 : ℝ) ≤ (v : ℝ) / (1 + v) := by positivity
    exact ⟨(v : ℝ) / (1 + v), ⟨h0, (N15_1.phi_lt_one v.coe_nonneg).le⟩, N15_1.fromTime_phi a⟩
  have hbhit : b.path ∉ Miss (farSet R) := fun hb => by
    refine through_hit (isClosed_farSet R) hahit ?_
    show cut R a.path ∈ _
    rw [h, show cut R b.path = b.path from through_miss hb]
    exact hb
  obtain ⟨s, -, hs, hs'⟩ := exists_first hag hahit
  obtain ⟨s₁, hl₁, hs₁, hs₁'⟩ := exists_first hbg hbhit
  have ea : cut R a.path = a.segment s :=
    N4_1Parts.through_eq_segment_of_mem (PathMeasurable.good_of_generated hag) (pt_mem_farSet.2 hs)
      fun r hr hm => absurd (pt_mem_farSet.1 hm) (not_le.2 (hs' r hr))
  have eb : cut R b.path = b.segment s₁ :=
    N4_1Parts.through_eq_segment_of_mem (PathMeasurable.good_of_generated hbg) (pt_mem_farSet.2 hs₁)
      fun r hr hm => absurd (pt_mem_farSet.1 hm) (not_le.2 (hs₁' r hr))
  have hm : matchCost (N37_3Ed.segRaw a hca s) (N37_3Ed.segRaw b hcb s₁) = 0 := by
    have e1 : a.segment s = Curve.ofRaw (N37_3Ed.segRaw a hca s) := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have e2 : b.segment s₁ = Curve.ofRaw (N37_3Ed.segRaw b hcb s₁) :=
      N1_2.ofFun_eq_ofRaw fun _ => rfl
    have e : Curve.ofRaw (N37_3Ed.segRaw a hca s) = Curve.ofRaw (N37_3Ed.segRaw b hcb s₁) := by
      rw [← e1, ← e2, ← ea, ← eb, h]
    exact CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e)
  have hTs : T < s := by
    by_contra hlt
    exact absurd (hT s (not_lt.1 hlt)) (not_lt.2 hs)
  have key : ∀ t ≤ T, (t : ℝ≥0∞) < b.life ∧ a.η t = b.η t ∧
      QuantumZipper.fwdHull (N37_3Ed.rdrv a) t = QuantumZipper.fwdHull (N37_3Ed.rdrv b) t := by
    intro t ht
    obtain ⟨t', ht's, himg, hpt⟩ := N37_3Ed.prefix_corr hca hcb hm t (ht.trans hTs.le)
    have hlt : t' < s₁ := by
      refine lt_of_le_of_ne ht's fun he => ?_
      have h1 : b.η s₁ ∈ a.η '' Icc 0 t := by
        rw [himg, he]
        exact ⟨s₁, ⟨bot_le, le_rfl⟩, rfl⟩
      obtain ⟨u, hu, hue⟩ := h1
      have h2 := hT u (hu.2.trans ht)
      rw [hue] at h2
      exact absurd h2 (not_lt.2 hs₁)
    have htl : (t' : ℝ≥0∞) < b.life := (ENNReal.coe_lt_coe.2 hlt).trans_le hl₁
    have hH := N37_3Ed.hull_eq_of_image hca (hag.1.2.2 t (by rw [hal]; exact ENNReal.coe_lt_top))
      (hbg.1.2.2 t' htl) himg
    have htt := N37_3Ed.time_eq_of_hull haW hbW ha0 hb0 hH
    subst htt
    exact ⟨htl, hpt, hH⟩
  have hEq : EqOn (N37_3Ed.rdrv a) (N37_3Ed.rdrv b) (Icc 0 (T : ℝ)) :=
    InteractingSLE.Sec6.eqOn_of_fwdHull_eq (N37_3Ed.continuous_rdrv haW)
      (N37_3Ed.continuous_rdrv hbW) (by simp [N37_3Ed.rdrv, ha0]) (by simp [N37_3Ed.rdrv, hb0]) T.2
      fun x hx => by
        have := (key x.toNNReal (Real.toNNReal_le_iff_le_coe.2 hx.2)).2.2
        rwa [Real.coe_toNNReal _ hx.1] at this
  refine ⟨(key T le_rfl).1, fun u hu => ⟨(key u hu).2.1, ?_⟩⟩
  have := hEq ⟨u.2, NNReal.coe_le_coe.2 hu⟩
  simpa [N37_3Ed.rdrv] using this

end IGBlueprint.Lib.N8_3Fin
