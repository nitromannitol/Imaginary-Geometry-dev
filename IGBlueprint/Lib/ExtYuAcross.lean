import IGBlueprint.Lib.ExtYuBranchEq

/-!
# The branches of the right line are independent

For the pockets of the left line on its right, in the order in which the right line crosses them, an
event of the earlier branches is settled before the entry into the next pocket. So the conditional law of
the next branch given these events is again the law of `Arms.pocket_law`, and the branches are independent.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N15_1
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The curve run by the right line in the pocket. -/
def pathCode (G : Set Ω) (p : Pocket) (R : Ω → ℝ≥0 → ℂ) (ω : Ω) : Curve :=
  codeCurve fun t : ℝ≥0 => pathG G p R ω t

variable {c : Curve} {p : Pocket} {G : Set Ω} {L R : Ω → ℝ≥0 → ℂ}

theorem Reading.measurable_pathCode (Rd : Reading c p G L R) : Measurable (pathCode G p R) :=
  measurable_codeCurve (fun ω => (proper_path (Rd.isSegCurve ω)).1) fun t => Rd.measurable_path t

omit [StandardBorelSpace Ω] in
theorem Reading.pathCode_drv (Rd : Reading c p G L R) {ω : Ω} (hL : capLife (pathG G p R ω) = ⊤) :
    pathCode G p R ω = FlowLineLaw.drvPath (segDriver (pathG G p R ω)) ⊤ := by
  rw [drvPath_eq_path (Rd.isSegCurve ω) hL]
  exact codeCurve_proper _

omit [StandardBorelSpace Ω] in
theorem Reading.pathCode_eq (Rd : Reading c p G L R) {ω : Ω} (hω : ω ∈ G) :
    pathCode G p R ω = p.branch (codeCurve (R ω)) := by
  have S := Rd.pair ω hω
  rw [codeCurve_proper S.hR, S.branch_eq Rd.hp Rd.hs (Rd.times hω)]
  unfold pathCode
  simp only [Reading.path_eq hω]
  exact codeCurve_proper _

omit [StandardBorelSpace Ω] in
theorem Reading.pathCode_congr (Rd : Reading c p G L R) {ω ω' : Ω} (hω : ω ∈ G) (hω' : ω' ∈ G) {t : ℝ≥0}
    (ht : tL G p R ω ≤ t) (h : ∀ s ≤ t, R ω s = R ω' s) : pathCode G p R ω = pathCode G p R ω' := by
  obtain ⟨-, h2⟩ := Rd.agree hω hω' h
  rw [Reading.clk_eq hω, (Rd.thread hω).clk_top ht] at h2
  unfold pathCode
  congr 1
  funext r
  exact h2 r r.coe_nonneg le_top

/-- **Independence in the order of the crossings.** -/
theorem branches {Q : Measure Ω} [IsProbabilityMeasure Q] {κ : ℝ} {w' : Word} {b : ℝ}
    (hG : MeasurableSet G) (hQ : Q Gᶜ = 0) (hpair : ∀ ω ∈ G, Pair c (L ω) (R ω))
    (hRm : ∀ t, Measurable fun ω => R ω t)
    (hlaw : ∀ p : Pocket, p.ofChord c → p.side = .right → ∃ v : Word, v.legal ∧ p.readsWord w' v b ∧
      ∀ D : Set Ω, MeasurableSet D →
        (∀ ω ∈ G, ∀ ω' ∈ G, ∀ t : ℝ≥0, tE G p R ω < t → (∀ s ≤ t, R ω s = R ω' s) → ω ∈ D → ω' ∈ D) →
        Q D ≠ 0 → (∀ᵐ ω ∂Q[|D], capLife (pathG G p R ω) = ⊤) ∧
          chordal κ v = (Q[|D]).map fun ω => FlowLineLaw.drvPath (segDriver (pathG G p R ω)) ⊤) :
    (∀ p : Pocket, p.ofChord c → p.side = .right → ∃ v, p.readsWord w' v b ∧
      HasLawOn Q (fun ω => p.branch (codeCurve (R ω))) (chordal κ v)) ∧
    Across Q (fun p => p.ofChord c ∧ p.side = .right) (fun p ω => p.branch (codeCurve (R ω))) := by
  have hae : ∀ᵐ ω ∂Q, ω ∈ G := hQ
  have Rd : ∀ {p : Pocket}, p.ofChord c → p.side = .right → Reading c p G L R :=
    fun hp hs => ⟨hp, hs, hG, hpair, hRm⟩
  have hlaw' : ∀ p : Pocket, p.ofChord c → p.side = .right → ∃ v : Word, p.readsWord w' v b ∧
      ∀ D : Set Ω, MeasurableSet D →
        (∀ ω ∈ G, ∀ ω' ∈ G, ∀ t : ℝ≥0, tE G p R ω < t → (∀ s ≤ t, R ω s = R ω' s) → ω ∈ D → ω' ∈ D) →
        Q D ≠ 0 → chordal κ v = (Q[|D]).map (pathCode G p R) := by
    intro p hp hs
    obtain ⟨v, -, h1, h2⟩ := hlaw p hp hs
    refine ⟨v, h1, fun D hD hdep hD0 => ?_⟩
    obtain ⟨h3, h4⟩ := h2 D hD hdep hD0
    rw [h4]
    refine Measure.map_congr ?_
    filter_upwards [h3] with ω h5 using ((Rd hp hs).pathCode_drv h5).symm
  have hcode : ∀ {p : Pocket}, p.ofChord c → p.side = .right →
      pathCode G p R =ᵐ[Q] fun ω => p.branch (codeCurve (R ω)) := fun hp hs => by
    filter_upwards [hae] with ω hω using (Rd hp hs).pathCode_eq hω
  have huniv : ∀ p : Pocket, p.ofChord c → p.side = .right → ∃ v : Word, p.readsWord w' v b ∧
      chordal κ v = Q.map (pathCode G p R) ∧ ∀ D : Set Ω, MeasurableSet D →
        (∀ ω ∈ G, ∀ ω' ∈ G, ∀ t : ℝ≥0, tE G p R ω < t → (∀ s ≤ t, R ω s = R ω' s) → ω ∈ D → ω' ∈ D) →
        Q D ≠ 0 → chordal κ v = (Q[|D]).map (pathCode G p R) := by
    intro p hp hs
    obtain ⟨v, h1, h2⟩ := hlaw' p hp hs
    have h3 := h2 univ MeasurableSet.univ (fun _ _ _ _ _ _ _ _ => mem_univ _) (by simp)
    rw [cond_univ] at h3
    exact ⟨v, h1, h3, h2⟩
  refine ⟨fun p hp hs => ?_, fun n P hP hinj => ?_⟩
  · obtain ⟨v, h1, h2, -⟩ := huniv p hp hs
    exact ⟨v, h1, (Rd hp hs).measurable_pathCode.aemeasurable.congr (hcode hp hs),
      (Measure.map_congr (hcode hp hs)).symm.trans h2.symm⟩
  have key : iIndepFun (fun i => pathCode G (P i) R) Q := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s
    induction s using Finset.strongInduction with
    | _ s ih =>
    intro A hA
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => (P i).first) hne
    have hmeas : ∀ i ∈ s, MeasurableSet (pathCode G (P i) R ⁻¹' A i) := fun i hi =>
      (Rd (hP i).1 (hP i).2).measurable_pathCode (hA i hi)
    have ih' := ih (s.erase m) (Finset.erase_ssubset hm) (sets := A) fun i hi => hA i (Finset.mem_of_mem_erase hi)
    set D := ⋂ i ∈ s.erase m, pathCode G (P i) R ⁻¹' A i with hD
    have hDm : MeasurableSet D := Finset.measurableSet_biInter _ fun i hi => hmeas i (Finset.mem_of_mem_erase hi)
    have hsplit : ⋂ i ∈ s, pathCode G (P i) R ⁻¹' A i = D ∩ pathCode G (P m) R ⁻¹' A m := by
      conv_lhs => rw [← Finset.insert_erase hm]
      rw [Finset.set_biInter_insert, inter_comm]
    rw [hsplit, ← Finset.mul_prod_erase s _ hm, ← ih', mul_comm]
    obtain ⟨v, -, h1, h2⟩ := huniv (P m) (hP m).1 (hP m).2
    by_cases hD0 : Q D = 0
    · rw [hD0, zero_mul]; exact measure_mono_null inter_subset_left hD0
    have hdep : ∀ ω ∈ G, ∀ ω' ∈ G, ∀ t : ℝ≥0, tE G (P m) R ω < t → (∀ s ≤ t, R ω s = R ω' s) →
        ω ∈ D → ω' ∈ D := by
      intro ω hω ω' hω' t ht hR hωD
      rw [hD, mem_iInter₂] at hωD ⊢
      intro i hi
      obtain ⟨him, his⟩ := Finset.mem_erase.1 hi
      have hle : (P i).last ≤ (P m).first := by
        refine ((hpair ω hω).apart (hP i).1 (hP i).2 (hP m).1 (hP m).2 fun h => him (hinj h)).resolve_right fun h => ?_
        exact absurd (h.trans (hmax i his)) (not_le.2 (hP m).1.2.1)
      have h3 := (hpair ω hω).times_order (hP i).1 (hP i).2 (hP m).1 (hP m).2 hle
        ((Rd (hP i).1 (hP i).2).times hω) ((Rd (hP m).1 (hP m).2).times hω)
      have h4 := (Rd (hP i).1 (hP i).2).pathCode_congr hω hω' (h3.trans (ENNReal.coe_le_coe.2 ht.le)) hR
      have h5 : pathCode G (P i) R ω ∈ A i := hωD i hi
      show pathCode G (P i) R ω' ∈ A i
      rwa [← h4]
    have h3 := h2 D hDm hdep hD0
    have hc := (Rd (hP m).1 (hP m).2).measurable_pathCode
    have h4 : (Q[|D]) (pathCode G (P m) R ⁻¹' A m) = Q (pathCode G (P m) R ⁻¹' A m) := by
      rw [← Measure.map_apply hc (hA m hm), ← h3, h1, Measure.map_apply hc (hA m hm)]
    rw [← h4, cond_apply hDm, ← mul_assoc, ENNReal.mul_inv_cancel hD0 (measure_ne_top _ _), one_mul]
  exact key.congr fun i => hcode (hP i).1 (hP i).2

end IGBlueprint.Lib.ExtYu
