import IGBlueprint.Lib.N31_8FinBall
import IGBlueprint.Lib.N4_5B

/-!
# Node 31.8: a common arc of two paths, and functions which are locally constant almost everywhere

`along_of_subset`: a short arc of one path inside a simple arc of the other path is a common arc in the frozen sense.
`flat_const`: a function which is almost everywhere constant near each point of a connected open set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {x y : ℝ → ℂ} {s t a b : ℝ} {g : ℂ → ℝ}

theorem simple_arc (h : s < t) (hc : ContinuousOn x (Icc s t)) (hi : InjOn x (Icc s t)) : (arc x s t).Simple := by
  rw [arc_eq h.le hc]
  refine N4_5B.simple_ofRaw fun p q he => ?_
  have h1 : x (s + (t - s) * p) = x (s + (t - s) * q) := OnePoint.coe_injective he
  have hm : ∀ p : unitInterval, s + (t - s) * (p : ℝ) ∈ Icc s t := fun p =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h.le) p.2.1), by nlinarith [p.2.2, sub_pos.2 h]⟩
  have h2 := hi (hm p) (hm q) h1
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 h).ne' (add_left_cancel h2))

/-- **Common arcs.** -/
theorem along_of_subset (hst : s < t) (cx : ContinuousOn x (Icc s t)) (ix : InjOn x (Icc s t)) (cy : ContinuousOn y (Icc a b))
    (iy : InjOn y (Icc a b)) (hsub : ∀ r ∈ Icc s t, ∃ q ∈ Icc a b, y q = x r) :
    ∃ u v, (pass x).along (pass y) s t u v ∧ ∀ i ∈ Ioo s t, ∃ j ∈ uIoo u v, x i = y j := by
  choose! σ h1 h2 using hsub
  have hi : InjOn σ (Icc s t) := fun p hp q hq he => ix hp hq (by rw [← h2 p hp, ← h2 q hq, he])
  have hc : ContinuousOn σ (Icc s t) := by
    refine continuousOn_iff_isClosed.2 fun K hK => ?_
    have hcl : IsClosed (y '' (Icc a b ∩ K)) := ((isCompact_Icc.inter_right hK).image_of_continuousOn
      (cy.mono inter_subset_left)).isClosed
    obtain ⟨F, hF, hF'⟩ := continuousOn_iff_isClosed.1 cx _ hcl
    refine ⟨F, hF, ?_⟩
    rw [← hF']
    ext r; constructor
    · rintro ⟨hr1, hr2⟩
      exact ⟨⟨σ r, ⟨h1 r hr2, hr1⟩, h2 r hr2⟩, hr2⟩
    · rintro ⟨⟨q, hq, hqe⟩, hr2⟩
      refine ⟨?_, hr2⟩
      have : q = σ r := iy hq.1 (h1 r hr2) (by rw [hqe, h2 r hr2])
      rw [mem_preimage, ← this]; exact hq.2
  have ms : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have mt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hsimple : ((pass x).piece s t).Simple := simple_arc hst cx ix
  have hinj : InjOn y (uIcc (σ s) (σ t)) := iy.mono (by
    rw [uIcc]; exact Icc_subset_Icc (le_min (h1 s ms).1 (h1 t mt).1) (max_le (h1 s ms).2 (h1 t mt).2))
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hst.le hc hi with hm | hm
  · have hlt : σ s < σ t := hm ms mt hst
    have hp : arc x s t = arc y (σ s) (σ t) := arc_of_fol hst cx (cy.mono (Icc_subset_Icc (h1 s ms).1 (h1 t mt).2)) ⟨hc, hm, h2⟩
    refine ⟨σ s, σ t, ⟨hst, hlt.ne, subset_univ _, subset_univ _, hsimple, hp, ix, hinj⟩, fun i hi' => ⟨σ i, ?_, ?_⟩⟩
    · rw [uIoo_of_lt hlt]
      exact ⟨hm ms (Ioo_subset_Icc_self hi') hi'.1, hm (Ioo_subset_Icc_self hi') mt hi'.2⟩
    · exact (h2 i (Ioo_subset_Icc_self hi')).symm
  · have hlt : σ t < σ s := hm ms mt hst
    have hc' : ContinuousOn (neg y) (Icc (-σ s) (-σ t)) :=
      contOn_neg (cy.mono (Icc_subset_Icc (h1 t mt).1 (h1 s ms).2))
    have hp : arc x s t = arc y (σ s) (σ t) := by
      rw [arc_back (α := y)]
      refine arc_of_fol (σ := fun r => -σ r) hst cx hc' ⟨hc.neg, fun p hp q hq hpq => neg_lt_neg (hm hp hq hpq), fun r hr => ?_⟩
      show y (- -σ r) = x r
      rw [neg_neg]; exact h2 r hr
    refine ⟨σ s, σ t, ⟨hst, hlt.ne', subset_univ _, subset_univ _, hsimple, hp, ix, hinj⟩, fun i hi' => ⟨σ i, ?_, ?_⟩⟩
    · rw [uIoo_comm, uIoo_of_lt hlt]
      exact ⟨hm (Ioo_subset_Icc_self hi') mt hi'.2, hm ms (Ioo_subset_Icc_self hi') hi'.1⟩
    · exact (h2 i (Ioo_subset_Icc_self hi')).symm

/-! ### Functions which are locally constant almost everywhere -/

theorem Flat.exists_open {p : ℂ} (h : Flat g p) : ∃ c, ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ᵐ w ∂volume.restrict W, g w = c := by
  obtain ⟨c, W, hW, hc⟩ := h
  obtain ⟨W', hW', hWo, hpW⟩ := _root_.mem_nhds_iff.1 hW
  exact ⟨c, W', hWo, hpW, ae_restrict_of_ae_restrict_of_subset hW' hc⟩

theorem flat_open : IsOpen {p | Flat g p} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨c, W, hW, hpW, hc⟩ := Flat.exists_open hp
  exact mem_of_superset (hW.mem_nhds hpW) fun q hq => ⟨c, W, hW.mem_nhds hq, hc⟩

theorem flat_const {A : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) (h : ∀ p ∈ A, Flat g p) :
    ∃ c, ∀ᵐ w ∂volume.restrict A, g w = c := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨c₀, W₀, hW₀, hpW₀, hc₀⟩ := (h p₀ hp₀).exists_open
  refine ⟨c₀, ?_⟩
  let S : ℝ → Set ℂ := fun c => {p | ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ᵐ w ∂volume.restrict W, g w = c}
  have hS : ∀ c, IsOpen (S c) := fun c => isOpen_iff_mem_nhds.2 fun p ⟨W, hW, hpW, hc⟩ =>
    mem_of_superset (hW.mem_nhds hpW) fun q hq => ⟨W, hW, hq, hc⟩
  have hdis : ∀ c c' p, p ∈ S c → p ∈ S c' → c = c' := fun c c' p ⟨W, hW, hpW, hc⟩ ⟨W', hW', hpW', hc'⟩ =>
    value_unique (hW.inter hW') ⟨p, hpW, hpW'⟩ (ae_restrict_of_ae_restrict_of_subset inter_subset_left hc)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hc')
  have hsub : A ⊆ S c₀ := by
    refine hAc.subset_left_of_subset_union (hS c₀) (isOpen_iUnion fun c : {c // c ≠ c₀} => hS c) ?_ ?_ ⟨p₀, hp₀, W₀, hW₀, hpW₀, hc₀⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨c, hc⟩ := mem_iUnion.1 hp'
      exact c.2 (hdis _ _ p hc hp)
    · intro p hp
      obtain ⟨c, W, hW, hpW, hc⟩ := (h p hp).exists_open
      by_cases hcc : c = c₀
      · subst hcc; exact .inl ⟨W, hW, hpW, hc⟩
      · exact .inr (mem_iUnion.2 ⟨⟨c, hcc⟩, W, hW, hpW, hc⟩)
  rw [ae_restrict_iff' hA.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun p hp => ?_
  have hpA : p ∈ A := by by_contra hn; exact hp fun h => absurd h hn
  obtain ⟨W, hW, hpW, hc⟩ := hsub hpA
  refine ⟨{w | ¬ (w ∈ A → g w = c₀)} ∩ W, inter_mem_nhdsWithin _ (hW.mem_nhds hpW), ?_⟩
  rw [ae_restrict_iff' hW.measurableSet, ae_iff] at hc
  refine measure_mono_null ?_ hc
  rintro w ⟨h2, h1⟩ h3
  exact h2 fun _ => h3 h1

end IGBlueprint.Lib.N31_8Fin
