import IGBlueprint.S10EndData
import IGBlueprint.Lib.N12_1FinArc
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N6_4FinJoin
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N15_8FinArc

/-!
# Node 10.7: common prefixes and the drawn pieces

(`IGBlueprint.S10End` is used for its definitions only.)
`after_part`: the rest of a simple curve after an initial part. `same_first`: two chords with the same part
up to the first exit from a ball, which stay off the region after it, have the same visits. `same_last`: a
curve that is a cut followed by a chord. `piece_rel`: the piece drawn between two cursors.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (pieceOf step_past)

theorem compact_half : IsCompact (closure half) := isClosed_closure.isCompact

/-- The rest of a simple curve after an initial part. -/
theorem after_part {c : Curve} (hc : c.Simple) {t : ℝ} (ht : t ∈ unitInterval) :
    c.after (c.part 0 t) = c.part t 1 := by
  obtain ⟨s, hs, hpre, hsuff⟩ := Classical.epsilon_spec (show ∃ d, ∃ u ∈ unitInterval,
    c.part 0 u = c.part 0 t ∧ c.part u 1 = d from ⟨c.part t 1, t, ht, rfl, rfl⟩)
  have h1 := congrArg Curve.finish hpre
  rw [N1_1J.part_finish, N1_1J.part_finish] at h1
  have h2 := hc hs ht h1
  change c.part s 1 = c.after (c.part 0 t) at hsuff
  rw [← hsuff, h2]

/-- The parts of an image are the images of the parts, at another time. -/
theorem map_parts {γ : Curve} {g : SphereMap} (hs : γ.Simple) (hγ : γ.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) (hi : InjOn g (closure half)) {t : ℝ} (ht : t ∈ unitInterval) :
    ∃ θ ∈ unitInterval, (γ.map g).part 0 θ = (γ.part 0 t).map g ∧
      (γ.map g).part θ 1 = (γ.part t 1).map g := by
  have hc : ∀ q ∈ closure half, (Curve.const q).map g = .const (g q) := fun q hq => by
    rw [N17_2Chart.map_eq compact_half (c := .const q) (by
      rw [DefectA06.trace_const]; exact singleton_subset_iff.2 hq) hg]
    refine Eq.trans ?_ (CurveMeas.const_eq (g q)).symm
    congr 1
    ext u
    show g ((Curve.const q).rep u) = g q
    have := N17_2Chart.rep_mem_trace (.const q) u
    rw [DefectA06.trace_const] at this
    rw [this]
  have hm := map_facts hγ hg
  rcases ht.1.eq_or_lt with h0 | h0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · rw [← h0, part_same, part_same, hc _ (hγ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)]
      exact congrArg _ hm.1
    · rw [← h0, N1_1.part_zero_one, N1_1.part_zero_one]
  rcases ht.2.eq_or_lt with h1 | h1
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [h1, N1_1.part_zero_one, N1_1.part_zero_one]
    · rw [h1, part_same, part_same, hc _ (hγ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)]
      exact congrArg _ hm.2.1
  have hj := N6_4Fin.map_joinC hs hγ hg hi ⟨h0, h1⟩
  have hA : ((γ.part 0 t).map g).finish = ((γ.part t 1).map g).start := by
    rw [N6_4Fin.finish_part_map hγ hg le_rfl ht.1 ht.2, N6_4Fin.start_part_map hγ hg ht.1 ht.2 le_rfl]
  rw [N1_1J.joinC_eq_join hA] at hj
  have hinj : ∀ {x y : ℝ}, x ∈ unitInterval → y ∈ unitInterval → x ≠ y → g (γ.run x) ≠ g (γ.run y) :=
    fun hx hy h he => h (hs hx hy (hi (hγ ⟨_, hx, rfl⟩) (hγ ⟨_, hy, rfl⟩) he))
  obtain ⟨θ, h2, h3, h4, h5⟩ := N1_1J.join_parts hA ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show ((γ.part 0 t).map g).finish ≠ ((γ.part 0 t).map g).start
    rw [N6_4Fin.finish_part_map hγ hg le_rfl ht.1 ht.2, N6_4Fin.start_part_map hγ hg le_rfl ht.1 ht.2]
    exact hinj ht ⟨le_rfl, zero_le_one⟩ h0.ne'⟩ (by
    rw [N6_4Fin.finish_part_map hγ hg ht.1 ht.2 le_rfl, N6_4Fin.start_part_map hγ hg ht.1 ht.2 le_rfl]
    exact hinj ht ⟨zero_le_one, le_rfl⟩ h1.ne)
  rw [hj] at h4 h5
  exact ⟨θ, ⟨h2.le, h3.le⟩, h4, h5⟩

/-- The visits of the rest of an image. -/
theorem after_map {γ : Curve} {g : SphereMap} (hs : γ.Simple) (hγ : γ.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) (hi : InjOn g (closure half)) {t : ℝ} (ht : t ∈ unitInterval) :
    Curve.Prefix ((γ.part 0 t).map g) (γ.map g) ∧
      ((γ.map g).after ((γ.part 0 t).map g)).trace = g '' (γ.run '' Icc t 1) := by
  obtain ⟨θ, hθ, h1, h2⟩ := map_parts hs hγ hg hi ht
  refine ⟨⟨θ, hθ, h1⟩, ?_⟩
  rw [← h1, after_part (simple_map hs hγ hg hi) hθ, h2, (map_facts ?_ hg).2.2,
    N15_1.trace_part γ ht.1 ht.2 le_rfl]
  rw [N15_1.trace_part γ ht.1 ht.2 le_rfl]
  rintro _ ⟨u, hu, rfl⟩
  exact hγ ⟨u, ⟨ht.1.trans hu.1, hu.2⟩, rfl⟩

/-- **The same first part.** -/
theorem same_first {γ c : Curve} {g : SphereMap} {N Z : Set Sph} (hs : γ.Simple)
    (hγ : γ.trace ⊆ closure half) (hs' : c.Simple) (hc : c.trace ⊆ closure half)
    (hg : ContinuousOn g (closure half)) (hi : InjOn g (closure half)) (he : γ.through Z = c.through Z)
    (h1 : ∀ u ∈ Icc (γ.firstTime Z) 1, g (γ.run u) ∉ N)
    (h2 : ∀ u ∈ Icc (c.firstTime Z) 1, g (c.run u) ∉ N) : SameEndVisits N (γ.map g) (c.map g) := by
  have t1 : γ.firstTime Z ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have t2 : c.firstTime Z ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  obtain ⟨p1, q1⟩ := after_map hs hγ hg hi t1
  obtain ⟨p2, q2⟩ := after_map hs' hc hg hi t2
  change Curve.Prefix ((γ.through Z).map g) _ at p1
  change Curve.Prefix ((c.through Z).map g) _ at p2
  change ((γ.map g).after ((γ.through Z).map g)).trace = _ at q1
  change ((c.map g).after ((c.through Z).map g)).trace = _ at q2
  refine ⟨(γ.through Z).map g, p1, he ▸ p2, ?_, ?_⟩
  · rw [q1, Set.disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact h1 u hu
  · rw [he, q2, Set.disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact h2 u hu

theorem rev_trace (c : Curve) : c.rev.trace = c.trace := by
  have h : ∀ c : Curve, c.rev.trace ⊆ c.trace := fun c => by
    rintro _ ⟨u, hu, rfl⟩
    rw [N1_2.run_eq_rep c.rev ⟨u, hu⟩]
    have h1 := N17_2Comp.trace_ofRaw_subset (q := N17_2Rev.revRaw c.rep) (N9_8.isClosed_trace c)
      fun v => N17_2Chart.rep_mem_trace c _
    rw [← N17_2Rev.rev_eq] at h1
    exact h1 (N17_2Chart.rep_mem_trace _ _)
  exact (h c).antisymm (by simpa only [N6_5Fin.rev_rev] using h c.rev)

/-- The parts of the reversed curve. -/
theorem rev_parts {γ : Curve} (hs : γ.Simple) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ θ ∈ unitInterval, γ.rev.part 0 θ = (γ.part t 1).rev ∧ γ.rev.part θ 1 = (γ.part 0 t).rev := by
  have hA := N14_1.simple_rev (N4_5B.simple_part hs h0.le h1 le_rfl)
  have hB := N14_1.simple_rev (N4_5B.simple_part hs le_rfl h0 h1.le)
  have hAB : (γ.part t 1).rev.finish = (γ.part 0 t).rev.start := by
    rw [N31_6.finish_rev, N31_6.start_rev, N31_6.start_part, N31_6.finish_part]
  have hI : t ∈ unitInterval := ⟨h0.le, h1.le⟩
  have hd : ∀ p ∈ (γ.part t 1).rev.trace, p ∈ (γ.part 0 t).rev.trace → p = (γ.part 0 t).rev.start := by
    intro p hp hp'
    rw [rev_trace, N15_1.trace_part γ h0.le h1.le le_rfl] at hp
    rw [rev_trace, N15_1.trace_part γ le_rfl h0.le h1.le] at hp'
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, he⟩ := hp'
    have := hs ⟨hv.1, hv.2.trans h1.le⟩ ⟨h0.le.trans hu.1, hu.2⟩ he
    rw [N31_6.start_rev, N31_6.finish_part, le_antisymm (this ▸ hv.2) hu.1]
  have hj : (γ.part t 1).rev.join (γ.part 0 t).rev = γ.rev := by
    refine N15_8Fin.ext_trace (simple_join hAB hA hB hd) (N14_1.simple_rev hs) ?_ ?_
    · rw [N31_6.start_join hAB, N31_6.start_rev, N31_6.start_rev, N31_6.finish_part]; rfl
    · rw [trace_join hAB, rev_trace, rev_trace, rev_trace, N15_1.trace_part γ h0.le h1.le le_rfl,
        N15_1.trace_part γ le_rfl h0.le h1.le, union_comm, ← image_union, Icc_union_Icc_eq_Icc h0.le h1.le]
      rfl
  obtain ⟨θ, h2, h3, h4, h5⟩ := N1_1J.join_parts hAB ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show (γ.part t 1).rev.finish ≠ (γ.part t 1).rev.start
    rw [N31_6.finish_rev, N31_6.start_rev, N31_6.start_part, N31_6.finish_part]
    exact fun h => h1.ne (hs hI ⟨zero_le_one, le_rfl⟩ h)⟩ (by
    rw [N31_6.finish_rev, N31_6.start_rev, N31_6.start_part, N31_6.finish_part]
    exact fun h => h0.ne' (hs hI ⟨le_rfl, zero_le_one⟩ h))
  rw [hj] at h4 h5
  exact ⟨θ, ⟨h2.le, h3.le⟩, h4, h5⟩

/-- **The same last part.** The reversed curve starts with the reversed rest. -/
theorem same_last {γ : Curve} {N : Set Sph} (hs : γ.Simple) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : ∀ u ∈ Icc 0 t, γ.run u ∉ N) : SameEndVisits N γ.rev (γ.part t 1).rev := by
  obtain ⟨θ, hθ, h2, h3⟩ := rev_parts hs h0 h1
  have hI1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hA := N14_1.simple_rev (N4_5B.simple_part hs h0.le h1 le_rfl)
  refine ⟨(γ.part t 1).rev, ⟨θ, hθ, h2⟩, ⟨1, hI1, N1_1.part_zero_one _⟩, ?_, ?_⟩
  · rw [← h2, after_part (N14_1.simple_rev hs) hθ, h3, rev_trace,
      N15_1.trace_part γ le_rfl h0.le h1.le, Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  · have h4 := after_part hA hI1
    rw [N1_1.part_zero_one, part_same] at h4
    rw [h4, DefectA06.trace_const, Set.disjoint_singleton_left]
    show (γ.part t 1).rev.finish ∉ N
    rw [N31_6.finish_rev, N31_6.start_part]
    exact h t ⟨h0.le, le_rfl⟩

variable {p : Pass}

/-- **The piece drawn between two cursors.** -/
theorem piece_rel (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) : (p.cursor (n + 1)).past.after (p.cursor n).past =
      (pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart := by
  obtain ⟨hw, hs⟩ := N12_1Fin.piece_walk hk hu hR h
  have hT := (st_all hk hu hR n h).1.trav
  obtain ⟨hj, -, -, -⟩ := hT.ext hw hs
  have e : (p.cursor (n + 1)).past =
      (p.cursor n).past.join ((pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart) := by
    show ((fun c : Cursor => c.step p.k p.side)^[n + 1] _).past = _
    rw [Function.iterate_succ_apply']
    exact step_past h
  have hm := map_facts hw.sub hT.emb.cont
  have hsm := simple_map hs hw.sub hT.emb.cont hT.emb.inj
  have hab : (p.cursor n).past.finish = ((pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart).start := by
    rw [hm.1, hw.start, hT.tip]
  rw [e]
  rcases hT.simple with h1 | h1
  · obtain ⟨θ, h2, h3, h4, h5⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, fun h =>
      zero_ne_one (h1 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h).symm⟩ (fun h =>
      zero_ne_one (hsm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h))
    have h6 := after_part hj ⟨h2.le, h3.le⟩
    rwa [h4, h5] at h6
  · rw [h1] at hab ⊢
    have h2 : Curve.const (pt 0) =
        .const ((pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart).start := by
      rw [← hab]
      congr 1
      exact (N42_1Fin.finish_const _).symm
    rw [h2, const_join hsm]
    have h3 := after_part hsm ⟨le_rfl, zero_le_one⟩
    rwa [N1_1.part_zero_one, part_same] at h3

end IGBlueprint.Lib.N10_7Fin
