import IGBlueprint.Lib.S2_N11_4FrVFit
import IGBlueprint.Lib.S2_N11_4FrVRev
import IGBlueprint.Lib.S2_N11_4FreMono
import IGBlueprint.Lib.N11_4CupShield

/-!
# Node 11.4, `ReverseStep`: the comparison of the reversed alternative chord with the fixed chord

The gate of `GateStep` is made in the chart of a third chord, whose region is the rectangle `-1 < re < r₀`,
`|im| < 5/4` of the box, and carried to the charts of the two others.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-- Two chords which read like a third one read like each other. -/
theorem reading_trans {a b c : ChordData} {u v w : Sph} (h1 : a.sameReading c u w) (h2 : b.sameReading c v w) :
    a.sameReading b u v := by
  have hp0 : (pole : Sph) ≠ pt 0 := fun e => OnePoint.coe_ne_infty (0 : ℂ) e.symm
  have hr0 : ∀ {s : Side} {y : ℝ}, y ∈ s.ray → realPt y ≠ pt 0 := fun {s y} hy e =>
    ray_ne hy (realPt_inj (e.trans (by simp [realPt])))
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨s, x, hx, y, hy, a1, a2, a3⟩
  · rcases h2 with ⟨b1, -⟩ | ⟨-, b2⟩ | ⟨t, x', -, y', -, -, b2, -⟩
    · exact Or.inl ⟨a1, b1⟩
    · exact absurd (a2.symm.trans b2) hp0
    · exact absurd (b2.symm.trans a2) (OnePoint.coe_ne_infty _)
  · rcases h2 with ⟨-, b2⟩ | ⟨b1, -⟩ | ⟨t, x', -, y', hy', -, b2, -⟩
    · exact absurd (b2.symm.trans a2) hp0
    · exact Or.inr (Or.inl ⟨a1, b1⟩)
    · exact absurd (b2.symm.trans a2) (hr0 hy')
  · rcases h2 with ⟨-, b2⟩ | ⟨-, b2⟩ | ⟨t, x', hx', y', hy', b1, b2, b3⟩
    · exact absurd (a2.symm.trans b2) (OnePoint.coe_ne_infty _)
    · exact absurd (a2.symm.trans b2) (hr0 hy)
    · obtain rfl := realPt_inj (a2.symm.trans b2)
      obtain rfl := ray_side hy hy'
      exact Or.inr (Or.inr ⟨s, x, hx, x', hx', a1, b1, a3.trans b3.symm⟩)

/-- Two carried partitions of the same partition. -/
def both (d₁ d₂ : ChordData) (Q : Partition 1) (φ₁ φ₂ : SphereMap) : Comparison 1 :=
  ⟨fun t => cond t (pull d₂ Q φ₂) (pull d₁ Q φ₁), ⟨∅, id⟩, ∅⟩

theorem both_validW {d₁ d₂ : ChordData} {Q : Partition 1} {φ₁ φ₂ : SphereMap} {N : ℕ} {B δ : ℝ}
    (hQ : Partition.validW Q N B δ) (h1 : Comparison.validW (pair d₁ Q φ₁) N B δ)
    (h2 : Comparison.validW (pair d₂ Q φ₂) N B δ) (hi : InjOn φ₂ (fitDom Q)) (c1 : (pull d₁ Q φ₁).inCap 0 pole)
    (c2 : (pull d₂ Q φ₂).inCap 0 pole) : Comparison.validW (both d₁ d₂ Q φ₁ φ₂) N B δ := by
  obtain ⟨a1, a2, ⟨a3, a4, -⟩, a5, a6, a7⟩ := h1
  obtain ⟨-, -, ⟨b3, b4, -⟩, b5, b6, b7⟩ := h2
  refine ⟨a1, a2, ⟨fun z hz => (a3 hz).trans (b3 hz).symm, fun z hz hw => ?_, Or.inr ⟨0, c1, c2⟩⟩, fun t => ?_,
    fun i z hz => (a6 i hz).trans (b6 i hz).symm, fun i z hz => reading_trans (a7 i z hz) (b7 i z hz)⟩
  · refine reading_trans (a4 z hz hw) (b4 z hz fun k => hw ?_)
    have k' : φ₂ (Q.core z) ∈ (pull d₂ Q φ₂).wall := k
    rw [pull_wall] at k'
    obtain ⟨w, hw', e⟩ := k'
    have := hi (wall_subset_fitDom Q hw') (Or.inl (core_mapsTo_closure hQ hz.1)) e
    show φ₁ (Q.core z) ∈ (pull d₁ Q φ₁).wall
    rw [pull_wall, ← this]
    exact mem_image_of_mem _ hw'
  · cases t
    · exact a5 false
    · exact b5 false

/-- **The rear segments lie in the box**, between `v` and the end of the corridor. -/
theorem rear_trace {F : BoxData} {N : ℕ} {H : ℝ} (hv : N11_4R.boxValid F N H) (hi : Inner F) {c : Curve}
    (h : F.rear c) : c.trace ⊆ F.box.F '' {z : ℂ | z.re ∈ Ico 0 (9 / 2) ∧ |z.im| < 1} := by
  obtain ⟨-, -, hu, hf⟩ := h
  obtain ⟨η, hη, hn, hp, -⟩ := hi.corridor
  rw [← N14_1.trace_rev_eq c, trace_after_through c.rev F.box.w]
  refine union_subset (((hv.2.2.2.2.2.2.2.1 _ hu).2.2.2).trans (image_mono fun z hz => ?_)) ?_
  · exact ⟨⟨hz.2.1, by linarith [hz.2.2]⟩, hz.1.2⟩
  · obtain ⟨t, ⟨t0, t1, -⟩, h1⟩ := hf
    have h2 := h1 0 (by rw [hn]; exact one_pos)
    rw [hn] at t1
    rw [zero_add, t0, t1, StrongMarkov.part_zero_one', hp] at h2
    exact h2.trans (image_mono fun z hz => ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2, hη.1]⟩)

/-- **`ReverseStep`** (P4 of the walk-free departure) from `GateStep`. -/
theorem reverseStep (h : GateStep) : ReverseStep := by
  intro J hJ r₀ K₁ U S D r a b ℓ₀ C
  have hbox := hJ.models.midBox J.i
  have hin : Inner (J.box .free).F := hJ.models.midInner J.i
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE : (J.box .free).F.box.valid := hv.1
  have hr := D.range
  have R := rc hr
  have hz0 : (pt 0 : Sph) ∉ half := by
    have := realPt_notMem 0
    simpa [realPt] using this
  have hpt : (J.box .free).F.point ∉ half := fun k => hz0 ((turn_mem_half _ _).1 k)
  have D₁ := meet_rev hE hpt D C
  have D₂ : Meet (J.box .free).F.box r₀ (J.box .free).F.fixed :=
    meet_fixed hE hr hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1 D.launch D.goal D.region
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := exists_mid hE R
  have M : Mid (J.box .free).F.box r₀ m := ⟨m1, m2, m3, m4, m5⟩
  obtain ⟨ℓ, hℓ, hseg, hend⟩ := exists_len hE R m1 m3 m4 m5
  obtain ⟨core, gate, δ, hδ, hQ, hT1, hT2, hfit, hpo, hcap, Z, hZh, hZc, hZg, hZd, hZe⟩ := h m m1 ℓ hℓ
    (fun s x hx hs => by
      refine absurd hx (notMem_marks (ray_ne hs) fun t p hp => ?_)
      rw [m2] at hp
      cases t <;> simp [Word.bare, Word.atSide, Side.select] at hp)
    _ (low_compact hE hr m1) (low_seg hE hr M hseg)
  obtain ⟨N₀, B₀, -, n0⟩ := exists_bounded m
  obtain ⟨N₁, B₁, -, n1⟩ := exists_bounded a.reverse
  obtain ⟨N₂, B₂, -, n2⟩ := exists_bounded (J.box .free).F.fixed
  set N := max N₀ (max N₁ N₂) with hN
  set B := max B₀ (max B₁ B₂) with hB
  have hQv := hQ N B (bounded_mono n0 (le_max_left _ _) (le_max_left _ _))
  set Q : Partition 1 := ⟨m, core, gate⟩ with hQd
  have hG : IsCompact (gate 0 '' transverse) :=
    isCompact_transverse.image_of_continuousOn ((hQv.2.2.1 0).1.mono transverse_subset_withRails)
  have hGs : gate 0 '' transverse ⊆ half ∪ seg ℓ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfit (gate_mem_fitDom Q 0 (transverse_subset_withRails hz))
  -- one chord near the launch point
  have key : ∀ d : ChordData, Meet (J.box .free).F.box r₀ d → d.bounded N B → ∃ φ : SphereMap,
      Comparison.validW (pair d Q φ) N B δ ∧ InjOn φ (fitDom Q) ∧ (pull d Q φ).inCap 0 pole ∧
        (pair d Q φ).shieldsAll (J.box .free).F.rear := by
    intro d Dd hb
    obtain ⟨φ, hφ⟩ := exists_chg hE hr Dd M hℓ hseg
    have hc := cap_of hE hr Dd M hseg hend hφ hG hGs hZh hZc hZd hZe hZg
    obtain ⟨f1, f2, f3⟩ := fit_of m2 hQv hfit hpo hcap hφ hc
    exact ⟨φ, pair_validW hQv f2 hδ Dd.good hb, f1.inj, f3,
      shields_of hE hr Dd M hQv hT1 hT2 f1 fun c hc => rear_trace hv hin hc⟩
  obtain ⟨φ₁, v1, -, c1, s1⟩ := key _ D₁
    (bounded_mono n1 ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨φ₂, v2, i2, c2, s2⟩ := key _ D₂
    (bounded_mono n2 ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨N, B, δ, |level ((pull a.reverse Q φ₁).place 0 rCenter)|, hδ,
    both a.reverse (J.box .free).F.fixed Q φ₁ φ₂, both_validW hQv v1 v2 i2 c1 c2, fun i => ?_, rfl, rfl, fun t => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact le_rfl
  · cases t
    · exact s1 false
    · exact s2 false

#print axioms reverseStep

end Lib.N11_4FrV
end IGBlueprint
