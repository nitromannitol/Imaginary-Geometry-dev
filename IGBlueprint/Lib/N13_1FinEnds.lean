import IGBlueprint.Lib.N13_1FinTwo
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N15_8FinGlue
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 13.1: a simple path cut at two times

`Cut x e τ σ`: the path `x` starts with `e.1` up to the time `τ`, and ends, read backwards, with `e.2` from the
time `σ`. The pieces of the node are parts of `x`, and `x` is the attachment of its middle piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)

local notation "I" => unitInterval

theorem part_flip (c : Curve) (a b : ℝ) : (c.part a b).rev = c.part b a := by
  rw [N17_2Glue.part_eq, N17_2Rev.rev_ofRaw, N17_2Glue.part_eq]
  congr 1
  ext u
  rw [N17_2Rev.revRaw_apply, N17_2Glue.partRaw_apply, N17_2Glue.partRaw_apply]
  congr 1
  rw [unitInterval.coe_symm_eq]; ring

structure Cut (x : Curve) (e : StubPair) (τ σ : ℝ) : Prop where
  t0 : 0 < τ
  ts : τ < σ
  s1 : σ < 1
  e1 : x.part 0 τ = e.1
  e2 : (x.part σ 1).rev = e.2

namespace Cut

variable {x : Curve} {e : StubPair} {τ σ : ℝ}

theorem tI (h : Cut x e τ σ) : τ ∈ I := ⟨h.t0.le, (h.ts.trans h.s1).le⟩
theorem sI (h : Cut x e τ σ) : σ ∈ I := ⟨(h.t0.trans h.ts).le, h.s1.le⟩

theorem fin1 (h : Cut x e τ σ) : e.1.finish = x.run τ := by rw [← h.e1, finish_part]
theorem fin2 (h : Cut x e τ σ) : e.2.finish = x.run σ := by rw [← h.e2, finish_rev, start_part]

theorem after (h : Cut x e τ σ) (hs : x.Simple) : x.after e.1 = x.part τ 1 := by
  rw [← h.e1, N10_7Fin.after_part hs h.tI]

theorem between (h : Cut x e τ σ) (hs : x.Simple) : x.between e.2.finish e.1.finish = x.part σ τ := by
  unfold Curve.between
  rw [h.fin1, h.fin2, N15_8Fin.firstTime_run hs h.sI, N15_8Fin.firstTime_run hs h.tI]

theorem tr1 (h : Cut x e τ σ) : e.1.trace = x.run '' Icc 0 τ := by
  rw [← h.e1, N15_1.trace_part x le_rfl h.t0.le h.tI.2]
theorem tr2 (h : Cut x e τ σ) : e.2.trace = x.run '' Icc σ 1 := by
  rw [← h.e2, N10_7Fin.rev_trace, N15_1.trace_part x h.sI.1 h.s1.le le_rfl]
theorem trM (h : Cut x e τ σ) : (x.part σ τ).trace = x.run '' Icc τ σ := by
  rw [← part_flip x τ σ, N10_7Fin.rev_trace, N15_1.trace_part x h.t0.le h.ts.le h.s1.le]

theorem sm (h : Cut x e τ σ) (hs : x.Simple) : (x.part σ τ).Simple := by
  rw [← part_flip x τ σ]
  exact N14_1.simple_rev (N4_5B.simple_part hs h.t0.le h.ts h.s1.le)

theorem open_part {a b : ℝ} (hs : x.Simple) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (x.part a b).openTrace = x.run '' Ioo a b := by
  rw [openTrace_simple (N4_5B.simple_part hs ha hab hb), N15_1.trace_part x ha hab.le hb, start_part, finish_part]
  ext p; constructor
  · rintro ⟨⟨u, hu, rfl⟩, hn⟩
    refine ⟨u, ⟨hu.1.lt_of_ne fun h => hn (.inl (by rw [h])), hu.2.lt_of_ne fun h => hn (.inr ?_)⟩, rfl⟩
    rw [h]; rfl
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, ?_⟩
    have uI : u ∈ I := ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩
    rintro (h | h)
    · exact hu.1.ne' (hs uI ⟨ha, hab.le.trans hb⟩ h)
    · exact hu.2.ne (hs uI ⟨ha.trans hab.le, hb⟩ h)

theorem openM (h : Cut x e τ σ) (hs : x.Simple) : (x.part σ τ).openTrace = x.run '' Ioo τ σ := by
  rw [openTrace_simple (h.sm hs), ← open_part hs h.t0.le h.ts h.s1.le,
    openTrace_simple (N4_5B.simple_part hs h.t0.le h.ts h.s1.le), h.trM,
    N15_1.trace_part x h.t0.le h.ts.le h.s1.le, start_part, finish_part, start_part, finish_part, pair_comm]

end Cut

/-- **The attachment of a piece.** -/
theorem attach_cut {e : StubPair} {y : Curve} (h1 : e.1.Simple) (h2 : e.2.Simple) (hy : y.Simple)
    (hd : Disjoint e.1.trace e.2.trace) (hs : y.start = e.2.finish) (hf : y.finish = e.1.finish)
    (d1 : Disjoint y.openTrace e.1.trace) (d2 : Disjoint y.openTrace e.2.trace) :
    (e.attach y).Simple ∧ (e.attach y).start = e.1.start ∧ (e.attach y).finish = e.2.start ∧
      (e.attach y).trace = e.1.trace ∪ y.trace ∪ e.2.trace ∧
      ∃ τ σ, Cut (e.attach y) e τ σ ∧ (e.attach y).part σ τ = y := by
  have m1 : ∀ p ∈ e.1.trace, p ∈ y.trace → p = e.1.finish := fun p hp hp' => by
    rcases trace_split y hp' with h | h | h
    · exact absurd hp (Set.disjoint_left.1 d1 h)
    · rw [h, hs] at hp
      exact absurd (N7_3Fin.finish_mem e.2) (Set.disjoint_left.1 hd hp)
    · exact h.trans hf
  have m2 : ∀ p ∈ e.2.trace, p ∈ y.trace → p = e.2.finish := fun p hp hp' => by
    rcases trace_split y hp' with h | h | h
    · exact absurd hp (Set.disjoint_left.1 d2 h)
    · exact h.trans hs
    · rw [h, hf] at hp
      exact absurd hp (Set.disjoint_left.1 hd (N7_3Fin.finish_mem e.1))
  have ab : e.1.finish = y.rev.start := by rw [start_rev, hf]
  set w := e.1.join y.rev with hw
  have wt : w.trace = e.1.trace ∪ y.trace := by rw [hw, trace_join ab, N10_7Fin.rev_trace]
  have ws : w.Simple := simple_join ab h1 (N14_1.simple_rev hy) fun p hp hp' => by
    rw [N10_7Fin.rev_trace] at hp'
    exact (m1 p hp hp').trans ab
  have wf : w.finish = y.start := by rw [hw, finish_join ab, finish_rev]
  have bc : w.finish = e.2.rev.start := by rw [wf, start_rev, hs]
  have xs : (e.attach y).Simple := by
    show (w.join e.2.rev).Simple
    refine simple_join bc ws (N14_1.simple_rev h2) fun p hp hp' => ?_
    rw [N10_7Fin.rev_trace] at hp'
    rw [wt] at hp
    rw [start_rev]
    rcases hp with hp | hp
    · exact absurd hp' (Set.disjoint_left.1 hd hp)
    · exact m2 p hp' hp
  have xt : (e.attach y).trace = e.1.trace ∪ y.trace ∪ e.2.trace := by
    show (w.join e.2.rev).trace = _
    rw [trace_join bc, wt, N10_7Fin.rev_trace]
  have x0 : (e.attach y).start = e.1.start := by
    show (w.join e.2.rev).start = _
    rw [start_join bc, hw, start_join ab]
  have x1 : (e.attach y).finish = e.2.start := by
    show (w.join e.2.rev).finish = _
    rw [finish_join bc, finish_rev]
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have ne : ∀ {c : Curve}, c.Simple → c.start ≠ c.finish := fun h h' => zero_ne_one (h i0 i1 h')
  obtain ⟨θ, a0, a1, a2, a3⟩ := N1_1J.join_parts ab ⟨1, i1, fun h => ne h1 h.symm⟩ (ne (N14_1.simple_rev hy))
  obtain ⟨σ, b0, b1, b2, b3⟩ := N1_1J.join_parts bc ⟨1, i1, fun h => ne ws h.symm⟩ (ne (N14_1.simple_rev h2))
  change w.part 0 θ = e.1 at a2
  change (e.attach y).part 0 σ = w at b2
  change (e.attach y).part σ 1 = e.2.rev at b3
  have hC : Cut (e.attach y) e (σ * θ) σ := by
    refine ⟨mul_pos b0 a0, by nlinarith, b1, ?_, by rw [b3, N6_5Fin.rev_rev]⟩
    rw [← N1_1.part_part _ ⟨b0.le, b1.le⟩ ⟨a0.le, a1.le⟩, b2, a2]
  refine ⟨xs, x0, x1, xt, _, _, hC, ?_⟩
  refine N15_8Fin.ext_trace (hC.sm xs) hy (by rw [start_part, ← hC.fin2, hs]) ?_
  rw [hC.trM]
  have t1 := hC.tr1
  have t2 := hC.tr2
  have hp1 : (e.attach y).run (σ * θ) ∈ y.trace := by
    rw [← hC.fin1, ← hf]; exact N7_3Fin.finish_mem y
  have hp2 : (e.attach y).run σ ∈ y.trace := by
    rw [← hC.fin2, ← hs]; exact N7_3Fin.start_mem y
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    have uI : u ∈ I := ⟨hC.t0.le.trans hu.1, hu.2.trans b1.le⟩
    have h3 : (e.attach y).run u ∈ (e.attach y).trace := ⟨u, uI, rfl⟩
    rw [xt] at h3
    rcases h3 with (h3 | h3) | h3
    · rw [t1] at h3
      obtain ⟨v, hv, e'⟩ := h3
      have := xs ⟨hv.1, hv.2.trans hC.tI.2⟩ uI e'
      rw [le_antisymm (this ▸ hv.2) hu.1]; exact hp1
    · exact h3
    · rw [t2] at h3
      obtain ⟨v, hv, e'⟩ := h3
      have := xs ⟨b0.le.trans hv.1, hv.2⟩ uI e'
      rw [le_antisymm hu.2 (this ▸ hv.1)]; exact hp2
  · intro hp
    have h3 : p ∈ (e.attach y).trace := by rw [xt]; exact .inl (.inr hp)
    obtain ⟨u, hu, rfl⟩ := h3
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra hn
      rw [not_le] at hn
      have h4 := m1 _ (t1 ▸ ⟨u, ⟨hu.1, hn.le⟩, rfl⟩) hp
      rw [hC.fin1] at h4
      exact hn.ne (xs hu hC.tI h4)
    · by_contra hn
      rw [not_le] at hn
      have h4 := m2 _ (t2 ▸ ⟨u, ⟨hn.le, hu.2⟩, rfl⟩) hp
      rw [hC.fin2] at h4
      exact hn.ne' (xs hu hC.sI h4)

/-- **A path is the attachment of its middle piece.** -/
theorem Cut.attach {x : Curve} {e : StubPair} {τ σ : ℝ} (h : Cut x e τ σ) (hs : x.Simple) :
    e.attach (x.part σ τ) = x := by
  have s1 : e.1.Simple := by rw [← h.e1]; exact N4_5B.simple_part hs le_rfl h.t0 h.tI.2
  have s2 : e.2.Simple := by
    rw [← h.e2]; exact N14_1.simple_rev (N4_5B.simple_part hs h.sI.1 h.s1 le_rfl)
  have key : ∀ {A B : Set ℝ}, A ⊆ I → B ⊆ I → Disjoint A B → Disjoint (x.run '' A) (x.run '' B) :=
    fun hA hB hd => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e'⟩
      exact Set.disjoint_left.1 hd hu (hs (hB hv) (hA hu) e' ▸ hv)
  have i1 : Icc 0 τ ⊆ I := Icc_subset_Icc le_rfl h.tI.2
  have i2 : Icc σ 1 ⊆ I := Icc_subset_Icc h.sI.1 le_rfl
  have i3 : Ioo τ σ ⊆ I := Ioo_subset_Icc_self.trans (Icc_subset_Icc h.t0.le h.s1.le)
  obtain ⟨a1, a2, -, a3, -⟩ := attach_cut s1 s2 (h.sm hs)
    (by rw [h.tr1, h.tr2]; refine key i1 i2 (Set.disjoint_left.2 fun u hu hv => ?_)
        exact absurd (hv.1.trans hu.2) (not_le.2 h.ts))
    (by rw [start_part, h.fin2]) (by rw [finish_part, h.fin1])
    (by rw [h.openM hs, h.tr1]; exact key i3 i1 (Set.disjoint_left.2 fun u hu hv => absurd hv.2 (not_le.2 hu.1)))
    (by rw [h.openM hs, h.tr2]; exact key i3 i2 (Set.disjoint_left.2 fun u hu hv => absurd hv.1 (not_le.2 hu.2)))
  refine N15_8Fin.ext_trace a1 hs (by rw [a2, ← h.e1, start_part]; rfl) ?_
  rw [a3, h.tr1, h.trM, h.tr2, ← image_union, ← image_union, Icc_union_Icc_eq_Icc h.t0.le h.ts.le,
    Icc_union_Icc_eq_Icc h.sI.1 h.s1.le]
  rfl

/-! ### Levels -/

theorem level_ne {h : ℝ} {p : Sph} (hp : p ∈ atLevel h) : p ≠ pt 0 ∧ p ≠ pole :=
  ⟨fun e => hp.2 (.inl e), fun e => hp.1 (.inl e)⟩

/-- The initial part up to the first visit. -/
theorem through_of {c d : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ I) (hs : c.Simple) (h0 : 0 < t)
    (e : c.part 0 t = d) (hf : d.finish ∈ A) (hn : ∀ u ∈ Ico (0 : ℝ) 1, d.run u ∉ A) : c.through A = d := by
  have h1 : c.firstTime A = t := by
    have h2 : c.run t ∈ A := by rw [← e, finish_part] at hf; exact hf
    refine le_antisymm (csInf_le (N2_9.bdd_first c A) (.inr ⟨ht, h2⟩)) (le_csInf ⟨1, .inl rfl⟩ ?_)
    rintro v (rfl | ⟨hv, hvA⟩)
    · exact ht.2
    · by_contra hlt
      rw [not_le] at hlt
      have hds : d.Simple := by rw [← e]; exact N4_5B.simple_part hs le_rfl h0 ht.2
      have h3 : c.run v ∈ d.trace := by
        rw [← e, N15_1.trace_part c le_rfl ht.1 ht.2]; exact ⟨v, ⟨hv.1, hlt.le⟩, rfl⟩
      obtain ⟨u, hu, e'⟩ := h3
      rcases hu.2.eq_or_lt with h4 | h4
      · rw [h4] at e'
        have h5 : c.run t = c.run v := by rw [← e', ← e]; exact (finish_part c 0 t).symm
        exact hlt.ne (hs hv ht h5.symm)
      · exact hn u ⟨hu.1, h4⟩ (e' ▸ hvA)
  unfold Curve.through
  rw [h1, e]

/-- **The two end segments of a path cut it.** -/
theorem cut_of_stubs {x : Curve} {e : StubPair} {n : ℝ} {U : Region} (hs : x.Simple) (h0 : x.start = pt 0)
    (h1 : x.finish = pole) (he : e.inside U n) (hx : takeStubs n x = e) : ∃ τ σ, Cut x e τ σ := by
  obtain ⟨-, -, -, hd, -, -, f1, f2, -⟩ := he
  set τ := x.firstTime (atLevel (-n)) with hτ
  set θ := x.rev.firstTime (atLevel n) with hθ
  have a1 : x.part 0 τ = e.1 := congrArg Prod.fst hx
  have a2 : x.rev.part 0 θ = e.2 := congrArg Prod.snd hx
  have τI : τ ∈ I := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have θI : θ ∈ I := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have b1 : e.1.finish = x.run τ := by rw [← a1, finish_part]
  have b2 : e.2.finish = x.rev.run θ := by rw [← a2, finish_part]
  have t0 : 0 < τ := τI.1.lt_of_ne fun h => (level_ne f1).1 (by rw [b1, ← h]; exact h0)
  have t1 : τ < 1 := τI.2.lt_of_ne fun h => (level_ne f1).2 (by rw [b1, h]; exact h1)
  obtain ⟨σ, σI, e'⟩ : x.rev.run θ ∈ x.trace := by
    rw [← N10_7Fin.rev_trace]; exact ⟨θ, θI, rfl⟩
  have s0 : 0 < σ := σI.1.lt_of_ne fun h => (level_ne f2).1 (by rw [b2, ← e', ← h]; exact h0)
  have s1 : σ < 1 := σI.2.lt_of_ne fun h => (level_ne f2).2 (by rw [b2, ← e', h]; exact h1)
  obtain ⟨θ', θI', c1, -⟩ := N10_7Fin.rev_parts hs s0 s1
  have hθ' : θ' = θ := by
    refine N14_1.simple_rev hs θI' θI ?_
    rw [← e', ← finish_part x.rev 0 θ', c1, finish_rev, start_part]
  rw [hθ', a2] at c1
  refine ⟨τ, σ, t0, ?_, s1, a1, c1.symm⟩
  by_contra hn
  rw [not_lt] at hn
  have m1 : x.run τ ∈ e.1.trace := by rw [← b1]; exact N7_3Fin.finish_mem e.1
  have m2 : x.run τ ∈ e.2.trace := by
    rw [c1, N10_7Fin.rev_trace, N15_1.trace_part x s0.le s1.le le_rfl]
    exact ⟨τ, ⟨hn, t1.le⟩, rfl⟩
  exact Set.disjoint_left.1 hd m1 m2

/-- **The end segments of an attachment.** -/
theorem stubs_of_cut {x : Curve} {e : StubPair} {n : ℝ} {U : Region} (hs : x.Simple) (he : e.inside U n)
    {τ σ : ℝ} (h : Cut x e τ σ) : takeStubs n x = e := by
  obtain ⟨-, -, -, -, -, -, f1, f2, hl, -⟩ := he
  refine Prod.ext ?_ ?_
  · exact through_of h.tI hs h.t0 h.e1 f1 fun u hu hA => hA.2 (hl u hu).1
  · obtain ⟨θ, θI, c1, -⟩ := N10_7Fin.rev_parts hs (h.t0.trans h.ts) h.s1
    rw [h.e2] at c1
    refine through_of θI (N14_1.simple_rev hs) (θI.1.lt_of_ne fun h0 => ?_) c1 f2 fun u hu hA => hA.1 (hl u hu).2
    have h3 : e.2.finish = x.finish := by rw [← c1, finish_part, ← h0]; exact start_rev x
    rw [h.fin2] at h3
    exact h.s1.ne (hs h.sI ⟨zero_le_one, le_rfl⟩ h3)

end IGBlueprint.Lib.N13_1Fin
