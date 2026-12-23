import IGBlueprint.Lib.N13_1FinEnds

/-!
# Node 13.1: admitted paths in the two charts

`exists_two`: a pair of end segments inside the region of a channel has the data `Two`. `Adm`: the two pieces
of an admitted path, read in the charts, are middle curves `c₁` and `c₂`. `adm_of`: every middle curve is the
second piece of an admitted path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)

local notation "I" => unitInterval

theorem exch_half : exchange '' half = half := by
  refine subset_antisymm (image_subset_iff.2 Fine.exch.up) fun p hp => ?_
  exact ⟨exchange p, Fine.exch.up hp, exch_exch p⟩

namespace Two

variable {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}

theorem imA₀ (hF : Fine F) (sa : Stub a) (ea : a.map F = e.1) (s₁ : Slit a h₁ r₁) :
    (F ∘ h₁) '' half = F '' half \ e.1.trace := by
  rw [image_comp, s₁.chart.1.1.2.2.1.image_eq, hF.image_sdiff sa.trace_shut, ← ea,
    (map_facts sa.trace_shut hF.cont).2.2]

theorem imB₀ (hF : Fine F) (sa : Stub a) (ea : a.map F = e.1) (s₁ : Slit a h₁ r₁) (sb : Stub b)
    (eb : b.map (F ∘ h₁ ∘ exchange) = e.2) (s₂ : Slit b h₂ r₂) :
    (F ∘ h₁ ∘ exchange ∘ h₂) '' half = F '' half \ (e.1.trace ∪ e.2.trace) := by
  have hM : Fine (F ∘ h₁ ∘ exchange) := hF.comp ((s₁.fine sa).comp Fine.exch)
  rw [show F ∘ h₁ ∘ exchange ∘ h₂ = (F ∘ h₁ ∘ exchange) ∘ h₂ from rfl, image_comp,
    s₂.chart.1.1.2.2.1.image_eq, hM.image_sdiff sb.trace_shut, ← (map_facts sb.trace_shut hM.cont).2.2, eb,
    show F ∘ h₁ ∘ exchange = (F ∘ h₁) ∘ exchange from rfl, image_comp, exch_half, imA₀ hF sa ea s₁, sdiff_sdiff]

theorem imA (h : Two F e A B a b h₁ h₂ r₁ r₂) : A '' half = F '' half \ e.1.trace := by
  rw [← imA₀ h.fF h.sa h.ea h.s₁]
  exact image_congr fun p hp => h.hA (subset_closure hp)

theorem imB (h : Two F e A B a b h₁ h₂ r₁ r₂) : B '' half = F '' half \ (e.1.trace ∪ e.2.trace) := by
  rw [← imB₀ h.fF h.sa h.ea h.s₁ h.sb h.eb h.s₂]
  exact image_congr fun p hp => h.hB (subset_closure hp)

theorem A0 (h : Two F e A B a b h₁ h₂ r₁ r₂) : A (pt 0) = e.1.finish := by
  rw [h.hA pt_zero_mem, Function.comp_apply, h.s₁.chart.2.1, ← h.ea, (map_facts h.sa.trace_shut h.fF.cont).2.1]
theorem A1 (h : Two F e A B a b h₁ h₂ r₁ r₂) : A pole = pole := by
  rw [h.hA pole_mem, Function.comp_apply, h.s₁.chart.2.2, h.emb.inf]
theorem B0 (h : Two F e A B a b h₁ h₂ r₁ r₂) : B (pt 0) = e.2.finish := by
  rw [h.hB pt_zero_mem, ← h.eb, (map_facts h.sb.trace_shut h.fM.cont).2.1]
  show F (h₁ (exchange (h₂ (pt 0)))) = F (h₁ (exchange b.finish))
  rw [h.s₂.chart.2.1]
theorem B1 (h : Two F e A B a b h₁ h₂ r₁ r₂) : B pole = e.1.finish := by
  rw [h.hB pole_mem]
  show F (h₁ (exchange (h₂ pole))) = _
  rw [h.s₂.chart.2.2, N17_2Ends.exchange_pole, h.s₁.chart.2.1, ← h.ea, (map_facts h.sa.trace_shut h.fF.cont).2.1]

end Two

/-- **The charts of a pair of end segments.** -/
theorem exists_two {G : Channel} (hG : G.good) {e : StubPair} {n : ℝ} (he : e.inside G.region n) :
    ∃ a b h₁ h₂ r₁ r₂, Two (fr G) e (G.chartA e) (G.chartB e) a b h₁ h₂ r₁ r₂ := by
  obtain ⟨hE, h0, him⟩ := fr_spec hG
  set F := fr G with hFd
  have hF : Fine F := Fine.of_emb hE h0
  obtain ⟨-, i1, i2, i3, i4, i5, -, -, -, i6, i7⟩ := he
  rw [← him] at i6 i7
  obtain ⟨a, sa, ea⟩ := hF.lift_stub i1 (i4.trans h0.symm) i6
  obtain ⟨h₁', r₁', s₁'⟩ := exists_slit sa
  have fA := hF.comp (s₁'.fine sa)
  have hA0 : (F ∘ h₁') (pt 0) = e.1.finish := by
    rw [Function.comp_apply, s₁'.chart.2.1, ← ea, (map_facts sa.trace_shut hF.cont).2.1]
  have hA1 : (F ∘ h₁') pole = pole := by rw [Function.comp_apply, s₁'.chart.2.2, hE.inf]
  have cA := fA.cht
  rw [Two.imA₀ hF sa ea s₁', hA0, hA1, him] at cA
  have cA' : ChordChart (G.chartA e) (G.region \ e.1.trace) e.1.finish pole :=
    Classical.epsilon_spec (p := fun f => ChordChart f (G.region \ e.1.trace) e.1.finish pole) ⟨_, cA⟩
  obtain ⟨α, hα, eA⟩ := fA.unique (f := G.chartA e) (by rw [Two.imA₀ hF sa ea s₁', hA0, hA1, him]; exact cA')
  have s₁ := s₁'.scale hα
  set h₁ := h₁' ∘ aff α 0
  have fM : Fine (F ∘ h₁ ∘ exchange) := hF.comp ((s₁.fine sa).comp Fine.exch)
  obtain ⟨b, sb, eb⟩ := fM.lift_stub i2 (i5.trans (by
      show pole = F (h₁ (exchange (pt 0)))
      rw [N7_1C.exchange_zero, s₁.chart.2.2, hE.inf])) (by
    rw [show F ∘ h₁ ∘ exchange = (F ∘ h₁) ∘ exchange from rfl, image_comp, exch_half, Two.imA₀ hF sa ea s₁]
    exact subset_sdiff.2 ⟨i7, i3.symm.mono_left (image_mono Ioc_subset_Icc_self)⟩)
  obtain ⟨h₂', r₂', s₂'⟩ := exists_slit sb
  have fB : Fine (F ∘ h₁ ∘ exchange ∘ h₂') := fM.comp (s₂'.fine sb)
  have hB0 : (F ∘ h₁ ∘ exchange ∘ h₂') (pt 0) = e.2.finish := by
    rw [← eb, (map_facts sb.trace_shut fM.cont).2.1]
    show F (h₁ (exchange (h₂' (pt 0)))) = F (h₁ (exchange b.finish))
    rw [s₂'.chart.2.1]
  have hB1 : (F ∘ h₁ ∘ exchange ∘ h₂') pole = e.1.finish := by
    show F (h₁ (exchange (h₂' pole))) = _
    rw [s₂'.chart.2.2, N17_2Ends.exchange_pole, s₁.chart.2.1, ← ea, (map_facts sa.trace_shut hF.cont).2.1]
  have cB := fB.cht
  rw [Two.imB₀ hF sa ea s₁ sb eb s₂', hB0, hB1, him] at cB
  have cB' : ChordChart (G.chartB e) (G.region \ (e.1.trace ∪ e.2.trace)) e.2.finish e.1.finish :=
    Classical.epsilon_spec (p := fun f => ChordChart f (G.region \ (e.1.trace ∪ e.2.trace)) e.2.finish e.1.finish)
      ⟨_, cB⟩
  obtain ⟨β, hβ, eB⟩ := fB.unique (f := G.chartB e)
    (by rw [Two.imB₀ hF sa ea s₁ sb eb s₂', hB0, hB1, him]; exact cB')
  exact ⟨a, b, h₁, h₂' ∘ aff β 0, _, _, hE, h0, sa, sb, ea, eb, s₁, s₂'.scale hβ, eA, eB⟩

/-- The two pieces of an admitted path. -/
structure Adm (G : Channel) (e : StubPair) (x : Curve) (c₁ c₂ : Curve) (τ σ : ℝ) : Prop where
  simple : x.Simple
  cut : Cut x e τ σ
  m₁ : Middle c₁
  m₂ : Middle c₂
  p₁ : c₁.map (G.chartA e) = x.part τ 1
  p₂ : c₂.map (G.chartB e) = x.part σ τ
  q₁ : G.fromA e x = c₁
  q₂ : G.betweenStubs e x = c₂

/-- **An admitted path has two pieces.** -/
theorem adm {G : Channel} {e : StubPair} {n : ℝ} {x : Curve} (h : G.admitted e n x) :
    ∃ τ σ, Adm G e x (G.fromA e x) (G.betweenStubs e x) τ σ := by
  obtain ⟨hG, he, hx, hxG, hs⟩ := h
  obtain ⟨a, b, h₁, h₂, r₁, r₂, hT⟩ := exists_two hG he
  obtain ⟨τ, σ, hc⟩ := cut_of_stubs hx.2.1 hx.1.1 hx.1.2.1 he hs
  have hxs := hx.2.1
  have him := (fr_spec hG).img
  have hop : ∀ u ∈ Ioo (0 : ℝ) 1, x.run u ∈ G.region := fun u hu => hxG ⟨u, hu, rfl⟩
  have i1 := hc.t0
  have i2 := hc.ts
  have i3 := hc.s1
  have hd : ∀ {A B : Set ℝ}, A ⊆ I → B ⊆ I → (∀ u ∈ A, u ∉ B) → ∀ u ∈ A, x.run u ∉ x.run '' B := by
    rintro A B hA hB h u hu ⟨v, hv, e'⟩
    exact h u hu (hxs (hB hv) (hA hu) e' ▸ hv)
  have j1 : Icc 0 τ ⊆ I := Icc_subset_Icc le_rfl hc.tI.2
  have j2 : Icc σ 1 ⊆ I := Icc_subset_Icc hc.sI.1 le_rfl
  obtain ⟨m1, m2⟩ := hT.fA.lift_mid (c := x.part τ 1) (N4_5B.simple_part hxs i1.le (i2.trans i3) le_rfl)
    (by rw [start_part, hT.A0, hc.fin1]) (by rw [finish_part, hT.A1]; exact hx.1.2.1) (by
      rw [Cut.open_part hxs i1.le (i2.trans i3) le_rfl, hT.imA, him, hc.tr1]
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hop u ⟨i1.trans hu.1, hu.2⟩, hd (Ioo_subset_Icc_self.trans (Icc_subset_Icc i1.le le_rfl)) j1
        (fun u hu hv => absurd hv.2 (not_le.2 hu.1)) u hu⟩)
  obtain ⟨n1, n2⟩ := hT.fB.lift_mid (c := x.part σ τ) (hc.sm hxs)
    (by rw [start_part, hT.B0, hc.fin2]) (by rw [finish_part, hT.B1, hc.fin1]) (by
      rw [hc.openM hxs, hT.imB, him, hc.tr1, hc.tr2]
      rintro _ ⟨u, hu, rfl⟩
      have j3 : Ioo τ σ ⊆ I := Ioo_subset_Icc_self.trans (Icc_subset_Icc i1.le i3.le)
      refine ⟨hop u ⟨i1.trans hu.1, hu.2.trans i3⟩, ?_⟩
      rintro (h | h)
      · exact hd j3 j1 (fun u hu hv => absurd hv.2 (not_le.2 hu.1)) u hu h
      · exact hd j3 j2 (fun u hu hv => absurd hv.1 (not_le.2 hu.2)) u hu h)
  have e1 : G.fromA e x = (x.part τ 1).map (InverseOn (G.chartA e) (closure half)) := by
    unfold Channel.fromA; rw [hc.after hxs]
  have e2 : G.betweenStubs e x = (x.part σ τ).map (InverseOn (G.chartB e) (closure half)) := by
    unfold Channel.betweenStubs; rw [hc.between hxs]
  rw [e1, e2]
  exact ⟨τ, σ, hxs, hc, m1, n1, m2, n2, e1, e2⟩

/-- **Every middle curve is the middle piece of an admitted path.** -/
theorem adm_of {G : Channel} (hG : G.good) {e : StubPair} {n : ℝ} (he : e.inside G.region n) {c : Curve}
    (hc : Middle c) : G.admitted e n (e.attach (c.map (G.chartB e))) ∧
      G.betweenStubs e (e.attach (c.map (G.chartB e))) = c := by
  obtain ⟨a, b, h₁, h₂, r₁, r₂, hT⟩ := exists_two hG he
  have him := (fr_spec hG).img
  have hUp : G.region ⊆ half := by rw [← him]; exact image_subset_iff.2 (fr_spec hG).emb.up
  set B := G.chartB e
  have hf := hT.fB
  obtain ⟨m1, m2, m3⟩ := map_facts (hc.1.2.2) hf.cont
  rw [hc.1.1, hT.B0] at m1
  rw [hc.1.2.1, hT.B1] at m2
  have hck := middle_kor hc
  have hinj : InjOn B kor := fun p hp q hq e' => hf.sg p (kor_shut hp) q hq e'
  have ys : (c.map B).Simple := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact hc.1.2.2 hf.cont]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
    have h := hinj (hck (N17_2Chart.rep_mem_trace c u)) (hck (N17_2Chart.rep_mem_trace c v)) huv
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
    exact Subtype.ext (hc.2.1 u.2 v.2 h)
  have yo : (c.map B).openTrace ⊆ B '' half := by
    rw [openTrace_simple ys, m1, m2, m3, ← hT.B0, ← hT.B1]
    rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
    rcases hck hp with rfl | rfl | h
    · exact absurd (.inl rfl) hn
    · exact absurd (.inr rfl) hn
    · exact ⟨p, h, rfl⟩
  have hdis : ∀ p ∈ (c.map B).openTrace, p ∈ G.region ∧ p ∉ e.1.trace ∧ p ∉ e.2.trace := fun p hp => by
    have h := yo hp
    rw [hT.imB, him] at h
    exact ⟨h.1, fun h' => h.2 (.inl h'), fun h' => h.2 (.inr h')⟩
  have he' := he
  obtain ⟨-, i1, i2, i3, i4, i5, i8, i9, -, i6, i7⟩ := he'
  obtain ⟨x1, x2, x3, x4, τ, σ, hC, hy⟩ := attach_cut (e := e) i1 i2 ys i3 m1 m2
    (Set.disjoint_left.2 fun p hp => (hdis p hp).2.1) (Set.disjoint_left.2 fun p hp => (hdis p hp).2.2)
  set x := e.attach (c.map B)
  rw [i4] at x2
  rw [i5] at x3
  have xo : x.openTrace ⊆ G.region := by
    rw [openTrace_simple x1, x2, x3, x4]
    have key : ∀ {d : Curve}, d.run '' Ioc 0 1 ⊆ G.region → ∀ p ∈ d.trace, p = d.start ∨ p ∈ G.region := by
      rintro d hd _ ⟨u, hu, rfl⟩
      rcases hu.1.eq_or_lt with h | h
      · left; rw [← h]; rfl
      · exact .inr (hd ⟨u, ⟨h, hu.2⟩, rfl⟩)
    rintro p ⟨(hp | hp) | hp, hn⟩
    · rcases key i6 p hp with h | h
      · exact absurd (.inl (h.trans i4)) hn
      · exact h
    · rcases trace_split _ hp with h | h | h
      · exact (hdis p h).1
      · rw [h, m1]; exact i7 ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
      · rw [h, m2]; exact i6 ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
    · rcases key i7 p hp with h | h
      · exact absurd (.inr (h.trans i5)) hn
      · exact h
  have xM : Middle x := by
    refine ⟨⟨x2, x3, ?_⟩, x1, xo.trans hUp⟩
    intro p hp
    rcases trace_split _ hp with h | h | h
    · exact subset_closure (hUp (xo h))
    · rw [h, x2]; exact pt_zero_mem
    · rw [h, x3]; exact pole_mem
  refine ⟨⟨hG, he, xM, xo, stubs_of_cut x1 he hC⟩, ?_⟩
  unfold Channel.betweenStubs
  rw [hC.between x1, hy]
  exact hf.lift_map hck

end IGBlueprint.Lib.N13_1Fin
