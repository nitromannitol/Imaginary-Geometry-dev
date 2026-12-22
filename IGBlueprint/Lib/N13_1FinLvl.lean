import IGBlueprint.Lib.N13_1FinMes

/-!
# Node 13.1: the two stops

`atL f h`: the points of the closed half-plane whose image under `f` is at level `h`. `met_first`, `met_second`: every
middle curve visits these sets, for the frame and for the exchanged slit chart. `inside_of`: the two parts up to the
first visits are a pair of end segments.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N9_3Fin (openTrace_simple trace_split)
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Levels -/

theorem low_high {h : ℝ} {p : Sph} (h1 : low h p) (h2 : high h p) : False := by
  rcases h1 with rfl | ⟨a1, a2⟩ <;> rcases h2 with b | ⟨b1, b2⟩
  · exact absurd b (OnePoint.coe_ne_infty _)
  · exact b1 rfl
  · exact a1 b
  · exact lt_asymm a2 b2

theorem stay {g : ℝ → Sph} {v h : ℝ} (hv : 0 ≤ v) (hg : ContinuousOn g (Icc 0 v))
    (hn : ∀ u ∈ Icc 0 v, g u ∉ atLevel h) :
    (low h (g 0) → low h (g v)) ∧ (high h (g 0) → high h (g v)) := by
  have hc : IsPreconnected (g '' Icc 0 v) := isPreconnected_Icc.image g hg
  have h0 : g 0 ∈ g '' Icc 0 v := ⟨0, ⟨le_rfl, hv⟩, rfl⟩
  have h1 : g v ∈ g '' Icc 0 v := ⟨v, ⟨hv, le_rfl⟩, rfl⟩
  have hs : g '' Icc 0 v ⊆ {z | low h z} ∪ {z | high h z} := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra hh
    simp only [mem_union, mem_ofPred_eq, not_or] at hh
    exact hn u hu ⟨hh.2, hh.1⟩
  have hd : g '' Icc 0 v ∩ ({z | low h z} ∩ {z | high h z}) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z hz => low_high hz.2.1 hz.2.2
  have key := hc {z | low h z} {z | high h z} (N14_1.isOpen_low h) (N14_1.isOpen_high h) hs
  constructor
  · intro h2
    rcases hs h1 with h3 | h3
    · exact h3
    · exact absurd (key ⟨_, h0, h2⟩ ⟨_, h1, h3⟩) (not_nonempty_iff_eq_empty.2 hd)
  · intro h2
    rcases hs h1 with h3 | h3
    · exact absurd (key ⟨_, h1, h3⟩ ⟨_, h0, h2⟩) (not_nonempty_iff_eq_empty.2 hd)
    · exact h3

theorem low_of_level {n : ℝ} (hn : 0 < n) {p : Sph} (hp : p ∈ atLevel (-n)) : low n p := by
  obtain ⟨h0, h1⟩ := level_ne hp
  exact .inr ⟨h1, (not_lt.1 fun h => hp.1 (.inr ⟨h0, h⟩)).trans_lt (by linarith)⟩

/-- The points of the closed half-plane whose image is at a level. -/
def atL (f : SphereMap) (h : ℝ) : Set Sph := closure half ∩ f ⁻¹' atLevel h

theorem atL_shut {f : SphereMap} (hf : Fine f) (h : ℝ) : IsClosed (atL f h) :=
  hf.cont.preimage_isClosed_of_isClosed isClosed_closure (N14_1.isClosed_atLevel h)

theorem cont_comp {f : SphereMap} (hf : Fine f) {c : Curve} (hc : c.trace ⊆ closure half) :
    ContinuousOn (fun u => f (c.run u)) unitInterval :=
  hf.cont.comp (N17_2Window.continuous_run c).continuousOn fun u hu => hc ⟨u, hu, rfl⟩

theorem met_of {f : SphereMap} (hf : Fine f) {h : ℝ}
    (hh : (low h (f (pt 0)) ∧ high h (f pole)) ∨ (high h (f (pt 0)) ∧ low h (f pole))) : Met (atL f h) where
  shut := atL_shut hf h
  off := fun h0 => by
    rcases hh with h1 | h1
    · exact h0.2.2 h1.1
    · exact h0.2.1 h1.1
  hit c hc := by
    by_contra hn
    push Not at hn
    have h1 : ∀ u ∈ Icc (0 : ℝ) 1, f (c.run u) ∉ atLevel h := fun u hu hu' => by
      rcases hu.2.eq_or_lt with h2 | h2
      · rw [h2, show c.run 1 = pole from hc.1.2.1] at hu'
        rcases hh with h1 | h1
        · exact hu'.1 h1.2
        · exact hu'.2 h1.2
      · exact hn u ⟨hu.1, h2⟩ ⟨hc.1.2.2 ⟨u, hu, rfl⟩, hu'⟩
    obtain ⟨h2, h3⟩ := stay zero_le_one (cont_comp hf hc.1.2.2) h1
    simp only [show c.run 0 = pt 0 from hc.1.1, show c.run 1 = pole from hc.1.2.1] at h2 h3
    rcases hh with h4 | h4
    · exact low_high (h2 h4.1) h4.2
    · exact low_high h4.2 (h3 h4.1)

/-- The part up to the first visit. -/
theorem first_at {f : SphereMap} (hf : Fine f) {h : ℝ} (hK : Met (atL f h)) {c : Curve} (hc : Middle c) :
    f (c.through (atL f h)).finish ∈ atLevel h ∧
      (low h (f (pt 0)) → ∀ u ∈ Ico (0 : ℝ) 1, low h (f ((c.through (atL f h)).run u))) ∧
      (high h (f (pt 0)) → ∀ u ∈ Ico (0 : ℝ) 1, high h (f ((c.through (atL f h)).run u))) := by
  obtain ⟨t0, t1, h1, h2, hs⟩ := first_stub hK hc
  set τ := c.firstTime (atL f h) with hτ
  set a := c.through (atL f h) with ha
  have ha' : a = c.part 0 τ := rfl
  have key : ∀ v ∈ Ico (0 : ℝ) 1, f (a.run v) ∉ atLevel h := fun v hv h3 => by
    have h4 : a.run v ∈ a.trace := ⟨v, ⟨hv.1, hv.2.le⟩, rfl⟩
    rw [ha', N15_1.trace_part c le_rfl t0.le t1.le] at h4
    obtain ⟨w, hw, e⟩ := h4
    rcases hw.2.eq_or_lt with h5 | h5
    · have h6 : a.run v = a.run 1 := by
        rw [ha', ← e, h5]; exact (finish_part c 0 τ).symm
      exact hv.2.ne (hs.simple ⟨hv.1, hv.2.le⟩ ⟨zero_le_one, le_rfl⟩ h6)
    · refine h2 w ⟨hw.1, h5⟩ ⟨hc.1.2.2 ⟨w, ⟨hw.1, hw.2.trans t1.le⟩, rfl⟩, ?_⟩
      show f (c.run w) ∈ atLevel h
      rw [e, ← ha']; exact h3
  refine ⟨?_, ?_⟩
  · rw [ha', finish_part]; exact h1.2
  have h3 : ∀ u ∈ Ico (0 : ℝ) 1, (low h (f (pt 0)) → low h (f (a.run u))) ∧
      (high h (f (pt 0)) → high h (f (a.run u))) := fun u hu => by
    have h4 := stay (g := fun u => f (a.run u)) (h := h) hu.1
      ((cont_comp hf hs.trace_shut).mono (Icc_subset_Icc le_rfl hu.2.le))
      fun v hv => key v ⟨hv.1, hv.2.trans_lt hu.2⟩
    simp only [show a.run 0 = pt 0 from hs.start] at h4
    exact h4
  exact ⟨fun h4 u hu => (h3 u hu).1 h4, fun h4 u hu => (h3 u hu).2 h4⟩

/-- The image of a stub. -/
theorem stub_image {f : SphereMap} (hf : Fine f) {c : Curve} (sc : Stub c) :
    (c.map f).Simple ∧ (c.map f).start = f (pt 0) ∧ (c.map f).finish = f c.finish ∧
      (c.map f).trace = f '' c.trace ∧ (c.map f).run '' Ioc 0 1 ⊆ f '' half ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ v ∈ Ico (0 : ℝ) 1, (c.map f).run t = f (c.run v) := by
  obtain ⟨m1, m2, m3⟩ := map_facts sc.trace_shut hf.cont
  rw [sc.start] at m1
  have hck := sc.kor
  have ys : (c.map f).Simple := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact sc.trace_shut hf.cont]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
    have h := hf.sg _ (kor_shut (hck (N17_2Chart.rep_mem_trace c u))) _ (hck (N17_2Chart.rep_mem_trace c v)) huv
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
    exact Subtype.ext (sc.simple u.2 v.2 h)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, (c.map f).run t = f (c.run v) := fun t ht => by
    have h : (c.map f).run t ∈ (c.map f).trace := ⟨t, ht, rfl⟩
    rw [m3] at h
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h
    exact ⟨v, hv, e.symm⟩
  refine ⟨ys, m1, m2, m3, ?_, fun t ht => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨v, hv, e⟩ := key t ⟨ht.1.le, ht.2⟩
    rw [e]
    refine ⟨_, sc.sub ⟨v, ⟨hv.1.lt_of_ne fun h => ht.1.ne ?_, hv.2⟩, rfl⟩, rfl⟩
    refine ys ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ?_
    rw [e, ← h]
    exact m1.trans (congrArg f sc.start.symm)
  · obtain ⟨v, hv, e⟩ := key t ⟨ht.1, ht.2.le⟩
    refine ⟨v, ⟨hv.1, hv.2.lt_of_ne fun h => ht.2.ne ?_⟩, e⟩
    refine ys ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ?_
    rw [e, h]
    exact m2.symm

/-! ### The two stops -/

variable {F h₁ : SphereMap} {a b : Curve} {r₁ : Side → ℝ → ℝ} {n : ℝ}

theorem met_first (hF : Emb F) (h0 : F (pt 0) = pt 0) (n : ℝ) : Met (atL F (-n)) :=
  met_of (Fine.of_emb hF h0) (.inl ⟨by rw [h0]; exact .inl rfl, by rw [hF.inf]; exact .inl rfl⟩)

/-- The first end segment. -/
structure IsA (F : SphereMap) (n : ℝ) (a : Curve) : Prop where
  stub : Stub a
  fin : F a.finish ∈ atLevel (-n)
  low : ∀ u ∈ Ico (0 : ℝ) 1, low (-n) (F (a.run u))

theorem isA_of (hF : Emb F) (h0 : F (pt 0) = pt 0) {X : Curve} (hX : Middle X) : IsA F n (X.through (atL F (-n))) := by
  have hf := Fine.of_emb hF h0
  have hK := met_first hF h0 n
  obtain ⟨h1, h2, -⟩ := first_at hf hK hX
  exact ⟨(first_stub hK hX).2.2.2.2, h1, h2 (by rw [h0]; exact .inl rfl)⟩

/-- The chart after the first end segment, seen from infinity. -/
def Mx (F h₁ : SphereMap) : SphereMap := F ∘ h₁ ∘ exchange

theorem mx_fine (hF : Emb F) (h0 : F (pt 0) = pt 0) (sa : Stub a) (s₁ : Slit a h₁ r₁) : Fine (Mx F h₁) :=
  (Fine.of_emb hF h0).comp ((s₁.fine sa).comp Fine.exch)

theorem mx_zero (hF : Emb F) (s₁ : Slit a h₁ r₁) : Mx F h₁ (pt 0) = pole := by
  show F (h₁ (exchange (pt 0))) = pole
  rw [N7_1C.exchange_zero, s₁.chart.2.2, hF.inf]

theorem mx_pole (s₁ : Slit a h₁ r₁) : Mx F h₁ pole = F a.finish := by
  show F (h₁ (exchange pole)) = _
  rw [N17_2Ends.exchange_pole, s₁.chart.2.1]

theorem met_second (hn : 0 < n) (hF : Emb F) (h0 : F (pt 0) = pt 0) (ha : IsA F n a) (s₁ : Slit a h₁ r₁) :
    Met (atL (Mx F h₁) n) :=
  met_of (mx_fine hF h0 ha.stub s₁) (.inr ⟨by rw [mx_zero hF s₁]; exact .inl rfl,
    by rw [mx_pole s₁]; exact low_of_level hn ha.fin⟩)

/-- The second end segment. -/
structure IsB (F h₁ : SphereMap) (n : ℝ) (b : Curve) : Prop where
  stub : Stub b
  fin : Mx F h₁ b.finish ∈ atLevel n
  high : ∀ u ∈ Ico (0 : ℝ) 1, high n (Mx F h₁ (b.run u))

theorem isB_of (hn : 0 < n) (hF : Emb F) (h0 : F (pt 0) = pt 0) (ha : IsA F n a) (s₁ : Slit a h₁ r₁) {Z : Curve}
    (hZ : Middle Z) : IsB F h₁ n (Z.through (atL (Mx F h₁) n)) := by
  have hf := mx_fine hF h0 ha.stub s₁
  have hK := met_second hn hF h0 ha s₁
  obtain ⟨h1, -, h2⟩ := first_at hf hK hZ
  exact ⟨(first_stub hK hZ).2.2.2.2, h1, h2 (by rw [mx_zero hF s₁]; exact .inl rfl)⟩

/-- **The two parts are a pair of end segments.** -/
theorem inside_of (hn : 0 < n) (hF : Emb F) (h0 : F (pt 0) = pt 0) (ha : IsA F n a) (s₁ : Slit a h₁ r₁)
    (hb : IsB F h₁ n b) : StubPair.inside (a.map F, b.map (Mx F h₁)) (F '' half) n := by
  have hf := Fine.of_emb hF h0
  have hM := mx_fine hF h0 ha.stub s₁
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := stub_image hf ha.stub
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := stub_image hM hb.stub
  have him : Mx F h₁ '' half = F '' half \ (a.map F).trace := by
    unfold Mx
    rw [show F ∘ h₁ ∘ exchange = (F ∘ h₁) ∘ exchange from rfl, image_comp, exch_half]
    exact Two.imA₀ (e := (a.map F, b)) hf ha.stub rfl s₁
  have hpole : pole ∉ (a.map F).trace := by
    rw [p4]
    rintro ⟨q, hq, e⟩
    have h1 : pole = q := hf.sg pole pole_mem q (ha.stub.kor hq) (by rw [hF.inf, e])
    rw [← h1] at hq
    obtain ⟨u, hu, e'⟩ := hq
    exact ha.stub.ne_pole hu e'
  refine ⟨hn, p1, q1, ?_, p2.trans h0, q2.trans (mx_zero hF s₁), by rw [p3]; exact ha.fin,
    by rw [q3]; exact hb.fin, fun t ht => ⟨?_, ?_⟩, p5, q5.trans ?_⟩
  · refine Set.disjoint_right.2 fun p hp hp' => ?_
    obtain ⟨u, hu, e⟩ := hp
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1] at e
      have : p = pole := e.symm.trans (q2.trans (mx_zero hF s₁))
      exact hpole (this ▸ hp')
    · have := q5 ⟨u, ⟨h1, hu.2⟩, e⟩
      rw [him] at this
      exact this.2 hp'
  · obtain ⟨v, hv, e⟩ := p6 t ht
    show low (-n) ((a.map F).run t)
    rw [e]; exact ha.low v hv
  · obtain ⟨v, hv, e⟩ := q6 t ht
    show high n ((b.map (Mx F h₁)).run t)
    rw [e]; exact hb.high v hv
  · rw [him]; exact sdiff_subset

end IGBlueprint.Lib.N13_1Fin
