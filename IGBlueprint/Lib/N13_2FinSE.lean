import IGBlueprint.Lib.N13_2FinSD

/-!
# Node 13.2: a path after a stub

`Ev l N`: the curves that begin by following the list `l`, up to a point of `N`. `connect`: a connector from the tip
of a stub to a curve and the rest of this curve is an arc in the slit half-plane. `chart_ev`: positivity of `Ev`
read through a chart. `ev_cons`, `ev_prepend`: a stub followed by such a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N8_2Fin (join_assoc' map_join')

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Curves in the plane -/

/-- The curve of a planar path. -/
def cv (g : ℝ → ℂ) (hg : Continuous g) : Curve :=
  Curve.ofRaw ⟨fun t => pt (g t), OnePoint.continuous_coe.comp (hg.comp continuous_subtype_val)⟩

variable {g : ℝ → ℂ} (hg : Continuous g)

theorem cv_start : (cv g hg).start = pt (g 0) := N4_3Rep.start_ofRaw _

theorem cv_finish : (cv g hg).finish = pt (g 1) := N4_3Rep.finish_ofRaw _

theorem cv_trace : (cv g hg).trace = pt '' (g '' Icc 0 1) := by
  rw [cv, N19_2.trace_ofRaw]
  ext p; constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, u.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

theorem cv_simple (h : InjOn g (Icc 0 1)) : (cv g hg).Simple :=
  N4_5B.simple_ofRaw fun u v e => Subtype.ext (h u.2 v.2 (pt_injective e))

/-! ### Curves that begin by following a list -/

/-- The curves that begin by following the list, up to a point of `N`. -/
def Ev (l : List (Set Sph)) (N : Set Sph) : Set Curve :=
  {X | ∃ c d : Curve, c.finish = d.start ∧ X = c.join d ∧ Trk l c ∧ c.finish ∈ N}

theorem ev_one {X : Curve} (hX : X.Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {V N : Set Sph} (h1 : X.run t ∈ N)
    (h2 : X.run '' Icc 0 t ⊆ V) : X ∈ Ev [V] N := by
  obtain ⟨e1, e2⟩ := split_simple hX le_rfl ht.1 ht.2
  rw [N1_1.part_zero_one] at e2
  refine ⟨_, _, e1, e2, ⟨ne_of_simple hX le_rfl ht.1 ht.2.le, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
  · rwa [N15_1.trace_part X le_rfl ht.1.le ht.2.le]
  · rwa [N31_6.finish_part]

/-- The image of the beginning in a chart. -/
theorem ev_map {f : SphereMap} (hf : Fine f) {l : List (Set Sph)} (ho : ∀ V ∈ l, IsOpen V) {N : Set Sph}
    (hN : IsOpen N) {C : Curve} (hC : C.trace ⊆ kor) (h : C ∈ Ev (l.map (pull f)) (pull f N)) :
    ∃ c d : Curve, c.finish = d.start ∧ C.map f = c.join d ∧ Trk l c ∧ c.finish ∈ N ∧ c.start = f C.start ∧
      c.trace ⊆ f '' kor := by
  obtain ⟨c, d, hcd, rfl, hc, hcN⟩ := h
  rw [trace_join hcd] at hC
  have h1 := subset_union_left.trans hC
  have h2 := subset_union_right.trans hC
  obtain ⟨m1, m2, m3⟩ := map_facts (h1.trans kor_shut) hf.cont
  refine ⟨c.map f, d.map f, ?_, map_join' hcd (h1.trans kor_shut) (h2.trans kor_shut) hf.cont, hc.push hf ho h1, ?_,
    ?_, ?_⟩
  · rw [m2, hcd, (map_facts (h2.trans kor_shut) hf.cont).1]
  · rw [m2]; exact ((pull_spec hf.cont hN).2 _ (kor_shut (h1 (finish_mem c)))).1 hcN
  · rw [m1, start_join hcd]
  · rw [m3]; exact image_mono h1

/-- The paths whose image begins by following the list. -/
def Beg (f : SphereMap) (l : List (Set Sph)) (N : Set Sph) (C : Curve) : Prop :=
  Middle C ∧ ∃ c d : Curve, c.finish = d.start ∧ C.map f = c.join d ∧ Trk l c ∧ c.finish ∈ N ∧ c.start = f (pt 0) ∧
    c.trace ⊆ f '' kor

/-- **Positivity through a chart.** -/
theorem chart_ev {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {f : SphereMap}
    (hf : Fine f) {l : List (Set Sph)} (ho : ∀ V ∈ l, IsOpen V)
    (hR : ∀ a, Stub a → Trk (l.map (pull f)) a → ∀ N, IsOpen N → a.finish ∈ N →
      chordal k (S.word σ) (Ev (l.map (pull f)) N) ≠ 0)
    {d : Curve} (hd : d.Simple) (h0 : d.start = f (pt 0)) (h1 : d.run '' Ioc 0 1 ⊆ f '' half) (hl : Trk l d)
    {N : Set Sph} (hN : IsOpen N) (hdN : d.finish ∈ N) : chordal k (S.word σ) {C | Beg f l N C} ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := hf.lift_stub hd h0 h1
  have m2 := (map_facts (ha.kor.trans kor_shut) hf.cont).2.1
  have hNs := pull_spec hf.cont hN
  have h2 := hR a ha (hl.lift hf ho ha.kor) (pull f N) hNs.1
    ((hNs.2 _ (kor_shut (ha.kor (finish_mem a)))).2 (by rw [← m2]; exact hdN))
  refine fun h3 => h2 (measure_mono_null (t := {C | Beg f l N C} ∪ {C | ¬ Middle C}) (fun C hC => ?_)
    (measure_union_null h3 (ae_iff.1 (ae_mid hk hσ))))
  by_cases hm : Middle C
  · refine Or.inl ⟨hm, ?_⟩
    have h4 := ev_map hf ho hN (middle_kor hm) hC
    rwa [hm.1.1] at h4
  · exact Or.inr hm

/-! ### After a stub -/

section Stb

variable {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r)
include sb hs

theorem zero_off : pt 0 ∉ h '' kor := by
  have hf := hs.fine sb
  rintro ⟨p, hp, e⟩
  rcases hp with rfl | rfl | hp
  · rw [hs.chart.2.1] at e
    exact Stub.zero_nmem (e ▸ sb.finish_mem)
  · rw [hs.chart.2.2] at e
    exact OnePoint.coe_ne_infty _ e.symm
  · exact Stub.zero_nmem (e ▸ hf.up hp)

/-- A stub in the first set, then a path that follows the list. -/
theorem ev_cons {V N : Set Sph} {l : List (Set Sph)} (hbV : b.trace ⊆ V) {C : Curve} (hC : Beg h l N C) :
    zz b h C ∈ Ev (V :: l) N := by
  obtain ⟨-, c, d, hcd, e, hc, hcN, hc0, hck⟩ := hC
  have hbc : b.finish = c.start := by rw [hc0, hs.chart.2.1]
  refine ⟨b.join c, d, by rw [finish_join hbc]; exact hcd, ?_, hc.cons hbc ?_ hbV ?_, by rwa [finish_join hbc]⟩
  · rw [join_assoc' hbc hcd, ← e]; rfl
  · intro e'
    exact Stub.zero_nmem (by rw [← sb.start, e']; exact sb.finish_mem)
  · rw [sb.start]
    exact fun e' => zero_off sb hs (e' ▸ hck (finish_mem c))

/-- A stub in the first set of the list, then a path that follows the list. -/
theorem ev_prepend {V N : Set Sph} {l : List (Set Sph)} (hbV : b.trace ⊆ V) {C : Curve} (hC : Beg h (V :: l) N C) :
    zz b h C ∈ Ev (V :: l) N := by
  obtain ⟨-, c, d, hcd, e, hc, hcN, hc0, hck⟩ := hC
  have hbc : b.finish = c.start := by rw [hc0, hs.chart.2.1]
  refine ⟨b.join c, d, by rw [finish_join hbc]; exact hcd, ?_, hc.prepend hbV hbc ?_, by rwa [finish_join hbc]⟩
  · rw [join_assoc' hbc hcd, ← e]; rfl
  · rw [sb.start]
    exact fun e' => zero_off sb hs (hck e')

omit sb in
/-- **A connector and the rest of a curve.** -/
theorem connect {a : Curve} (ha : a.Simple) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) {e : Curve} (he : e.Simple)
    (h0 : e.start = b.finish) (h1 : e.finish = a.run u) (h2 : ∀ p ∈ e.trace, p ∈ (a.part u 1).trace → p = a.run u)
    (h3 : ∀ p ∈ e.trace, p ≠ b.finish → p ∈ half ∧ p ∉ b.trace)
    (h4 : ∀ p ∈ (a.part u 1).trace, p ∈ half ∧ p ∉ b.trace) :
    e.finish = (a.part u 1).start ∧ (e.join (a.part u 1)).Simple ∧ (e.join (a.part u 1)).start = h (pt 0) ∧
      (e.join (a.part u 1)).run '' Ioc 0 1 ⊆ h '' half := by
  have hj : e.finish = (a.part u 1).start := by rw [N31_6.start_part, h1]
  have hS := simple_join hj he (N4_5B.simple_part ha hu hu1 le_rfl) fun p hp hp' => by
    rw [N31_6.start_part]; exact h2 p hp hp'
  have h5 : (e.join (a.part u 1)).start = h (pt 0) := by rw [start_join hj, h0, hs.chart.2.1]
  refine ⟨hj, hS, h5, ?_⟩
  rw [hs.chart.1.1.2.2.1.image_eq]
  rintro _ ⟨v, hv, rfl⟩
  have hn : (e.join (a.part u 1)).run v ≠ b.finish := fun e' => by
    have h6 : (e.join (a.part u 1)).run v = (e.join (a.part u 1)).run 0 := by
      rw [e', ← hs.chart.2.1]; exact h5.symm
    exact hv.1.ne' (hS ⟨hv.1.le, hv.2⟩ ⟨le_rfl, zero_le_one⟩ h6)
  have h7 : (e.join (a.part u 1)).run v ∈ (e.join (a.part u 1)).trace := ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
  rw [trace_join hj] at h7
  rcases h7 with h7 | h7
  · exact h3 _ h7 hn
  · exact h4 _ h7

end Stb

/-- The complement of a neighborhood of `0`, together with a closed set. -/
theorem met_of {O D Q : Set Sph} (hO : IsOpen O) (h0 : pt 0 ∈ O) (hQ : IsOpen Q) (hQp : pole ∈ Q) (hd : Disjoint Q O)
    (hD : IsClosed D) (h0D : pt 0 ∉ D) : Met (Oᶜ ∪ D) where
  shut := hO.isClosed_compl.union hD
  off := by
    rintro (h | h)
    · exact h h0
    · exact h0D h
  hit := fun c hc => by
    have h1 : Tendsto c.run (𝓝[<] 1) (𝓝 pole) := by
      have := (N17_2Window.continuous_run c).tendsto 1
      rw [show c.run 1 = pole from hc.1.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨u, hu, hu'⟩ := ((h1.eventually (hQ.mem_nhds hQp)).and
      (Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos))).exists
    exact ⟨u, hu', Or.inl fun h => Set.disjoint_left.1 hd hu h⟩

/-- The part of a stub is a stub. -/
theorem stub_part {a : Curve} (ha : Stub a) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : Stub (a.part 0 t) where
  simple := N4_5B.simple_part ha.simple le_rfl h0 h1
  start := by rw [N31_6.start_part]; exact ha.start
  sub := by
    have hs := N4_5B.simple_part ha.simple le_rfl h0 h1
    rintro _ ⟨u, hu, rfl⟩
    have h2 : (a.part 0 t).run u ∈ (a.part 0 t).trace := ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
    rw [N15_1.trace_part a le_rfl h0.le h1] at h2
    obtain ⟨v, hv, e⟩ := h2
    rw [← e]
    refine ha.sub ⟨v, ⟨hv.1.lt_of_ne fun e' => ?_, hv.2.trans h1⟩, rfl⟩
    rw [← e'] at e
    have h3 : (a.part 0 t).run 0 = (a.part 0 t).run u := by rw [← e]; exact N31_6.start_part a 0 t
    exact hu.1.ne (hs ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩ h3)

end IGBlueprint.Lib.N13_2Fin
