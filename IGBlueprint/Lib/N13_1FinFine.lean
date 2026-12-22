import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N13_1FinSem
import IGBlueprint.Lib.N13_1FinUniq

/-!
# Node 13.1: charts with single preimages on the half-plane and at the two ends

`Fine f`: `f` is a chart that may glue points of the real line, but no point of the half-plane and neither end
has a second preimage. Such charts compose, a slit chart is one, and curves in the image lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The half-plane with its two ends. -/
def kor : Set Sph := insert (pt 0) (insert pole half)

theorem kor_half : half ⊆ kor := fun _ h => .inr (.inr h)
theorem kor_zero : pt 0 ∈ kor := .inl rfl
theorem kor_pole : pole ∈ kor := .inr (.inl rfl)
theorem kor_shut : kor ⊆ closure half :=
  insert_subset pt_zero_mem (insert_subset pole_mem subset_closure)

theorem pole_half : pole ∉ half := by
  rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

structure Fine (f : SphereMap) : Prop extends Sem f where
  kor : MapsTo f kor kor
  sg : ∀ p ∈ closure half, ∀ q ∈ N13_1Fin.kor, f p = f q → p = q

namespace Fine

variable {f g : SphereMap}

theorem comp (hf : Fine f) (hg : Fine g) : Fine (f ∘ g) where
  cont := hf.cont.comp hg.cont hg.maps
  injh := hf.injh.comp hg.injh hg.up
  up := hf.up.comp hg.up
  diff := by
    refine (hf.diff.comp hg.diff hg.mapsH).congr fun z hz => ?_
    show value (f (g (pt z))) = value (f (pt (localCoord g z)))
    rw [hg.pt_eq hz]
  kor := hf.kor.comp hg.kor
  sg := fun p hp q hq h => hg.sg p hp q hq (hf.sg _ (hg.maps hp) _ (hg.kor hq) h)

theorem congr (hf : Fine f) (h : EqOn g f (closure half)) : Fine g where
  cont := hf.cont.congr h
  injh := fun p hp q hq e => hf.injh hp hq (by rw [← h (subset_closure hp), ← h (subset_closure hq), e])
  up := fun p hp => by rw [h (subset_closure hp)]; exact hf.up hp
  diff := hf.diff.congr fun z hz => by
    show value (g (pt z)) = value (f (pt z))
    rw [h (subset_closure (mem_half.2 hz))]
  kor := fun p hp => by rw [h (kor_shut hp)]; exact hf.kor hp
  sg := fun p hp q hq e => hf.sg p hp q hq (by rw [← h hp, ← h (kor_shut hq), e])

theorem of_emb (hf : Emb f) (h0 : f (pt 0) = pt 0) : Fine f where
  toSem := hf.sem
  kor := by
    rintro p (rfl | rfl | hp)
    · rw [h0]; exact kor_zero
    · rw [hf.inf]; exact kor_pole
    · exact kor_half (hf.up hp)
  sg := fun p hp q hq h => hf.inj hp (kor_shut hq) h

theorem of_aff {a : ℝ} (ha : 0 < a) : Fine (aff a 0) := of_emb (Emb.aff ha 0) (aff_zero a)

theorem exch : Fine exchange where
  cont := N17_2Rev.continuous_exchange.continuousOn
  injh := N7_1C.exchange_injective.injOn
  up := N6_5Fin.sym_exchange.upper
  diff := by
    have h : ∀ z ∈ H, localCoord exchange z = -z⁻¹ := fun z hz => by
      show value (exchange (pt z)) = _
      rw [N6_3.exchange_pt (fun e => by rw [e] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz))]
      rfl
    refine DifferentiableOn.congr ?_ h
    intro z hz
    have hz0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
    exact (differentiableAt_inv hz0).neg.differentiableWithinAt
  kor := by
    rintro p (rfl | rfl | hp)
    · rw [N7_1C.exchange_zero]; exact kor_pole
    · rw [N17_2Ends.exchange_pole]; exact kor_zero
    · exact kor_half (N6_5Fin.sym_exchange.upper hp)
  sg := fun p _ q _ h => N7_1C.exchange_injective h

/-- Such a chart is a chord chart of its image. -/
theorem cht (hf : Fine f) : ChordChart f (f '' half) (f (pt 0)) (f pole) := by
  have ho : IsOpen (f '' half) := by
    have : f '' half = pt '' (localCoord f '' H) := by
      ext p; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨_, ⟨z, hz, rfl⟩, (hf.pt_eq hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨pt z, ⟨z, hz, rfl⟩, hf.pt_eq hz⟩
    rw [this]
    refine OnePoint.isOpenMap_coe _ (N3_2.open_upper_image hf.diff fun z hz w hw h => ?_)
    refine OnePoint.coe_injective (hf.injh (mem_half.2 hz) (mem_half.2 hw) ?_)
    exact (hf.pt_eq hz).trans ((congrArg pt h).trans (hf.pt_eq hw).symm)
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image f (hf.cont.mono subset_closure)⟩,
    ⟨mapsTo_image _ _, hf.injh, surjOn_image _ _⟩, hf.cont.mono subset_closure, fun z hz _ => ?_⟩, hf.cont⟩, rfl, rfl⟩
  exact (hf.diff z (mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (mem_half.1 hz))

/-- **Uniqueness up to a dilation.** -/
theorem unique (hg : Fine g) (hf : ChordChart f (g '' half) (g (pt 0)) (g pole)) :
    ∃ a : ℝ, 0 < a ∧ EqOn f (g ∘ aff a 0) (closure half) := by
  refine chord_unique (fun h => ?_) hf hg.cht (fun p hp h => hg.sg p hp _ kor_zero h)
    (fun p hp h => hg.sg p hp _ kor_pole h)
  obtain ⟨p, hp, e⟩ := h
  exact pole_half (e ▸ hg.up hp)

theorem image_sdiff (hf : Fine f) {T : Set Sph} (hT : T ⊆ closure half) : f '' (half \ T) = f '' half \ f '' T := by
  ext p; constructor
  · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro ⟨t, ht, e⟩
    exact hn (hf.sg t (hT ht) q (kor_half hq) e ▸ ht)
  · rintro ⟨⟨q, hq, rfl⟩, hn⟩
    exact ⟨q, ⟨hq, fun h => hn ⟨q, h, rfl⟩⟩, rfl⟩

/-- A point of the closed half-plane over a point of the image of `kor`. -/
theorem inv_eq (hf : Fine f) {q : Sph} (hq : q ∈ N13_1Fin.kor) : InverseOn f (closure half) (f q) = q := by
  have h := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ f y = f q) ⟨q, kor_shut hq, rfl⟩
  exact hf.sg _ h.1 q hq h.2

/-- **Curves in the image lift.** -/
theorem lift (hf : Fine f) {c : Curve} (hc : c.trace ⊆ f '' N13_1Fin.kor) :
    (c.map (InverseOn f (closure half))).trace ⊆ N13_1Fin.kor ∧ (c.map (InverseOn f (closure half))).map f = c ∧
      f (c.map (InverseOn f (closure half))).start = c.start ∧
      f (c.map (InverseOn f (closure half))).finish = c.finish ∧
      (c.Simple → (c.map (InverseOn f (closure half))).Simple) := by
  set g := InverseOn f (closure half) with hg
  have hT : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have h1 : ∀ p ∈ c.trace, g p ∈ N13_1Fin.kor ∧ f (g p) = p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hc hp
    rw [hg, hf.inv_eq hq]; exact ⟨hq, rfl⟩
  have hgc : ContinuousOn g c.trace := by
    set K' := closure half ∩ f ⁻¹' c.trace with hK'
    have hKc : IsCompact K' :=
      hK.of_isClosed_subset (hf.cont.preimage_isClosed_of_isClosed isClosed_closure hT.isClosed) inter_subset_left
    have hi : InjOn f K' := fun p hp q hq e => by
      obtain ⟨r, hr, e'⟩ := hc hq.2
      rw [← hf.sg q hq.1 r hr e'.symm] at hr
      exact hf.sg p hp.1 q hr e
    have h2 := N14_1.continuousOn_inverseOn hKc (hf.cont.mono inter_subset_left) hi
    have h3 : f '' K' = c.trace := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩; exact hq.2
      · intro hp
        exact ⟨g p, ⟨kor_shut (h1 p hp).1, by rw [mem_preimage, (h1 p hp).2]; exact hp⟩, (h1 p hp).2⟩
    rw [h3] at h2
    refine h2.congr fun p hp => ?_
    have h4 := Classical.epsilon_spec (p := fun y => y ∈ K' ∧ f y = p) (by rw [← h3] at hp; exact hp)
    exact (hf.sg _ h4.1.1 _ (h1 p hp).1 (h4.2.trans (h1 p hp).2.symm)).symm
  have hm := N17_2Chart.map_eq hT Subset.rfl hgc
  have hrep := fun u : unitInterval => N17_2Chart.rep_mem_trace c u
  have htr : (c.map g).trace ⊆ N13_1Fin.kor := by
    rw [hm, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact (h1 _ (hrep u)).1
  have hmap : (c.map g).map f = c := by
    rw [N17_2Chart.map_map hT hK Subset.rfl hgc (fun p hp => kor_shut (h1 p hp).1) hf.cont]
    refine (N17_2Chart.map_congr (g := id) Subset.rfl fun p hp => (h1 p hp).2).trans (N1_1.map_id c)
  obtain ⟨m1, m2, -⟩ := map_facts (htr.trans kor_shut) hf.cont
  rw [hmap] at m1 m2
  refine ⟨htr, hmap, m1.symm, m2.symm, fun hs => ?_⟩
  rw [hm]
  refine N4_5B.simple_ofRaw fun u v e => ?_
  have e' : g (c.rep u) = g (c.rep v) := e
  have e2 := congrArg f e'
  rw [(h1 _ (hrep u)).2, (h1 _ (hrep v)).2, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at e2
  exact Subtype.ext (hs u.2 v.2 e2)

/-- Lifting inverts the map. -/
theorem lift_map (hf : Fine f) {c : Curve} (hc : c.trace ⊆ N13_1Fin.kor) :
    (c.map f).map (InverseOn f (closure half)) = c := by
  have h1 : (c.map f).trace ⊆ f '' N13_1Fin.kor := by
    rw [(map_facts (hc.trans kor_shut) hf.cont).2.2]; exact image_mono hc
  obtain ⟨h2, h3, -⟩ := hf.lift h1
  set d := (c.map f).map (InverseOn f (closure half))
  have h5 : Tendsto (fun _ : ℕ => d) atTop (𝓝 c) := by
    refine lift_lim (f := fun _ => f) (g := f) (N8_1Fin.CC.const hf.cont) (fun _ => hf.cont) hf.cont
      (fun _ => h2.trans kor_shut) (hc.trans kor_shut) (fun p hp q hq e => hf.sg q hq p (hc hp) e) ?_
    rw [h3]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h5

end Fine

theorem trace_sub_kor {c : Curve} (hs : c.start ∈ kor) (h : c.run '' Ioc 0 1 ⊆ half) : c.trace ⊆ kor := by
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact hs
  · exact kor_half (h ⟨u, ⟨h0, hu.2⟩, rfl⟩)

theorem Stub.kor {a : Curve} (ha : Stub a) : a.trace ⊆ N13_1Fin.kor :=
  trace_sub_kor (by rw [ha.start]; exact kor_zero) ha.sub

theorem middle_kor {c : Curve} (hc : Middle c) : c.trace ⊆ kor := by
  intro p hp
  rcases trace_split _ hp with h | h | h
  · exact kor_half (hc.2.2 h)
  · rw [h, hc.1.1]; exact kor_zero
  · rw [h, hc.1.2.1]; exact kor_pole

theorem Slit.fine {a : Curve} (ha : Stub a) {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) : Fine h where
  toSem := hs.sem
  kor := by
    rintro p (rfl | rfl | hp)
    · rw [hs.chart.2.1]; exact kor_half ha.finish_mem
    · rw [hs.chart.2.2]; exact kor_pole
    · exact kor_half (hs.sem.up hp)
  sg := by
    intro p hp q hq e
    rcases hq with rfl | rfl | hq
    · exact hs.tip p hp (e.trans hs.chart.2.1)
    · exact hs.pol p hp (e.trans hs.chart.2.2)
    · have h1 := hs.chart.1.1.2.2.1.mapsTo hq
      rw [← e] at h1
      rcases shut_cases hp with rfl | h2 | rfl | ⟨s, x, hx, rfl⟩
      · rw [hs.chart.2.2] at h1; exact absurd h1.1 pole_half
      · exact hs.sem.injh h2 hq e
      · rw [hs.chart.2.1] at h1
        exact absurd (N7_3Fin.finish_mem a) h1.2
      · exfalso
        rcases lt_or_ge x (r s 0) with h2 | h2
        · obtain ⟨u, hu, e'⟩ := hs.bank s x hx h2
          exact h1.2 (e' ▸ ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩)
        · obtain ⟨m, hm, rfl⟩ := hs.all s x h2
          rw [hs.val s m hm] at h1
          have := mem_half.1 h1.1
          simp at this

/-- **A stub in the image lifts to a stub.** -/
theorem Fine.lift_stub {f : SphereMap} (hf : Fine f) {c : Curve} (hs : c.Simple) (h0 : c.start = f (pt 0))
    (h : c.run '' Ioc 0 1 ⊆ f '' half) : ∃ a, Stub a ∧ a.map f = c := by
  have hc : c.trace ⊆ f '' N13_1Fin.kor := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact ⟨_, kor_zero, h0.symm⟩
    · exact image_mono kor_half (h ⟨u, ⟨h1, hu.2⟩, rfl⟩)
  obtain ⟨h1, h2, h3, -, h5⟩ := hf.lift hc
  set a := c.map (InverseOn f (closure half))
  have h6 : a.start = pt 0 := hf.sg _ (kor_shut (h1 (N7_3Fin.start_mem a))) _ kor_zero (h3.trans h0)
  refine ⟨a, ⟨h5 hs, h6, ?_⟩, h2⟩
  rintro _ ⟨u, hu, rfl⟩
  have hp : a.run u ∈ a.trace := ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
  have hq : f (a.run u) ∈ c.trace := by
    rw [← h2, (map_facts (h1.trans kor_shut) hf.cont).2.2]; exact ⟨_, hp, rfl⟩
  obtain ⟨v, hv, e⟩ := hq
  have hv0 : 0 < v := hv.1.lt_of_ne fun h0' => by
    rw [← h0'] at e
    have e2 := hf.sg _ (kor_shut (h1 hp)) _ kor_zero (e.symm.trans h0)
    have e3 := h5 hs ⟨hu.1.le, hu.2⟩ ⟨le_rfl, zero_le_one⟩ (e2.trans h6.symm)
    exact hu.1.ne' e3
  obtain ⟨q, hq, e'⟩ := h ⟨v, ⟨hv0, hv.2⟩, rfl⟩
  rw [hf.sg _ (kor_shut (h1 hp)) q (kor_half hq) (e.symm.trans e'.symm)]
  exact hq

/-- **A chord in the image lifts to a middle curve.** -/
theorem Fine.lift_mid {f : SphereMap} (hf : Fine f) {c : Curve} (hs : c.Simple) (h0 : c.start = f (pt 0))
    (h1 : c.finish = f pole) (h : c.openTrace ⊆ f '' half) :
    Middle (c.map (InverseOn f (closure half))) ∧ (c.map (InverseOn f (closure half))).map f = c := by
  have hc : c.trace ⊆ f '' N13_1Fin.kor := by
    intro p hp
    rcases trace_split _ hp with h2 | h2 | h2
    · exact image_mono kor_half (h h2)
    · rw [h2, h0]; exact ⟨_, kor_zero, rfl⟩
    · rw [h2, h1]; exact ⟨_, kor_pole, rfl⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ := hf.lift hc
  set a := c.map (InverseOn f (closure half))
  have h6 : a.start = pt 0 := hf.sg _ (kor_shut (m1 (N7_3Fin.start_mem a))) _ kor_zero (m3.trans h0)
  have h7 : a.finish = pole := hf.sg _ (kor_shut (m1 (N7_3Fin.finish_mem a))) _ kor_pole (m4.trans h1)
  refine ⟨⟨⟨h6, h7, m1.trans kor_shut⟩, m5 hs, ?_⟩, m2⟩
  rw [openTrace_simple (m5 hs)]
  rintro p ⟨hp, hn⟩
  rcases m1 hp with h8 | h8 | h8
  · exact absurd (.inl (h8.trans h6.symm)) hn
  · exact absurd (.inr (h8.trans h7.symm)) hn
  · exact h8

end IGBlueprint.Lib.N13_1Fin
