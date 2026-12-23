import IGBlueprint.Lib.N11_4RdpMch
import IGBlueprint.Lib.N11_4RdpDefs
import IGBlueprint.Lib.N11_4RdjNear

/-!
# Node 11.4, `DepPart`: flanks which match have the same key, and chords which agree near the end agree in the window

`nearArc_match`: two half chords which match near the bottom have the same piece in the key of the junction.
`zoom_agrees`: agreement of chords is carried by a change of the height. `nearby_sub`: the window of a comparison lies near the bottom.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin

local notation "I" => unitInterval

/-- Two curves which match in `Z`, and which stay in `Z` until they reach the closed set `V`: the same path up to there. -/
theorem through_match {δ : SphereMap} (δc : Continuous δ) {Z V : Set Sph} (hV : IsClosed V) {c c' : Curve} (hm : OrderedMatch Z c c')
    (hc : ∃ t ∈ I, δ (c.run t) ∈ V) (hc' : ∃ t ∈ I, δ (c'.run t) ∈ V)
    (hz : ∀ t ∈ I, (∀ s ∈ I, s < t → δ (c.run s) ∉ V) → c.run t ∈ Z)
    (hz' : ∀ t ∈ I, (∀ s ∈ I, s < t → δ (c'.run s) ∉ V) → c'.run t ∈ Z) :
    (c.map δ).through V = (c'.map δ).through V := by
  have hF : ∀ a : Curve, ContinuousOn (fun u => δ (a.run u)) I := fun a => δc.comp_continuousOn (N11_3Fin.run_cont a)
  have key : ∀ a : Curve, (∃ t ∈ I, δ (a.run t) ∈ V) → ∃ x ∈ I, (∀ y ∈ I, y < x → δ (a.run y) ∉ V) ∧ δ (a.run x) ∈ V ∧
      (a.map δ).through V = seg (fun u => δ (a.run u)) 0 x := by
    intro a ⟨t, ht, h⟩
    obtain ⟨x, hx, h1, h2, h3⟩ := seg_through (hF a) I0 I1 hV
    simp only [sub_zero, one_mul, zero_add] at h1 h2 h3
    refine ⟨x, hx, h1, ?_, ?_⟩
    · rcases hx.2.lt_or_eq with h4 | h4
      · exact h2 h4
      · have h5 : t = x := by
          by_contra hn
          exact h1 t ht (lt_of_le_of_ne (h4 ▸ ht.2) hn) h
        exact h5 ▸ h
    · rw [← h3, seg_all]
      rfl
  obtain ⟨x, hx, off, atx, e⟩ := key c hc
  obtain ⟨x', hx', off', atx', e'⟩ := key c' hc'
  obtain ⟨u, hu⟩ := hm
  set φ : ℝ → ℝ := fun t => (u (projIcc 0 1 zero_le_one t) : ℝ) with hφ
  have φv : ∀ t (ht : t ∈ I), φ t = u ⟨t, ht⟩ := fun t ht => by simp only [hφ, projIcc_of_mem _ ht]
  have hu' : ∀ t (ht : t ∈ I), c.run t ∈ Z ∨ c'.run (φ t) ∈ Z → c.run t = c'.run (φ t) := by
    intro t ht h
    have h1 := hu ⟨t, ht⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, ← φv t ht] at h1
    exact h1 h
  have low : ∀ t ∈ Icc 0 x, c.run t = c'.run (φ t) := fun t ht => by
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hx.2⟩
    exact hu' t htI (Or.inl (hz t htI fun s hs h => off s hs (h.trans_le ht.2)))
  have φI : ∀ t, φ t ∈ I := fun t => (u _).2
  have mono : MonotoneOn φ I := fun s hs t ht hst => by
    rw [φv s hs, φv t ht]; exact Subtype.coe_le_coe.2 (u.monotone (Subtype.mk_le_mk.2 hst))
  have cont : ContinuousOn φ I := (continuous_subtype_val.comp (u.continuous.comp continuous_projIcc)).continuousOn
  have ex : φ x = x' := by
    refine le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)
    · set s := u.symm ⟨x', hx'⟩ with hs
      have h6 : φ s = x' := by rw [φv s s.2]; show ((u s : I) : ℝ) = x'; rw [hs, OrderIso.apply_symm_apply]
      have h2 : (s : ℝ) < x := by
        by_contra hn
        have := mono hx s.2 (not_lt.1 hn)
        rw [h6] at this
        exact absurd h1 (not_lt.2 this)
      have h5 := low s ⟨s.2.1, h2.le⟩
      rw [h6] at h5
      exact off s s.2 h2 (by rw [h5]; exact atx')
    · exact off' _ (φI x) h1 (by rw [← low x ⟨hx.1, le_rfl⟩]; exact atx)
  have p0 : φ 0 = 0 := by
    rw [φv 0 I0]
    have : u (⊥ : I) = ⊥ := u.map_bot
    exact congrArg Subtype.val this
  rw [e, e', ← ex]
  exact N11_4Rdj.seg_clock (hF c') mono cont p0 hx (φI x) fun t ht => by
    show δ (c.run t) = δ (c'.run (φ t))
    rw [low t ht]

/-! ### The key -/

theorem isOpen_low (h : ℝ) : IsOpen {z | low h z} := by
  have := N10_9Fin.isOpen_near .bottom (-h)
  have e : End.bottom.near (-h) = {z | low h z} := by
    ext z
    show low (-(-h)) z ↔ low h z
    rw [neg_neg]
  rwa [e] at this

theorem isOpen_high (h : ℝ) : IsOpen {z | high h z} := by
  have := N10_9Fin.isOpen_near .top h
  have e : End.top.near h = {z | high h z} := by
    ext z
    exact IGBlueprint.Lib.N11_4.near_top
  rwa [e] at this

/-- Two half chords which match near the bottom to a depth beyond `20 L` have the same piece in the key. -/
theorem nearArc_match {J : Junction} (hb : J.e = .bottom) {h r : ℝ} (hr : r < h - 20 * J.L) {c c' : Curve} (hc : halfChord c)
    (hc' : halfChord c') (hm : OrderedMatch (End.bottom.near r) c c') : J.nearArc h c = J.nearArc h c' := by
  set ℓ : ℝ := 20 * J.L with hℓ
  set δ : SphereMap := dilation (Real.exp (-(End.bottom.sign * h))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have eV : extendedLevel J.e (-(20 * J.L)) = atLevel ℓ := by
    rw [hb]
    show atLevel ((-1 : ℝ) * (-(20 * J.L))) = _
    congr 1
    ring
  have hf : ∀ a : Curve, J.nearArc h a = (a.map δ).through (atLevel ℓ) := fun a => by
    unfold Junction.nearArc
    rw [eV, hb]
    rfl
  have start0 : ∀ a : Curve, halfChord a → δ (a.run 0) = pt 0 := fun a ha => by
    rw [show a.run 0 = pt 0 from ha.1]
    show pt (_ * 0) = pt 0
    rw [mul_zero]
  have fin1 : ∀ a : Curve, halfChord a → δ (a.run 1) = pole := fun a ha => by
    rw [show a.run 1 = pole from ha.2.1]
    rfl
  -- before the circle the curve is low
  have lowb : ∀ a : Curve, halfChord a → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ atLevel ℓ) → ¬ high ℓ (δ (a.run t)) := by
    intro a ha t ht hs hh
    have hP : IsPreconnected ((fun s => δ (a.run s)) '' Icc 0 t) :=
      isPreconnected_Icc.image _ ((δc.comp_continuousOn (N11_3Fin.run_cont a)).mono (Icc_subset_Icc_right ht.2))
    have hcov : (fun s => δ (a.run s)) '' Icc 0 t ⊆ {z | low ℓ z} ∪ {z | high ℓ z} := by
      rintro _ ⟨s, hs', rfl⟩
      rcases hs'.2.lt_or_eq with h1 | rfl
      · by_contra hn
        exact hs s ⟨hs'.1, hs'.2.trans ht.2⟩ h1 ⟨fun k => hn (Or.inr k), fun k => hn (Or.inl k)⟩
      · exact Or.inr hh
    obtain ⟨z, -, h1, h2⟩ := hP _ _ (isOpen_low ℓ) (isOpen_high ℓ) hcov
      ⟨_, mem_image_of_mem _ ⟨le_rfl, ht.1⟩, Or.inl (start0 a ha)⟩ ⟨_, mem_image_of_mem _ ⟨ht.1, le_rfl⟩, hh⟩
    exact N10_8Fin.high_not_low h2 h1
  have inZ : ∀ a : Curve, halfChord a → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ atLevel ℓ) → a.run t ∈ End.bottom.near r := by
    intro a ha t ht hs
    have h1 := N10_8Fin.not_high_low (ℓ' := h - r) (by linarith) (lowb a ha t ht hs)
    have h2 : δ (a.run t) ∈ End.bottom.near (r - h) := by
      show low (-(r - h)) _
      rwa [neg_sub]
    have h3 := (zoom_mem_near .bottom h (r - h) _).1 h2
    rwa [add_sub_cancel] at h3
  have hits : ∀ a : Curve, halfChord a → ∃ t ∈ I, δ (a.run t) ∈ atLevel ℓ := by
    intro a ha
    by_contra hn
    push Not at hn
    refine lowb a ha 1 I1 (fun s hs _ => hn s hs) ?_
    rw [fin1 a ha]
    exact Or.inl rfl
  rw [hf, hf]
  exact through_match δc (circle_closed ℓ) hm (hits c hc) (hits c' hc') (inZ c hc) (inZ c' hc')

/-! ### Agreement in the window -/

theorem inverse_zoom {δ : SphereMap} (hδ : Function.Injective δ) (f : SphereMap) (U : Region) (z : Sph) :
    InverseOn (δ ∘ f) U (δ z) = InverseOn f U z := by
  unfold InverseOn
  congr 1
  funext x
  exact propext ⟨fun h => ⟨h.1, hδ h.2⟩, fun h => ⟨h.1, congrArg δ h.2⟩⟩

theorem matches_zoom {a b : ChordData} {u : Sph} (e : End) (h : ℝ) (H : a.matchesAt b u) :
    (zoomData e h a).matchesAt (zoomData e h b) u := by
  obtain ⟨v, hv, h1, h2, h3⟩ := H
  refine ⟨v, hv, congrArg (dilation _) h1, h2, ?_⟩
  have e1 : InverseOn (zoomData e h b).f half ∘ (zoomData e h a).f = InverseOn b.f half ∘ a.f :=
    funext fun z => inverse_zoom (N6_5.dilation_inj (Real.exp_pos _).ne') b.f half (a.f z)
  rw [e1]
  exact h3

theorem zoom_agrees {a b : ChordData} {e : End} {h r r' : ℝ} (hr : h + r' = r) (H : a.agrees b (e.near r)) :
    (zoomData e h a).agrees (zoomData e h b) (e.near r') := by
  obtain ⟨h1, h2, h3⟩ := H
  have hz : ∀ z, dilation (Real.exp (-(e.sign * h))) z ∈ e.near r' ↔ z ∈ e.near r := fun z => by rw [zoom_mem_near, hr]
  have hreg : ∀ d : ChordData, (zoomData e h d).region ∩ e.near r' = dilation (Real.exp (-(e.sign * h))) '' (d.region ∩ e.near r) := by
    intro d
    ext q
    constructor
    · rintro ⟨⟨z, hz1, rfl⟩, hq⟩
      exact ⟨d.f z, ⟨mem_image_of_mem _ hz1, (hz _).1 hq⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, hz1, rfl⟩, hq⟩, rfl⟩
      exact ⟨⟨z, hz1, rfl⟩, (hz _).2 hq⟩
  exact ⟨by rw [hreg, hreg, h1], fun u hu hu' => matches_zoom e h (h2 u hu ((hz _).1 hu')),
    fun u hu hu' => matches_zoom e h (h3 u hu ((hz _).1 hu'))⟩

/-- The window of a comparison with gates at levels within `H`. -/
theorem nearby_sub {n : ℕ} {P : Partition n} {H R : ℝ} (hP : ∀ i, |level (P.place i rCenter)| ≤ H) {r : ℝ} (hr : r < -(H + R)) :
    P.nearby R ⊆ End.bottom.near r := by
  intro z hz
  obtain ⟨i, hi, -⟩ := mem_iUnion.1 hz
  show low (-r) z
  exact N10_8Fin.not_high_low (by linarith [(abs_le.1 (hP i)).2]) hi

end IGBlueprint.Lib.N11_4Rdp
