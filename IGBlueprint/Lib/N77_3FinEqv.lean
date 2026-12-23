import IGBlueprint.Lib.N77_3FinNul
import IGBlueprint.Lib.N77_3FinMul

/-!
# Node 77.3: the equivalence of the two laws of the third clause

`null_iff`: the law of the stopped chord of `w` in the chart of the ribbon and the law of the stopped chord of `v` in the chart of the
larger disk have the same null events. Almost every path of the event is contained in one of countably many tubes, and in a tube
the comparison is `multi`, with the word pulled back into the tube.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb closed_cases realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N6_4Fin (trace_map_on cpt_half)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ f : SphereMap} {G U I : Region} {B : Ribbon} {w v : Word} {q : ℝ}

/-- The tubes which miss the bad points. -/
def Tb (φ : SphereMap) (w v : Word) (l l' : List (ℚ × ℚ × ℚ)) : Prop := ∃ K a b, TK (tub l l') (Zs φ w v)ᶜ K a b

/-- The part of the closed half-plane in the tube. -/
def St (l l' : List (ℚ × ℚ × ℚ)) : Set Sph := (tub l l').1 '' OffS (tub l l').2

theorem rgn_St {l l' : List (ℚ × ℚ × ℚ)} (T : Tb φ w v l l') : IsCompact (tub l l').2 := by
  obtain ⟨K, a, b, T⟩ := T
  obtain ⟨n, hn⟩ := T.rg
  obtain ⟨m, hm⟩ := T.lf
  exact hn.compact' hm

namespace Hold

/-- The stopped path of the first chord is in a tube. -/
theorem tube_w (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) {c : Curve} (hd : Disjoint U B.outer)
    (hW : Way B.chart U c) (hh : Hop B (frontier B.outer) B.chart c) (ha : ∀ x ∈ Bd B φ w v, realPt x ∉ c.trace) :
    ∃ l l', Tb φ w v l l' ∧ c.trace ⊆ St l l' := by
  obtain ⟨hJ, h0⟩ := H.J_compact he hF
  have h1 : c.trace ⊆ half ∪ Flk B := fun x hx =>
    (hold_self H.val he).cover_pre hd hW hh ⟨hW.sub hx, hx⟩
  obtain ⟨l, l', a, b, T⟩ := tube_exists hJ h0 (isCompact_Icc.image (N17_2Window.continuous_run c)) hW.sub fun x hx hxK => by
    rcases h1 hxK with h | h
    · exact realPt_not_half x h
    · exact ha x ⟨h, hx⟩ hxK
  exact ⟨l, l', ⟨_, a, b, T⟩, T.cov⟩

/-- **The comparison in one tube.** -/
theorem tube_null (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hq : ordinary q) (hw : w.ready) (hv : v.ready)
    {V₁ V₂ : Set Sph} (hV₁ : IsClosed V₁) (hV₂ : IsClosed V₂) (h₁ : pt 0 ∉ V₁) (h₂ : pt 0 ∉ V₂)
    (hV : closure half ∩ φ ⁻¹' V₂ = V₁) {l l' : List (ℚ × ℚ × ℚ)} (T : Tb φ w v l l') {M₁ M₂ : Set Curve}
    (hM₁ : MeasurableSet M₁) (hM₂ : MeasurableSet M₂) (hs₁ : ∀ Y ∈ M₁, Y.trace ⊆ St l l') (hs₂ : ∀ Y ∈ M₂, Y.trace ⊆ φ '' St l l')
    (hm : ∀ c : Curve, c.trace ⊆ St l l' → (c ∈ M₁ ↔ c.map φ ∈ M₂)) :
    (∀ᵐ X ∂chordal q w, X.through V₁ ∉ M₁) ↔ ∀ᵐ Y ∂chordal q v, Y.through V₂ ∉ M₂ := by
  obtain ⟨K, a, b, T⟩ := T
  obtain ⟨u, m1, m2⟩ := H.tube_words he hF hw hv T
  obtain ⟨n, hn⟩ := T.rg
  obtain ⟨m, hn'⟩ := T.lf
  have R1 := multi hq hn hn' m1
  have R2 := multi hq hn hn' m2
  rw [← R1 V₁ hV₁ h₁ M₁ hM₁ hs₁, ← R2 V₂ hV₂ h₂ M₂ hM₂ fun Y hY => by rw [image_comp]; exact hs₂ Y hY]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hq.1 m1.hw.1] with X hX
  have hE := T.emb
  have hZ : (X.map (tub l l').1).trace ⊆ (tub l l').1 '' closure half := by
    rw [trace_map_on cpt_half hX hE.cont]; exact image_mono hX
  have hZ' : (X.map (tub l l').1).trace ⊆ closure half := hZ.trans hE.maps.image_subset
  have e1 : X.map (φ ∘ (tub l l').1) = (X.map (tub l l').1).map φ :=
    (N17_2Chart.map_map cpt_half cpt_half hX hE.cont hE.maps H.sem.cont).symm
  rw [e1, through_pre H.sem.cont hV₂ hZ', hV]
  set c := (X.map (tub l l').1).through V₁ with hc
  have hcs : c.trace ⊆ (tub l l').1 '' closure half := (thr_sub _ _).trans hZ
  have hcc : c.trace ⊆ closure half := (thr_sub _ _).trans hZ'
  rw [not_iff_not]
  constructor
  · intro h; exact (hm c (hs₁ c h)).1 h
  · intro h
    refine (hm c fun p hp => ?_).2 h
    have h3 : φ p ∈ φ '' St l l' := hs₂ _ h (by rw [trace_map_on cpt_half hcc H.sem.cont]; exact ⟨p, hp, rfl⟩)
    obtain ⟨_, ⟨z', hz', rfl⟩, e⟩ := h3
    obtain ⟨z, hz, rfl⟩ := hcs hp
    have : z' = z := m2.emb.inj hz'.1 hz e
    rw [← this]; exact ⟨z', hz', rfl⟩

/-- **The two laws have the same null events.** -/
theorem null_iff (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hq : ordinary q) (hw : w.ready) (hv : v.ready)
    (hU : IsClosed U) (hd : Disjoint U G) (h0 : B.entry ∉ U) (hI : MeasurableSet I) {N : Set Curve} (hN : MeasurableSet N) :
    Ribbon.stopped B U I B.chart q w N = 0 ↔ Ribbon.stopped B U I f q v N = 0 := by
  have H' := hold_self H.val he
  have hd' : Disjoint U B.outer := hd.mono_right H.sub
  rw [H'.stop_null he hU hd' h0 hI hq hw hN, H.stop_null he hU hd h0 hI hq hv hN]
  have hN' : MeasurableSet (N ∩ EvC B U I) := hN.inter (meas_ev he.1 hU hI (flanks_closed H.val))
  set E := N ∩ EvC B U I with hEd
  obtain ⟨m₁, hm₁, e₁⟩ := N7_4Fin.exists_mmap H'.ext.2
  obtain ⟨m₂, hm₂, e₂⟩ := N7_4Fin.exists_mmap H.ext.2
  set V₁ := closure half ∩ B.chart ⁻¹' U with hV₁
  set V₂ := closure half ∩ f ⁻¹' U with hV₂
  have hV : closure half ∩ φ ⁻¹' V₂ = V₁ := by
    ext y
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, by rw [mem_preimage, ← H.fac y h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, H.sem.maps h1, by rw [mem_preimage, H.fac y h1]; exact h2⟩
  set M₁ : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ) → Set Curve := fun l l' => {Z | Z.trace ⊆ St l l'} ∩ m₁ ⁻¹' E with hM₁
  set M₂ : List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ) → Set Curve := fun l l' => {Z | Z.trace ⊆ φ '' St l l'} ∩ m₂ ⁻¹' E with hM₂
  have hSt : ∀ {l l'}, Tb φ w v l l' → St l l' ⊆ closure half := fun ⟨K, a, b, T⟩ => by
    rintro _ ⟨z, hz, rfl⟩; exact T.emb.maps hz.1
  have hmap : MapsTo φ (closure half) (closure half) := H.sem.maps
  have hle : EvC B U I ⊆ EvE B U I (frontier B.outer) := fun A hA =>
    ⟨hA.1, hA.2.1.trans (union_subset_union_right _ fun x hx => by
      rw [H.val.1.1.1.2.1.1.frontier_eq]; exact ⟨closure_mono H.val.2.1 hx.1, hx.2⟩), hA.2.2⟩
  -- the first chord
  have A : (∀ᵐ X ∂chordal q w, (X.map B.chart).through U ∉ E) ↔
      ∀ l l', Tb φ w v l l' → ∀ᵐ X ∂chordal q w, X.through V₁ ∉ M₁ l l' := by
    constructor
    · intro h l l' T
      filter_upwards [h, N3_2.ae_trace hq.1 hw.1] with X h1 h2 h3
      have h4 : (X.through V₁).trace ⊆ closure half := (thr_sub _ _).trans h2
      refine h1 ?_
      rw [through_pre H'.ext.2 hU h2, ← e₁ _ h4]; exact h3.2
    · intro h
      have h' : ∀ᵐ X ∂chordal q w, ∀ l l', Tb φ w v l l' → X.through V₁ ∉ M₁ l l' := by
        refine ae_all_iff.2 fun l => ae_all_iff.2 fun l' => ?_
        by_cases T : Tb φ w v l l'
        · filter_upwards [h l l' T] with X hX _ using hX
        · exact .of_forall fun X h => absurd h T
      filter_upwards [h', H'.ae_ev (I := I) hU hd' h0 hq hw, H.avoid_w he hF hq hw hv, N3_2.ae_trace hq.1 hw.1]
        with X h1 h2 h3 h4 h5
      obtain ⟨hW, hh, -⟩ := h2.2 (hle h5.2)
      obtain ⟨l, l', T, h6⟩ := H.tube_w he hF hd' hW hh fun x hx hx' => h3 x hx (thr_sub _ _ hx')
      refine h1 l l' T ⟨h6, ?_⟩
      rw [mem_preimage, e₁ _ hW.sub, ← h2.1]; exact h5
  -- the second chord
  have A' : (∀ᵐ Y ∂chordal q v, (Y.map f).through U ∉ E) ↔
      ∀ l l', Tb φ w v l l' → ∀ᵐ Y ∂chordal q v, Y.through V₂ ∉ M₂ l l' := by
    constructor
    · intro h l l' T
      filter_upwards [h, N3_2.ae_trace hq.1 hv.1] with X h1 h2 h3
      have h4 : (X.through V₂).trace ⊆ closure half := (thr_sub _ _).trans h2
      refine h1 ?_
      rw [through_pre H.ext.2 hU h2, ← e₂ _ h4]; exact h3.2
    · intro h
      have h' : ∀ᵐ X ∂chordal q v, ∀ l l', Tb φ w v l l' → X.through V₂ ∉ M₂ l l' := by
        refine ae_all_iff.2 fun l => ae_all_iff.2 fun l' => ?_
        by_cases T : Tb φ w v l l'
        · filter_upwards [h l l' T] with X hX _ using hX
        · exact .of_forall fun X h => absurd h T
      filter_upwards [h', H.ae_ev (I := I) hU hd h0 hq hv, H.avoid_v he hF hq hw hv, N3_2.ae_trace hq.1 hv.1]
        with X h1 h2 h3 h4 h5
      obtain ⟨hW, hh, -⟩ := h2.2 (hle h5.2)
      obtain ⟨l, l', K, a, b, T, h6⟩ := H.tube_of he hF hd hW hh fun x hx hx' => h3 x hx (thr_sub _ _ hx')
      refine h1 l l' ⟨K, a, b, T⟩ ⟨h6, ?_⟩
      rw [mem_preimage, e₂ _ hW.sub, ← h2.1]; exact h5
  rw [A, A']
  refine forall_congr' fun l => forall_congr' fun l' => forall_congr' fun T => ?_
  have hG := rgn_St T
  have hT := T
  obtain ⟨K, a, b, T'⟩ := T
  have hmeas : MeasurableSet {Z : Curve | Z.trace ⊆ φ '' St l l'} := by
    have := meas_offS (H.tube_emb (by rw [compl_compl]; exact fun x hx => Zs_QQ hx) T').1 hG
    rwa [image_comp] at this
  refine H.tube_null he hF hq hw hv (pre_closed H'.ext.2 hU) (pre_closed H.ext.2 hU) (fun h => h0 ?_) (fun h => h0 ?_) hV hT
    ((meas_offS T'.emb hG).inter (hm₁ hN')) (hmeas.inter (hm₂ hN')) (fun Y hY => hY.1) (fun Y hY => hY.1) fun c hc => ?_
  · have := h.2; rwa [mem_preimage, H.val.1.2.1] at this
  · have := h.2; rwa [mem_preimage, H.f0] at this
  · have h1 := hc.trans (hSt hT)
    have h2 : (c.map φ).trace = φ '' c.trace := trace_map_on cpt_half h1 H.sem.cont
    have h3 : (c.map φ).trace ⊆ closure half := by rw [h2]; rintro _ ⟨z, hz, rfl⟩; exact hmap (h1 hz)
    have h4 : (c.map φ).map f = c.map B.chart := by
      rw [N17_2Chart.map_map cpt_half cpt_half h1 H.sem.cont hmap H.ext.2]
      exact N17_2Chart.map_congr h1 fun z hz => H.fac z hz
    constructor
    · rintro ⟨-, h5⟩
      refine ⟨by show (c.map φ).trace ⊆ _; rw [h2]; exact image_mono hc, ?_⟩
      rw [mem_preimage, e₂ _ h3, h4, ← e₁ _ h1]; exact h5
    · rintro ⟨-, h5⟩
      refine ⟨hc, ?_⟩
      rw [mem_preimage, e₂ _ h3, h4, ← e₁ _ h1] at h5; exact h5

end Hold

end IGBlueprint.Lib.N77_3Fin.Sup
