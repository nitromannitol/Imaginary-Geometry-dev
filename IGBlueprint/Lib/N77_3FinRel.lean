import IGBlueprint.Lib.N77_3FinPas
import IGBlueprint.Lib.N77_3FinBare
import IGBlueprint.Lib.N77_3FinFirstSid

/-!
# Node 77.3: stopped chords of two words, compared through a map

`Rel k h S w v`: on the paths in the set `S`, the chord of `w` read through `h` and the chord of `v` have, up to their
first visits of each closed set, the same null events. `rel_incl`: this holds for an inclusion with one missing interval,
if the partial sums agree off this interval. `Rel.comp`, `Rel.flip`: compositions and reflections.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {F h q g : SphereMap} {a b k : ℝ} {w v u : Word} {S S₁ S₂ V : Set Sph}

/-- On the paths in `S`, the chord of `w` read through `h` and the chord of `v`, stopped at their first visits of a closed
set, have the same null events. -/
def Rel (k : ℝ) (h : SphereMap) (S : Set Sph) (w v : Word) : Prop :=
  ∀ V : Set Sph, IsClosed V → pt 0 ∉ V → ∀ M : Set Curve, MeasurableSet M → (∀ Y ∈ M, Y.trace ⊆ S) →
    ((∀ᵐ X ∂chordal k w, (X.map h).through V ∉ M) ↔ ∀ᵐ Y ∂chordal k v, Y.through V ∉ M)

theorem Rel.mono (H : Rel k h S w v) (hS : S₁ ⊆ S) : Rel k h S₁ w v := fun V hV h0 M hM hs =>
  H V hV h0 M hM fun Y hY => (hs Y hY).trans hS

theorem thr_sub (c : Curve) (T : Set Sph) : (c.through T).trace ⊆ c.trace := by
  rw [N6_3Fin.trace_through]
  exact image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem c T).2)

/-- The closed set read before the map. -/
theorem pre_closed (hq : ContinuousOn q (closure half)) (hV : IsClosed V) : IsClosed (closure half ∩ q ⁻¹' V) :=
  hq.preimage_isClosed_of_isClosed isClosed_closure hV

/-- The stopped image is the image of the stopped path. -/
theorem through_pre (hq : ContinuousOn q (closure half)) (hV : IsClosed V) {Z : Curve} (hZ : Z.trace ⊆ closure half) :
    (Z.map q).through V = (Z.through (closure half ∩ q ⁻¹' V)).map q :=
  through_map hq hZ (pre_closed hq hV) hV (E := closure half) (fun _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    ((thr_sub _ _).trans hZ)

theorem Rel.comp (hq : ContinuousOn q (closure half))
    (hqi : InjOn q (closure half)) (q0 : q (pt 0) = pt 0) (hg : ContinuousOn g (closure half))
    (hgm : MapsTo g (closure half) (closure half)) (hk : 0 < k) (hw : w.ordered) (hu : u.ordered) (R1 : Rel k g S₁ w u)
    (R2 : Rel k q S₂ u v) (hS₁ : S₁ ⊆ closure half) (hm : MeasurableSet {Z : Curve | Z.trace ⊆ S₁}) (hS2 : S ⊆ S₂)
    (hS : S ⊆ q '' S₁) : Rel k (q ∘ g) S w v := by
  intro V hV h0 M hM hMS
  obtain ⟨m, hmm, hmq⟩ := N7_4Fin.exists_mmap hq
  rw [← R2 V hV h0 M hM fun Y hY => (hMS Y hY).trans hS2]
  have hV' := pre_closed hq hV
  have h0' : pt 0 ∉ closure half ∩ q ⁻¹' V := fun h => h0 (by have := h.2; rwa [mem_preimage, q0] at this)
  have hZ : ∀ {Z : Curve} {T : Set Sph}, Z.trace ⊆ closure half → (Z.through T).trace ⊆ closure half := fun h =>
    (thr_sub _ _).trans h
  have key : ∀ Z : Curve, Z.trace ⊆ closure half →
      (Z.through (closure half ∩ q ⁻¹' V) ∈ {Z : Curve | Z.trace ⊆ S₁} ∩ m ⁻¹' M ↔ (Z.map q).through V ∈ M) := by
    intro Z h
    rw [through_pre hq hV h]
    constructor
    · rintro ⟨-, h2⟩
      rw [mem_preimage, hmq _ (hZ h)] at h2; exact h2
    · intro h2
      refine ⟨fun z hz => ?_, by rw [mem_preimage, hmq _ (hZ h)]; exact h2⟩
      have h3 : q z ∈ q '' S₁ := hS (hMS _ h2 (by
        rw [trace_map_on cpt_half (hZ h) hq]; exact ⟨z, hz, rfl⟩))
      obtain ⟨y, hy, e⟩ := h3
      rwa [← hqi (hS₁ hy) (hZ h hz) e]
  have h1 := R1 _ hV' h0' _ (hm.inter (hmm hM)) fun Y hY => hY.1
  have e1 : (∀ᵐ X ∂chordal k w, (X.map (q ∘ g)).through V ∉ M) ↔
      ∀ᵐ X ∂chordal k w, (X.map g).through (closure half ∩ q ⁻¹' V) ∉ {Z : Curve | Z.trace ⊆ S₁} ∩ m ⁻¹' M := by
    refine eventually_congr ?_
    filter_upwards [N3_2.ae_trace hk hw] with X hX
    have h2 : (X.map g).trace ⊆ closure half := by
      rw [trace_map_on cpt_half hX hg]; rintro _ ⟨z, hz, rfl⟩; exact hgm (hX hz)
    rw [key _ h2, N17_2Chart.map_map cpt_half cpt_half hX hg hgm hq]
  rw [e1, h1]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hk hu] with Z hZ
  rw [key Z hZ]

theorem meas_off (a b : ℝ) : MeasurableSet {Z : Curve | Z.trace ⊆ Off a b} := by
  have hc : IsClosed (realPt '' Icc a b) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have e : {Z : Curve | Z.trace ⊆ Off a b} = {Z : Curve | Z.trace ⊆ closure half} ∩ {Z | Disjoint Z.trace (realPt '' Icc a b)} := by
    ext Z
    exact ⟨fun h => ⟨h.trans off_sub, disjoint_left.2 fun x hx => (h hx).2⟩,
      fun h x hx => ⟨h.1 hx, disjoint_left.1 h.2 hx⟩⟩
  rw [e]
  exact (N10_3Fin.isClosed_sub isClosed_closure).measurableSet.inter (N10_3Fin.isOpen_miss hc).measurableSet

/-- **An inclusion with one missing interval.** -/
theorem rel_incl (hk : ordinary k) (I : Incl F a b) (hw : w.ready) (hv : v.ready) (hf : Fit F a b w v) :
    Rel k F (F '' Off a b) w v := by
  intro V hV h0 M hM hMS
  obtain ⟨m, hmm, hmq⟩ := N7_4Fin.exists_mmap I.cont
  have hV' := pre_closed I.cont hV
  have h0' : pt 0 ∉ closure half ∩ F ⁻¹' V := fun h => h0 (by have := h.2; rwa [mem_preimage, I.zero] at this)
  have hmt : ∀ x ∈ Off a b, x ∈ closure half ∩ F ⁻¹' V ↔ F x ∈ V := fun x hx => ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩
  have H : Mtc F a b ({Z : Curve | Z.trace ⊆ Off a b} ∩ m ⁻¹' M) M := by
    refine ⟨(meas_off a b).inter (hmm hM), hM, fun x hx => hx.1, hMS, fun x hx => ?_⟩
    have e := hmq x (hx.trans off_sub)
    constructor
    · intro h; have := h.2; rwa [mem_preimage, e] at this
    · intro h; exact ⟨hx, by rw [mem_preimage, e]; exact h⟩
  rw [← pass hk I hw hv hf hV' hV hmt h0' H]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hk.1 hw.1] with X hX
  rw [H.stop I hV' hV hmt hX]

/-- **The reflection.** -/
theorem Rel.flip (hk : 0 < k) (hw : w.ordered) (hv : v.ordered) (hh : ContinuousOn h (closure half))
    (H : Rel k h S w v) (s : Side) :
    Rel k (fl s ∘ h ∘ fl s) (fl s '' S) (sw s w) (sw s v) := by
  intro V hV h0 M hM hMS
  have hfc := fl_cont s
  have hfK : MapsTo (fl s) (closure half) (closure half) := fl_closed s
  have hfm : Measurable fun c : Curve => c.map (fl s) := (N17_2Chart.continuous_mapCurve hfc).measurable
  have hV' : IsClosed (fl s ⁻¹' V) := hV.preimage hfc
  have h0' : pt 0 ∉ fl s ⁻¹' V := by rw [mem_preimage, fl_zero]; exact h0
  -- the stopped path after the reflection
  have key : ∀ Z : Curve, (Z.map (fl s)).through V = (Z.through (fl s ⁻¹' V)).map (fl s) := fun Z =>
    through_map (K := univ) hfc.continuousOn (subset_univ _) hV' hV (E := univ) (fun _ _ => Iff.rfl) (subset_univ _)
  have hM' : ∀ Y ∈ (fun c : Curve => c.map (fl s)) ⁻¹' M, Y.trace ⊆ S := fun Y hY z hz => by
    have h1 := hMS _ hY (by
      rw [trace_map_on isCompact_univ (subset_univ _) hfc.continuousOn]; exact ⟨z, hz, rfl⟩)
    obtain ⟨y, hy, e⟩ := h1
    rwa [← fl_inj s e]
  have h1 := H _ hV' h0' _ (hfm hM) hM'
  have tr : ∀ {u : Word}, u.ordered → ∀ P : Curve → Prop,
      ((∀ᵐ c ∂chordal k (sw s u), P c) ↔ ∀ᵐ c ∂chordal k u, P (c.map (fl s))) := fun hu P => by
    have := StageLaw.isProbabilityMeasure_chordal hk hu
    rw [chordal_sw hk hu s]
    exact ⟨fun h => ae_of_ae_map hfm.aemeasurable h, fun h => AeFactor.ae_map_of_ae hfm h⟩
  rw [tr hw, tr hv]
  have e2 : (∀ᵐ c ∂chordal k v, (c.map (fl s)).through V ∉ M) ↔
      ∀ᵐ c ∂chordal k v, c.through (fl s ⁻¹' V) ∉ (fun c : Curve => c.map (fl s)) ⁻¹' M :=
    eventually_congr (.of_forall fun c => by rw [key]; rfl)
  rw [e2, ← h1]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hk hw] with X hX
  have h2 : (X.map (fl s)).map (fl s ∘ h ∘ fl s) = (X.map h).map (fl s) := by
    have h3 : (X.map (fl s)).trace ⊆ closure half := by
      rw [trace_map_on cpt_half hX hfc.continuousOn]; rintro _ ⟨z, hz, rfl⟩; exact hfK (hX hz)
    have hK' : IsCompact (h '' closure half) := cpt_half.image_of_continuousOn hh
    rw [N17_2Chart.map_map cpt_half cpt_half hX hfc.continuousOn hfK
        (hfc.comp_continuousOn (hh.comp hfc.continuousOn hfK)),
      N17_2Chart.map_map cpt_half hK' hX hh (mapsTo_image _ _) hfc.continuousOn]
    refine N17_2Chart.map_congr hX fun z _ => ?_
    simp only [Function.comp_apply, fl_fl]
  rw [h2, key]; rfl

/-- Words with the same partial sums, on the target side. -/
theorem Rel.congr {w' v' : Word} (H : Rel k h S w v) (e1 : chordal k w' = chordal k w) (e2 : chordal k v' = chordal k v) :
    Rel k h S w' v' := by
  unfold Rel at H ⊢; rw [e1, e2]; exact H

theorem Rel.congr_map {h' : SphereMap} (hk : 0 < k) (hw : w.ordered) (H : Rel k h S w v)
    (e : ∀ z ∈ closure half, h' z = h z) : Rel k h' S w v := by
  intro V hV h0 M hM hMS
  rw [← H V hV h0 M hM hMS]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hk hw] with X hX
  rw [N17_2Chart.map_congr hX e]

end IGBlueprint.Lib.N77_3Fin.Sup
