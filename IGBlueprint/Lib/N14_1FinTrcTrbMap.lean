import IGBlueprint.Lib.N14_1FinTrcFwdDefs
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.ExtZhanFinal
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N14_1FinTrcRedCBase
import IGBlueprint.Lib.N15_8FinStrip
import IGBlueprint.Lib.N7_1Final
import IGBlueprint.Lib.N10_9FinRay
import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 14.1, the parts `TurnTop` and `TurnBot`: maps of the picture

* `strip_dl`, `strip_anti`: a chart after the dilation `dl h`, and the reflected chart `antiExchange ∘ f ∘ mirror`.
* `law_post`, `law_swap`, `law_anti`: the laws of the chords under these maps.
* `rev_one`: a chord with one mark at the origin, reversed, for `0 < k ≤ 4` (3.2 and 7.1).
* `open_map`, `open_rev`: the open trace of an image and of the reversed curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcTrb
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {f : SphereMap} {U : Region} {k h : ℝ}

/-! ### Charts -/

theorem dl_half {p : Sph} (hp : p ∈ half) : N10_9Fin.dl h p ∈ half := dil_half h hp

theorem strip_dl (h : ℝ) (hf : StripChart f U (pt 0) pole) :
    StripChart (N10_9Fin.dl h ∘ f) (N10_9Fin.dl h '' U) (pt 0) pole :=
  ⟨⟨extended_dil h hf.1.1, by show N10_9Fin.dl h (f (pt 0)) = _; rw [hf.1.2.1, N10_9Fin.dl_zero],
    by show N10_9Fin.dl h (f pole) = _; rw [hf.1.2.2, N10_9Fin.dl_pole]⟩, fun _ ha _ hb e => hf.2 ha hb (N10_9Fin.dl_inj h e)⟩

theorem strip_anti (hf : StripChart f U (pt 0) pole) (hU : U ⊆ half) :
    ∃ V, StripChart (antiExchange ∘ f ∘ mirror) V pole (pt 0) := by
  have h1 := N17_2Comp.stripChart_comp N15_8Fin.not_pole_half (DefectA03.stripChart_exchange N17_2Close.stripChart_id) hf hU
  have h2 := N15_8Fin.strip_mirror h1 (by
    rintro ⟨p, hp, e⟩
    have : exchange p ∈ half := N17_2Raw.mapsTo_exchange_half (hU hp)
    exact N15_8Fin.not_pole_half (e ▸ this))
  have e1 : mirror ((id ∘ exchange) (pt 0)) = pole := by
    show mirror (exchange (pt 0)) = _; rw [N6_3.exchange_zero, N1_1.mirror_pole]
  have e2 : mirror ((id ∘ exchange) pole) = pt 0 := by
    show mirror (exchange pole) = _; rw [N6_3.exchange_pole, N5_4.mirror_pt_zero]
  rw [e1, e2] at h2
  exact ⟨_, h2⟩

theorem anti_half {p : Sph} (hp : p ∈ half) : antiExchange p ∈ half :=
  (N5_4.mirror_mem_half_iff _).2 (N17_2Raw.mapsTo_exchange_half hp)

theorem mirror_half : MapsTo mirror (closure half) (closure half) := fun _ hz => N3_2.mapsTo_mirror hz

theorem anti_real {x : ℝ} (hx : x ≠ 0) : antiExchange (realPt x) = realPt x⁻¹ := by
  show mirror (exchange (pt (x : ℂ))) = _
  rw [N6_3.exchange_pt (by exact_mod_cast hx)]
  show pt (-(starRingEnd ℂ) (-(x : ℂ)⁻¹)) = pt ((x⁻¹ : ℝ) : ℂ)
  simp

/-! ### Banks -/

theorem image_ray_of {g : SphereMap} {s t : Side} (g' : SphereMap) (h1 : ∀ p ∈ s.physicalRay, g p ∈ t.physicalRay)
    (h2 : ∀ p ∈ t.physicalRay, g' p ∈ s.physicalRay ∧ g (g' p) = p) : g '' s.physicalRay = t.physicalRay := by
  ext p
  exact ⟨by rintro ⟨q, hq, rfl⟩; exact h1 q hq, fun hp => ⟨g' p, h2 p hp⟩⟩

theorem dl_ray {s : Side} : ∀ p ∈ s.physicalRay, N10_9Fin.dl h p ∈ s.physicalRay := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Real.exp (-h) * x, ?_, (N10_9Fin.dl_real h x).symm⟩
  show 0 < s.sign * (Real.exp (-h) * x)
  rw [mul_left_comm]; exact mul_pos (Real.exp_pos _) hx

theorem image_dl_ray (h : ℝ) (s : Side) : N10_9Fin.dl h '' s.physicalRay = s.physicalRay :=
  image_ray_of (N10_9Fin.dl (-h)) dl_ray fun p hp => ⟨dl_ray p hp, by
    have := N10_9Fin.dl_neg (-h) p; rwa [neg_neg] at this⟩

theorem image_anti_ray (s : Side) : antiExchange '' s.physicalRay = s.physicalRay := by
  have h1 : ∀ p ∈ s.physicalRay, antiExchange p ∈ s.physicalRay := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : 0 < s.sign * x := hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx'
    refine ⟨x⁻¹, ?_, (anti_real h0).symm⟩
    show 0 < s.sign * x⁻¹
    cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_pos, inv_pos, inv_lt_zero] at hx' ⊢ <;> exact hx'
  exact image_ray_of antiExchange h1 fun p hp => ⟨h1 p hp, anti_anti p⟩

theorem image_mirror_ray (s : Side) : mirror '' s.physicalRay = s.opp.physicalRay := by
  have h1 : ∀ s : Side, ∀ p ∈ s.physicalRay, mirror p ∈ s.opp.physicalRay := by
    rintro s _ ⟨x, hx, rfl⟩
    refine ⟨-x, ?_, (N5_4.mirror_realPt x).symm⟩
    have hx' : 0 < s.sign * x := hx
    show 0 < s.opp.sign * -x
    cases s <;> simp only [Side.opp, Side.sign] at * <;> linarith
  refine image_ray_of mirror (h1 s) fun p hp => ⟨?_, N1_1.mirror_mirror p⟩
  have := h1 _ p hp
  cases s <;> exact this

theorem bank_comp (g : SphereMap) (s : Side) : bank (g ∘ f) s = g '' bank f s := image_comp _ _ _

theorem bank_mirror (g : SphereMap) (s : Side) : bank (g ∘ mirror) s = bank g s.opp := by
  unfold bank; rw [image_comp, image_mirror_ray]

/-! ### Laws -/

theorem law_post (hk : ordinary k) {d : ChordData} (hr : d.w.ready) (hc : ContinuousOn d.f (closure half)) {g : SphereMap} (hg : Continuous g) :
    (d.law k).map (fun c => c.map g) = (⟨d.w, g ∘ d.f⟩ : ChordData).law k := by
  have hs := N11_3Fin.ae_trace_half hk hr
  have hfm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hc hs
  show ((chordal k d.w).map fun c => c.map d.f).map _ = (chordal k d.w).map fun c => c.map (g ∘ d.f)
  rw [AEMeasurable.map_map_of_aemeasurable (N17_2Chart.continuous_mapCurve hg).measurable.aemeasurable hfm]
  refine Measure.map_congr ?_
  filter_upwards [hs] with c h1
  exact N17_2Chart.map_map (K := closure half) (L := univ) N11_1FinFin.half_compact isCompact_univ h1 hc
    (mapsTo_univ _ _) hg.continuousOn

theorem law_swap (hk : ordinary k) {d : ChordData} (hr : d.w.ready) (hc : ContinuousOn d.f (closure half)) :
    (⟨d.w.swap, d.f ∘ mirror⟩ : ChordData).law k = d.law k := by
  have hs := N11_3Fin.ae_trace_half hk hr
  have hcm : ContinuousOn (d.f ∘ mirror) (closure half) := hc.comp N3_2.continuous_mirror.continuousOn mirror_half
  have e : (N1_1.cmap N1_1.iso_mirror : Curve → Curve) = fun c => c.map mirror :=
    funext fun c => (N1_1.map_eq_cmap _ c).symm
  show (chordal k d.w.swap).map (fun c => c.map (d.f ∘ mirror)) = (chordal k d.w).map fun c => c.map d.f
  have hm := (N17_2Chart.continuous_mapCurve N3_2.continuous_mirror).measurable
  have ht : ∀ᵐ c ∂(chordal k d.w).map (fun c : Curve => c.map mirror), c.trace ⊆ closure half := by
    refine (ae_map_iff hm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [hs] with c h1
    exact N17_2Comp.trace_map_subset N11_1FinFin.half_compact h1 N3_2.continuous_mirror.continuousOn mirror_half isClosed_closure
  rw [N15_3.chordal_swap hk.1 hr.1, e, AEMeasurable.map_map_of_aemeasurable
    (N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hcm ht) hm.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hs] with c h1
  show (c.map mirror).map (d.f ∘ mirror) = c.map d.f
  rw [N17_2Chart.map_map N11_1FinFin.half_compact N11_1FinFin.half_compact h1 N3_2.continuous_mirror.continuousOn mirror_half hcm]
  congr 1
  funext p
  exact congrArg d.f (N1_1.mirror_mirror p)

/-! ### The word with one mark at the origin -/

theorem adjacent_reversal (hk : ordinary k) {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : AdjacentReversal k a b := by
  rcases hk.2.lt_or_eq with h | rfl
  · exact N3_2.Closed.n3_2 k a b ⟨hk.1, h⟩ ha hb
  · exact N7_1Final.n7_1.1 a b ha hb

/-- The word with one mark at the origin. -/
def o1 (s : Side) (r : ℝ) : Word := Word.one s 0 r

theorem o1_cum (s : Side) (r : ℝ) {u : ℝ} (hu : 0 ≤ u) : (o1 s r).cum s u = r ∧ (o1 s r).cum s.opp u = 0 := by
  cases s <;> constructor <;> rw [N14_1.cum_list'] <;> simp [o1, Word.one, Word.atSide, Side.select, Side.opp, hu]

theorem o1_legal (s : Side) {r : ℝ} (hr : -2 < r) : (o1 s r).legal := by
  refine ⟨ExtZhan.ordered_one s r, fun t u hu => ?_⟩
  obtain ⟨h1, h2⟩ := o1_cum s r hu
  cases s <;> cases t <;> first | (rw [h1]; exact hr) | (simp only [Side.opp] at h2; rw [h2]; norm_num)

theorem o1_law (hk : ordinary k) (r : ℝ) : chordal k (o1 .right r) = adjLaw k 0 r ∧ chordal k (o1 .left r) = adjLaw k r 0 := by
  constructor <;> refine N14_1.chordal_eq_of_cum hk.1 (ExtZhan.ordered_one _ _) (N3_2.ordered_adj _ _) fun s u hu => ?_
  · cases s
    · rw [N7_1.cum_adj_left _ _ hu]; exact (o1_cum .right r hu).2
    · rw [N7_1.cum_adj_right _ _ hu]; exact (o1_cum .right r hu).1
  · cases s
    · rw [N7_1.cum_adj_left _ _ hu]; exact (o1_cum .left r hu).1
    · rw [N7_1.cum_adj_right _ _ hu]; exact (o1_cum .left r hu).2

/-- **Reversal of a chord with one mark at the origin.** -/
theorem rev_one (hk : ordinary k) {r : ℝ} (hr : -2 < r) (hf : StripChart f U (pt 0) pole) (s : Side) :
    ((⟨o1 s r, f⟩ : ChordData).law k).map Curve.rev = (⟨o1 s.opp r, f ∘ exchange⟩ : ChordData).law k := by
  show (inChart f (chordal k (o1 s r))).map Curve.rev = inChart (f ∘ exchange) (chordal k (o1 s.opp r))
  cases s
  · show _ = inChart (f ∘ exchange) (chordal k (o1 .right r))
    rw [(o1_law hk r).1, (o1_law hk r).2]
    exact (adjacent_reversal hk hr (by norm_num)).2.1 _ _ _ f hf.1
  · show _ = inChart (f ∘ exchange) (chordal k (o1 .left r))
    rw [(o1_law hk r).1, (o1_law hk r).2]
    exact (adjacent_reversal hk (by norm_num) hr).2.1 _ _ _ f hf.1

/-! ### Open traces -/

theorem open_map {c : Curve} (hc : c.Simple) {g : SphereMap} (hg : Continuous g) (hi : Function.Injective g) :
    (c.map g).openTrace = g '' c.openTrace := by
  rw [DefectA03.openTrace_simple (N7_4Fin.simple_map' hc hg.continuousOn hi.injOn), DefectA03.openTrace_simple hc,
    N62_6Fin.trace_map' hg.continuousOn, N62_6Fin.start_map' hg.continuousOn, N62_6Fin.finish_map' hg.continuousOn,
    image_sdiff hi, image_pair]

theorem open_rev {c : Curve} (hc : c.Simple) : c.rev.openTrace = c.openTrace := by
  have h2 : c.rev.finish = c.start := by
    have := N6_3.start_rev c.rev; rw [N6_5Fin.rev_rev] at this; exact this.symm
  rw [DefectA03.openTrace_simple (N14_1.simple_rev hc), DefectA03.openTrace_simple hc, N14_1.trace_rev_eq,
    N6_3.start_rev, h2, pair_comm]

end IGBlueprint.Lib.N14_1FinTrcTrb
