import IGBlueprint.Lib.N12_1FinGeo
import IGBlueprint.Lib.N12_1FinCmp
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N6_3Match

/-!
# Node 12.1: the reference germs in charts

`refI_chart`, `refT_chart`: the reference germs at the root and at the pole, read in two charts which agree
near the ends up to symmetric maps, have the same trivial tail.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange)
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N8_1Fin (fold continuous_fold fold_mem fold_eq)

variable {k : ℝ} {s : Side}

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurableSet_sub : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
  (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end

theorem TT.trans {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {s : ℕ → X → Z} {μ ν ρ : Measure X}
    (h : TT s μ ν) (h' : TT s ν ρ) : TT s μ ρ :=
  ⟨h.1, h'.2.1, fun B hB => ⟨(h.2.2 B hB).1.trans (h'.2.2 B hB).1, (h.2.2 B hB).2⟩⟩

/-- A continuous version of a chart. -/
def cf (f : SphereMap) : SphereMap := f ∘ fold

theorem cf_cont {f : SphereMap} (hf : Cht f) : Continuous (cf f) := hf.cont.comp_continuous continuous_fold fold_mem

theorem cf_eq (f : SphereMap) {p : Sph} (hp : p ∈ closure half) : cf f p = f p := congrArg f (fold_eq hp)

theorem cf_map (f : SphereMap) {c : Curve} (hc : c.trace ⊆ closure half) : c.map (cf f) = c.map f :=
  N17_2Chart.map_congr hc fun _ hp => cf_eq f hp

theorem measurable_cf {f : SphereMap} (hf : Cht f) : Measurable fun c : Curve => c.map (cf f) :=
  N61_1.measurable_cmap (cf_cont hf)

theorem law_cf (f : SphereMap) {P : Measure Curve} (hP : ∀ᵐ c ∂P, c.trace ⊆ closure half) :
    inChart f P = inChart (cf f) P :=
  Measure.map_congr (hP.mono fun _ hc => (cf_map f hc).symm)

theorem ray_good (s : Side) : Good (alongRay s) :=
  have h := N7_3Fin.last_alongRay s
  ⟨h.simple, h.walk.start, h.fin, h.walk.sub⟩

theorem refI_good (hk : ordinary k) (b : ℝ) : ∀ᵐ c ∂refI k s b, Good c := by
  unfold refI
  split_ifs with h
  · have h1 : -2 < -2 + b := by linarith
    have h2 := neg_two_lt_avoid hk.1
    cases s
    · exact N3_2.good_adjacent hk h1 h2
    · exact N3_2.good_adjacent hk h2 h1
  · rw [ae_dirac_eq]
    exact ray_good s

theorem good_map {f : SphereMap} (hf : Cht f) {c d : Curve} (hc : Good c) (hd : Good d) (h : Rel stubSeq c d) :
    Rel stubSeq (c.map f) (d.map f) := rel_map hf.cont hf.inj hc.1 hd.1 hc.2.2.2 hd.2.2.2 h

/-- The ray in two charts. -/
theorem ray_chart {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h : LC f f') (s : Side) :
    Rel stubSeq ((alongRay s).map f) ((alongRay s).map f') := by
  have hr := ray_good s
  have h0 := h.zero
  obtain ⟨R, Q, hQ, he⟩ := h
  obtain ⟨c1, -, c2⟩ := N7_3Fin.map_facts hr.2.2.2 hf.cont
  obtain ⟨d1, -, d2⟩ := N7_3Fin.map_facts hr.2.2.2 hf'.cont
  refine rel_of_near (N7_3Fin.simple_map hr.1 hr.2.2.2 hf.cont hf.inj)
    (N7_3Fin.simple_map hr.1 hr.2.2.2 hf'.cont hf'.inj) (by rw [c1, d1, hr.2.1, h0]) ?_
  rw [c1, c2, d2, hr.2.1]
  refine lc_near hf hf' hQ he hr.2.2.2 hr.2.2.2 one_pos fun z hz hzR _ => ?_
  have hm : ∀ w : ℂ, pt w ∈ (alongRay s).trace ↔ w.im = 0 ∧ 0 ≤ s.sign * w.re := fun w => by
    rw [N7_3Fin.alongRay_trace]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty _)
      · have := pt_inj h
        rw [← this]
        exact ⟨by simp, by simpa using hx⟩
    · rintro ⟨h1, h2⟩
      exact .inr ⟨w.re, h2, congrArg pt (Complex.ext rfl (by simpa using h1.symm))⟩
  rw [hm, hm]
  rcases hz.eq_or_lt with h1 | h1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1.symm)
    have hx : |z.re| < R := by rw [e] at hzR; simpa using hzR
    have h2 := hQ.real z.re hx
    rw [← e] at h2
    refine and_congr (iff_of_true h1.symm h2) ?_
    have hm := hQ.strictMono
    have h00 : |(0 : ℝ)| < R := by simpa using hQ.pos
    have e3 : (Q ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hQ.zero]; rfl
    have a1 := hm.le_iff_le h00 hx
    have a2 := hm.le_iff_le hx h00
    beta_reduce at a1 a2
    rw [e3, ← e] at a1 a2
    rcases sgn s with h | h <;> rw [h]
    · rw [one_mul, one_mul]; exact a1.symm
    · constructor <;> intro h3 <;> [have := a2.2 (by linarith); have := a2.1 (by linarith)] <;> linarith
  · have h2 := hQ.up z (mem_ball_zero_iff.2 hzR) h1
    exact iff_of_false (fun h => h1.ne' h.1) fun h => h2.ne' h.1

/-- Null sets of the root germ in two charts. -/
theorem refI_null (hk : ordinary k) (b : ℝ) {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h : LC f f') {N : Set Curve}
    (hN : Tl stubSeq N) (h0 : inChart (cf f') (refI k s b) N = 0) : inChart (cf f) (refI k s b) N = 0 := by
  have hNm := hN.measurable flt_st
  unfold inChart at h0 ⊢
  rw [Measure.map_apply (measurable_cf hf') hNm] at h0
  rw [Measure.map_apply (measurable_cf hf) hNm]
  by_cases hb : 0 < b
  · unfold refI at h0 ⊢
    rw [ite_eq_left hb] at h0 ⊢
    obtain ⟨R, Q, hQ, he⟩ := h
    have h1 : -2 < -2 + b := by linarith
    have h2 := neg_two_lt_avoid hk.1
    have key : ∀ l r : ℝ, -2 < l → -2 < r → adjLaw k l r ((fun c : Curve => c.map (cf f')) ⁻¹' N) = 0 →
        adjLaw k l r ((fun c : Curve => c.map (cf f)) ⁻¹' N) = 0 := fun l r hl hr h0 => by
      have hw : (Word.adjacent l r).ready := N37_3.adjacent_ready hl hr
      refine loc_null hk.1 hw hw hQ (fun x hx => ?_) (cf_cont hf) (cf_cont hf')
        (hf.inj.congr fun _ hp => (cf_eq f hp).symm) (hf'.inj.congr fun _ hp => (cf_eq f' hp).symm)
        (fun z hz hzR => ?_) hN h0
      · have h00 : |(0 : ℝ)| < R := by simpa using hQ.pos
        have e3 : (Q ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hQ.zero]; rfl
        have a1 := hQ.strictMono.lt_iff_lt hx h00
        have a2 := hQ.strictMono.injOn.eq_iff hx h00
        beta_reduce at a1 a2
        rw [e3] at a1 a2
        rw [N6_3Nest.adj_marks]
        refine ⟨by simp only [mem_singleton_iff]; exact a2.symm, fun _ => ?_⟩
        rw [N6_3Nest.adj_heights, N6_3Nest.adj_heights]
        simp only [a1]
      · rw [cf_eq f (mem_cl.2 hz), cf_eq f' (mem_cl.2 (hQ.nonneg (mem_ball_zero_iff.2 hzR) hz)), he z hz hzR]
    cases s
    · exact key _ _ h1 h2 h0
    · exact key _ _ h2 h1 h0
  · unfold refI at h0 ⊢
    rw [ite_eq_right hb] at h0 ⊢
    rw [Measure.dirac_apply' _ (measurable_cf hf' hNm)] at h0
    rw [Measure.dirac_apply' _ (measurable_cf hf hNm)]
    have h1 : (alongRay s).map (cf f') ∉ N := fun hm => by
      rw [indicator_of_mem (show alongRay s ∈ (fun c : Curve => c.map (cf f')) ⁻¹' N from hm)] at h0
      exact one_ne_zero h0
    refine indicator_of_notMem (fun hm => h1 ?_) _
    have hr := (ray_good s).2.2.2
    rw [cf_map f' hr]
    have hm' : (alongRay s).map f ∈ N := by rw [← cf_map f hr]; exact hm
    exact (hN.inv (ray_chart hf hf' h s)).1 hm'

/-- **The root germ in two charts.** -/
theorem refI_chart (hk : ordinary k) (b : ℝ) {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (h : LC f f') :
    TT stubSeq (inChart f (refI k s b)) (inChart f' (refI k s b)) := by
  have hg := refI_good (s := s) hk b
  have hsub : ∀ᵐ c ∂refI k s b, c.trace ⊆ closure half := hg.mono fun c hc => hc.2.2.2
  rw [law_cf f hsub, law_cf f' hsub]
  have h1 : TT stubSeq (inChart (cf f') (refI k s b)) (inChart (cf f') (refI k s b)) := by
    refine (refI_tt hk.1 b).map flt_st flt_st (measurable_cf hf').aemeasurable (measurable_cf hf').aemeasurable
      (S := {c | Good c}) (ae_add_measure_iff.2 ⟨hg, hg⟩) fun c hc d hd hr => ?_
    rw [cf_map f' hc.2.2.2, cf_map f' hd.2.2.2]
    exact good_map hf' hc hd hr
  have := h1.1
  have p := refI_prob (s := s) hk.1 b
  have : IsProbabilityMeasure (inChart (cf f) (refI k s b)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cf hf).aemeasurable).2 p
  exact (TT.of_null flt_st (fun B hB => (h1.2.2 B hB).2) fun B hB h0 => refI_null hk b hf hf' h hB h0).symm

theorem ch_comp {f : SphereMap} (hf : Cht f) {P : Measure Curve} (hP : ∀ᵐ c ∂P, c.trace ⊆ closure half) :
    inChart f (inChart exchange P) = inChart (f ∘ exchange) P := by
  have h1 : ∀ᵐ c ∂inChart exchange P, c.trace ⊆ closure half := by
    refine (ae_map_iff measurable_exch.aemeasurable measurableSet_sub).2 ?_
    filter_upwards [hP] with c hc
    rw [(N7_3Fin.map_facts hc cht_exchange.cont).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact cht_exchange.maps (hc hp)
  rw [law_cf f h1]
  unfold inChart
  rw [Measure.map_map (measurable_cf hf) measurable_exch]
  refine Measure.map_congr (hP.mono fun c hc => ?_)
  show (c.map exchange).map (cf f) = _
  rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc cht_exchange.cont
    cht_exchange.maps (cf_cont hf).continuousOn]
  exact N17_2Chart.map_congr hc fun p hp => cf_eq f (cht_exchange.maps hp)

/-- **The germ at the pole in two charts.** -/
theorem refT_chart (hk : ordinary k) (t : ℝ) {f f' : SphereMap} (hf : Cht f) (hf' : Cht f')
    (h : LC (f ∘ exchange) (f' ∘ exchange)) :
    TT stubSeq (inChart f (refT k s t)) (inChart f' (refT k s t)) := by
  have hsub : ∀ᵐ c ∂refI k s.opp t, c.trace ⊆ closure half :=
    (refI_good (s := s.opp) hk t).mono fun c hc => hc.2.2.2
  unfold refT
  rw [ch_comp hf hsub, ch_comp hf' hsub]
  exact refI_chart hk t (hf.comp cht_exchange) (hf'.comp cht_exchange) h

end IGBlueprint.Lib.N12_1Fin
