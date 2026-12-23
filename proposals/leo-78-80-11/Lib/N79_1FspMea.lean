import IGBlueprint.Lib.N79_1FspDet
import IGBlueprint.Lib.N79_1FspKno
import IGBlueprint.Lib.N79_1FshTip
import IGBlueprint.Lib.N79_1FogeoMea
import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N79_1ForLoc
import IGBlueprint.Lib.N29_7FinCov

/-!
# Node 79.1, `PlaneStep`: the clock is measurable

`later_iff`: the clock at the time `t` is above `s` when, at some time before `t` of a fixed countable dense set, the second line is off its trace at `s`. `aem_clk`: so the clock is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv
open IGBlueprint.Lib.N21_3 (puncDisc)

variable {p : PairParameters} {v : ℝ}

theorem closed_trace {q : Seed} {e : PlaneRay} (h : Ln q e) (t : ℝ) : IsClosed (e.trace t) :=
  N21_3.isClosed_trace e t (h.gen t).1 (h.gen t).2.2.1

/-- A point off the trace at `s` before `t`. -/
theorem later_iff {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} (hg : ∀ t, diskGenerated r.W t) (hc : Continuous r.W) (hT : Clock p v k r T) (hL : Ln (ps p) (two p k))
    {d : Set ℝ≥0} (hd : Dense d) {t : ℝ≥0} (ht : 0 < t) (s : ℝ) :
    s < T t ↔ ∃ q ∈ d, (0 < q ∧ q < t) ∧ radialTip r.W q ∈ D \ {0} ∧ chart p v k (radialTip r.W q) ∉ (two p k).trace s := by
  constructor
  swap
  · rintro ⟨q, -, ⟨h0, hq⟩, h1, h2⟩
    rw [hT.2.2 q h0 h1] at h2
    have h3 : s < T q := by
      by_contra h; exact h2 (mem_insert_of_mem _ ⟨T q, not_lt.1 h, rfl⟩)
    exact h3.trans (hT.2.1 h0 ht hq)
  intro hs
  have cT : ∀ u : ℝ≥0, 0 < u → ContinuousAt T u := fun u hu => hT.1.continuousAt (Ioi_mem_nhds hu)
  have cη : ∀ u : ℝ≥0, 0 < u → ContinuousAt (fun x => (two p k).η (T x)) u := fun u hu =>
    ContinuousAt.comp (g := (two p k).η) hL.tip.cont.continuousAt (cT u hu)
  -- a time before `t` with the clock above `s`
  have e1 : ∀ᶠ x in 𝓝[<] t, s < T x := ((cT t ht).eventually (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨a, ha, ha0, hat⟩ := (e1.and e2).exists
  -- a good time with the line off the trace
  have key : ∃ u ∈ Ioo a t, radialTip r.W u ∈ D \ {0} ∧ (two p k).η (T u) ∉ (two p k).trace s := by
    by_contra hno
    push Not at hno
    have h1 : ∀ u ∈ Ioo a t, (two p k).η (T u) ∈ (two p k).trace s := fun u hu => by
      by_contra hn
      have h2 := (cη u (ha0.trans hu.1)).eventually ((closed_trace hL s).isOpen_compl.mem_nhds hn)
      obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (mem_nhdsWithin_of_mem_nhds (h2.and (Iio_mem_nhds hu.2)))
      obtain ⟨x, hx, hxg⟩ := exists_good hg hb
      exact (hb' ⟨hx.1.le, hx.2⟩).1 (hno x ⟨hu.1.trans hx.1, (hb' ⟨hx.1.le, hx.2⟩).2⟩ hxg)
    obtain ⟨τ, h2, h3⟩ := exists_rat_btwn (hT.2.1 ha0 ht hat)
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hat.le (hT.1.mono fun y hy => ha0.trans_le hy.1) ⟨h2.le, h3.le⟩
    have hxa : a < x := lt_of_le_of_ne hx.1 fun h => by rw [← h] at hxe; exact h2.ne hxe
    have hxt : x < t := lt_of_le_of_ne hx.2 fun h => by rw [h] at hxe; exact h3.ne' hxe
    have h4 := h1 x ⟨hxa, hxt⟩
    rw [hxe] at h4
    rcases h4 with h4 | ⟨y, hy, h4⟩
    · exact (hL.fresh τ).1 h4
    · exact (hL.fresh τ).2 ⟨y, lt_of_le_of_lt (mem_Iic.1 hy) (ha.trans h2), h4⟩
  obtain ⟨u, hu, hug, hun⟩ := key
  have hu0 := ha0.trans hu.1
  have f1 := (N79_1Fsh.tip_right hc hg u).eventually ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hug)
  have f2 : ∀ᶠ x in 𝓝[≥] u, (two p k).η (T x) ∉ (two p k).trace s ∧ x < t :=
    mem_nhdsWithin_of_mem_nhds (((cη u hu0).eventually ((closed_trace hL s).isOpen_compl.mem_nhds hun)).and (Iio_mem_nhds hu.2))
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (f1.and f2)
  obtain ⟨q, hq, hqd⟩ := hd.exists_between (show u < b from hb)
  obtain ⟨g1, g2, g3⟩ := hb' ⟨hqd.1.le, hqd.2⟩
  have h0 := hu0.trans hqd.1
  exact ⟨q, hq, ⟨h0, g3⟩, g1, by rw [hT.2.2 q h0 g1]; exact g2⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Whether a random point is on the trace. -/
theorem trace_meas {q : Seed} {e : Ω → PlaneRay} (he : Measurable e) (hL : ∀ ω, Ln q (e ω)) {z : Ω → ℂ} (hz : Measurable z) (s : ℝ) :
    MeasurableSet {ω | z ω ∈ (e ω).trace s} := by
  have h : {ω | z ω ∈ (e ω).trace s} = {ω | z ω = 0} ∪ ⋂ n : ℕ, ⋃ τ : ℚ, {ω | (τ : ℝ) ≤ s ∧ dist ((e ω).η τ) (z ω) < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iInter, mem_iUnion]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact Or.inl h
      · refine Or.inr fun n => ?_
        have hc := ((hL ω).tip.cont.continuousAt (x := t)).eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
        obtain ⟨a, ha, ha'⟩ := (mem_nhdsLE_iff_exists_Ioc_subset).1 (mem_nhdsWithin_of_mem_nhds hc)
        obtain ⟨τ, h1, h2⟩ := exists_rat_btwn (show a < t from ha)
        exact ⟨τ, h2.le.trans ht, by rw [← h]; exact ha' ⟨h1, h2.le⟩⟩
    · rintro (h | h)
      · exact Or.inl h
      · rw [← (closed_trace (hL ω) s).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨τ, h1, h2⟩ := h n
        exact ⟨_, mem_insert_of_mem _ ⟨τ, h1, rfl⟩, by rw [dist_comm]; exact h2.trans hn⟩
  rw [h]
  refine (hz (measurableSet_singleton 0)).union (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun τ => ?_)
  exact (MeasurableSet.const _).inter (measurableSet_lt (((N79_1Fogeo.ray_eta τ).comp he).dist hz) measurable_const)

/-- What is used of almost every sample for the clock. -/
def Gd (p : PairParameters) (v : ℝ) (Y : Smp p → Radial) : Set (Smp p) := {k | Carries p v k (Y k) ∧ Ln (ps p) (one p k) ∧ Ln (ps p) (two p k)}

theorem Gd.clock {Y : Smp p → Radial} {k : Smp p} (h : k ∈ Gd p v Y) : Clock p v k (Y k) (clk p v Y k) :=
  Classical.epsilon_spec (p := Clock p v k (Y k)) h.1.line

/-- **The clock is measurable.** -/
theorem aem_clk (hp : p.good) {Y : Smp p → Radial} (hYm : Measurable Y) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) {t : ℝ≥0} (ht : 0 < t) :
    AEMeasurable (fun k => clk p v Y k t) (wpField (ps p).r) := by
  have i0 := N79_1For.prob hp
  have hE : ∀ᵐ k ∂wpField (ps p).r, k ∈ Gd p v Y := hY.and (ae_ln hp)
  obtain ⟨f, hf, hfE, hfe⟩ := exists_fix hE hE.exists
  obtain ⟨d, hdc, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hm1 : Measurable (one p) := (one_version hp).1
  have hm2 : Measurable (two p) := (one_version hp).1.comp (N29_1.measurable_modField_raise (N21_2.seed_r_pos (ps_good hp)) p.d)
  set e₁ := fun k => one p (f k)
  set e₂ := fun k => two p (f k)
  have he₁ : Measurable e₁ := hm1.comp hf
  have he₂ : Measurable e₂ := hm2.comp hf
  have hcis : Measurable fun x : ℝ => cis x := by unfold cis; fun_prop
  have hrot : Measurable fun k => rot p v (f k) := by
    show Measurable fun k => -fracTurn ((e₁ k).U 1) - (e₁ k).X 1 - v
    have h1 : Measurable fracTurn := Complex.measurable_arg.comp hcis
    exact ((h1.comp ((N79_1Fogeo.ray_U 1).comp he₁)).neg.sub ((N79_1Fogeo.ray_X 1).comp he₁)).sub measurable_const
  have htip : ∀ q, Measurable fun k => radialTip (Y (f k)).W q := fun q => by
    have h1 : (fun k => radialTip (Y (f k)).W q) = fun k => N20_1T.tipM q (Y (f k)).W :=
      funext fun k => (N20_1T.tipM_eq (hfE k).1.marked.1.1 ((hfE k).1.gen q)).symm
    rw [h1]
    exact (N20_1T.measurable_tipM q).comp (N20_1T.measurable_W.comp (hYm.comp hf))
  have hA : ∀ q, MeasurableSet {k | radialTip (Y (f k)).W q ∈ D \ {0}} := fun q => htip q (isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hB : ∀ q s, MeasurableSet {k | radialTip (Y (f k)).W q ∈ D \ {0} ∧ chart p v (f k) (radialTip (Y (f k)).W q) ∉ (e₂ k).trace s} := fun q s => by
    set u := fun k => if radialTip (Y (f k)).W q ∈ D \ {0} then radialTip (Y (f k)).W q else (1 / 2 : ℂ) with hu
    have hum : Measurable u := Measurable.ite (hA q) (htip q) measurable_const
    have huD : ∀ k, u k ∈ D \ {0} := fun k => by
      simp only [hu]
      split_ifs with h
      · exact h
      · refine ⟨?_, by simp⟩
        show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff]; norm_num
    have hw : Measurable fun k => cis (rot p v (f k)) * u k := (hcis.comp hrot).mul hum
    have hch := (N30_4FinSMe.measurable_chart_point (ps p) (e := e₁) (s := fun _ => 1) he₁
      (fun k => ⟨⟨(hfE k).2.1.contU, (hfE k).2.1.tip.cont⟩, (hfE k).2.1.X⟩) measurable_const (fun k => ⟨(hfE k).2.1.tip.cont, (hfE k).2.1.tip.zero⟩)
      (fun k => N29_7Fin.gen_disk (hfE k).2.1.gen 1) hw fun k => N79_1For.turn_mem _ (huD k)).1
    have h2 := (hA q).inter (trace_meas he₂ (fun k => (hfE k).2.2) hch s).compl
    convert h2 using 1
    ext k
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨h3, ?_⟩
      have h5 : u k = radialTip (Y (f k)).W q := ite_eq_left h3
      show localCoord ((e₁ k).inv 1) (cis (rot p v (f k)) * u k) ∉ (e₂ k).trace s
      rw [h5]; exact h4
    · rintro ⟨h3, h4⟩
      refine ⟨h3, ?_⟩
      have h5 : u k = radialTip (Y (f k)).W q := ite_eq_left h3
      have h6 : localCoord ((e₁ k).inv 1) (cis (rot p v (f k)) * u k) ∉ (e₂ k).trace s := h4
      rw [h5] at h6; exact h6
  refine ⟨fun k => clk p v Y (f k) t, measurable_of_Ioi fun s => ?_, hfe.mono fun k hk => by show _ = clk p v Y (f k) t; rw [hk]⟩
  have h : (fun k => clk p v Y (f k) t) ⁻¹' Ioi s = ⋃ q ∈ d, {k | (0 < q ∧ q < t)} ∩
      {k | radialTip (Y (f k)).W q ∈ D \ {0} ∧ chart p v (f k) (radialTip (Y (f k)).W q) ∉ (e₂ k).trace s} := by
    ext k
    rw [mem_preimage, mem_Ioi, later_iff (hfE k).1.gen (hfE k).1.marked.1.1 (Gd.clock (hfE k)) (hfE k).2.2 hd ht s]
    simp only [mem_iUnion, exists_prop]
    rfl
  rw [h]
  exact MeasurableSet.biUnion hdc fun q _ => (MeasurableSet.const _).inter (hB q s)

end IGBlueprint.Lib.N79_1Fsp
