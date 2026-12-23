import IGBlueprint.Lib.N77_3FinLight
import IGBlueprint.Lib.N77_3FinDom
import IGBlueprint.Lib.N77_3FinDefs
import IGBlueprint.Lib.N77_3FinFirstBar
import IGBlueprint.Lib.N12_1FinNear
import IGBlueprint.Lib.N43_4FinSbp

/-!
# Node 77.3: the comparison on a ribbon

`Rel q z M`: off the paths of `z`, the law `M` has the null events of the chord without weights in the domain of `z`.
`rel_compares`: such a law has the null events of the reference law on every ribbon which is a full neighborhood of both
tips, and it is close to the model path with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine)
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj map_facts)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The union of the two retained paths. -/
def kept (z : Curve × Curve) : Set Sph := z.1.trace ∪ z.2.trace

/-- `ψ` is a chart of the component of the complement of the retained paths which has both tips on its boundary. -/
structure Dom (z : Curve × Curve) (ψ : SphereMap) : Prop where
  fine : Fine ψ
  comp : IsComp (half \ kept z) (ψ '' half)
  zero : ψ (pt 0) = z.1.finish
  inf : ψ pole = z.2.finish

/-- Off the paths of `z`, the law `M` has the null events of the chord without weights in the domain of `z`. -/
def Rel (q : ℝ) (z : Curve × Curve) (M : Measure Curve) : Prop :=
  ∃ ψ, Dom z ψ ∧ (∀ᵐ m ∂M, Disjoint m.openTrace (kept z)) ∧
    Equivalent (M.restrict {m | m.openTrace ⊆ half}) (inChart ψ (chordal q .bare))

namespace Sup

/-- The paths with interior in an open set are measurable. -/
theorem meas_open {O : Set Sph} (hO : IsOpen O) : MeasurableSet {c : Curve | c.openTrace ⊆ O} := by
  have e : {c : Curve | c.openTrace ⊆ O} = ⋂ n : ℕ, {c : Curve | Disjoint
      (c.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).trace Oᶜ} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) < 1 / 2 := fun n =>
      ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
    have ht : ∀ n : ℕ, (c.part (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))).trace =
        c.run '' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := fun n =>
      N15_1.trace_part c (hn n).1.le (by linarith [(hn n).2]) (by linarith [(hn n).1])
    constructor
    · intro h n
      rw [ht]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ h1
      exact h1 (h ⟨s, ⟨(hn n).1.trans_le hs.1, by linarith [hs.2, (hn n).1]⟩, rfl⟩)
    · rintro h _ ⟨s, hs, rfl⟩
      obtain ⟨n, h1⟩ := exists_nat_one_div_lt (lt_min hs.1 (sub_pos.2 hs.2))
      have h2 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 := h n
      rw [ht] at h3
      exact not_not.1 (disjoint_left.1 h3 ⟨s, ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩, rfl⟩)
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  exact (N43_4Fin.measurable_partAt _ _) (N10_3Fin.isOpen_miss hO.isClosed_compl).measurableSet

theorem kept_closed (z : Curve × Curve) : IsClosed (kept z) :=
  ((isCompact_Icc.image (N17_2Window.continuous_run _)).union (isCompact_Icc.image (N17_2Window.continuous_run _))).isClosed

theorem bare_total (s : Side) : Word.bare.total s = 0 := by
  rw [total_list]; cases s <;> rfl

variable {ψ : SphereMap} {q : ℝ}

/-- The image of a middle path. -/
theorem open_map (hψ : Fine ψ) {c : Curve} (hc : Middle c) :
    (c.map ψ).Simple ∧ (c.map ψ).start = ψ (pt 0) ∧ (c.map ψ).finish = ψ pole ∧ (c.map ψ).openTrace = ψ '' c.openTrace := by
  obtain ⟨h0, h1, h2⟩ := map_facts hc.1.2.2 hψ.cont
  have hk := N13_1Fin.middle_kor hc
  have hs : (c.map ψ).Simple := N9_3Fin.simple_map' (isCompact_Icc.image (N17_2Window.continuous_run c)) hc.2.1
    subset_rfl (hψ.cont.mono hc.1.2.2) fun x hx y hy e => hψ.sg x (hc.1.2.2 hx) y (hk hy) e
  refine ⟨hs, by rw [h0, hc.1.1], by rw [h1, hc.1.2.1], ?_⟩
  rw [N9_3Fin.openTrace_simple hs, N9_3Fin.openTrace_simple hc.2.1, h0, h1, h2]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    exact ⟨z, ⟨hz, fun h => hn (h.imp (fun h => by rw [h]) fun h => by rw [mem_singleton_iff.1 h]; rfl)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, fun h => hn (h.imp (fun h => ?_) fun h => ?_)⟩
    · exact hψ.sg z (hc.1.2.2 hz) _ (hc.1.1 ▸ N13_1Fin.kor_zero) h
    · exact hψ.sg z (hc.1.2.2 hz) _ (hc.1.2.1 ▸ N13_1Fin.kor_pole) h

/-- **The coordinate change between the domain and the ribbon.** -/
theorem exists_inner {B : Ribbon} (hB : B.valid) {z : Curve × Curve} (ht : tipFull B (kept z))
    (h0 : B.entry = z.1.finish) (h1 : B.exit = z.2.finish) (ho : B.outer ⊆ half \ kept z) (hD : Dom z ψ) :
    B.outer ⊆ ψ '' half ∧ ∃ φ, Inner φ ∧ ∀ p ∈ closure half, ψ (φ p) = B.chart p := by
  obtain ⟨hψ, hcomp, e0, e1⟩ := hD
  obtain ⟨hch, hin, -, -⟩ := hB
  have hih : ψ '' half ⊆ half \ kept z := by
    obtain ⟨p, -, e⟩ := hcomp
    rw [e]; exact connectedComponentIn_subset _ _
  have hχi : B.chart '' half = B.outer := hch.1.1.2.2.1.image_eq
  have hU : pole ∉ B.outer := fun h => N17_2Comp.pole_not_mem_half (ho h).1
  have hχ : Sem B.chart := by
    refine ⟨hch.1.2, hch.1.1.2.2.1.injOn, fun p hp => (ho (hch.1.1.2.2.1.mapsTo hp)).1, fun x hx => ?_⟩
    exact (hch.1.1.2.2.2.2 x (mem_half.2 hx) fun e => hU (e ▸ hch.1.1.2.2.1.mapsTo (mem_half.2 hx))).differentiableWithinAt
  have hp : ψ pole ∉ ψ '' half := by
    rintro ⟨y, hy, e⟩
    have := hψ.sg pole pole_mem y (N13_1Fin.kor_half hy) e.symm
    exact N17_2Comp.pole_not_mem_half (this ▸ hy)
  obtain ⟨hio, -, ε, hε, hfull⟩ := ht
  have hoψ : B.outer ⊆ ψ '' half := by
    have h4 : ψ ⁻¹' sBall z.1.finish ε ∈ 𝓝[closure half] (pt 0) :=
      (hψ.cont _ pt_zero_mem).tendsto (by rw [e0]; exact N12_1Fin.ball_nhds _ hε)
    obtain ⟨O, hO, heO, hsub⟩ := mem_nhdsWithin.1 h4
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 pt_zero_mem O hO heO
    have h5 := hih ⟨y, hy, rfl⟩
    have h6 : ψ y ∈ B.outer := hin (hfull _ (.inl h0.symm) ⟨⟨hsub ⟨hyO, subset_closure hy⟩, h5.2⟩, h5.1⟩)
    have h7 : IsPreconnected B.outer := by
      rw [← hχi]
      exact N6_4Fin.half_conn.image _ (hch.1.2.mono subset_closure)
    obtain ⟨p, -, e⟩ := hcomp
    have h8 : ψ y ∈ connectedComponentIn (half \ kept z) p := e ▸ ⟨y, hy, rfl⟩
    rw [e, connectedComponentIn_eq h8]
    exact h7.subset_connectedComponentIn h6 ho
  refine ⟨hoψ, ?_⟩
  obtain ⟨φ, h2, h3⟩ := exists_factor hψ.toSem hp hχ (by rw [hχi]; exact hoψ)
  have key : ∀ y ∈ half, ψ y ∈ B.inner → y ∈ φ '' half := by
    intro y hy h4
    obtain ⟨w, hw, e⟩ := hχi.ge (hin h4)
    refine ⟨w, hw, hψ.injh (h2.up hw) hy ?_⟩
    rw [h3 w (subset_closure hw), e]
  have key2 : ∀ {e v : Sph}, e ∈ closure half → ψ e = v → v ∈ ({B.entry, B.exit} : Set Sph) →
      ∃ O, IsOpen O ∧ e ∈ O ∧ half ∩ O ⊆ φ '' half := by
    intro e v he hev hv
    have h4 : ψ ⁻¹' sBall v ε ∈ 𝓝[closure half] e := (hψ.cont e he).tendsto (by rw [hev]; exact N12_1Fin.ball_nhds v hε)
    obtain ⟨O, hO, heO, hsub⟩ := mem_nhdsWithin.1 h4
    refine ⟨O, hO, heO, fun y hy => key y hy.1 ?_⟩
    have h5 : ψ y ∈ half \ kept z := hih ⟨y, hy.1, rfl⟩
    exact hfull v hv ⟨⟨hsub ⟨hy.2, subset_closure hy.1⟩, h5.2⟩, h5.1⟩
  refine ⟨φ, ⟨h2, ?_, ?_, ?_, ?_⟩, h3⟩
  · refine hψ.sg _ (h2.maps pt_zero_mem) _ N13_1Fin.kor_zero ?_
    rw [h3 _ pt_zero_mem, hch.2.1, h0, e0]
  · refine hψ.sg _ (h2.maps pole_mem) _ N13_1Fin.kor_pole ?_
    rw [h3 _ pole_mem, hch.2.2, h1, e1]
  · obtain ⟨O, hO, heO, hsub⟩ := key2 pt_zero_mem e0 (.inl h0.symm)
    obtain ⟨ρ, hρ, h4⟩ := disk_small hO heO
    exact ⟨ρ, hρ, fun y hy => hsub ⟨hy.1, h4 hy.2⟩⟩
  · obtain ⟨O, hO, heO, hsub⟩ := key2 pole_mem e1 (.inr h1.symm)
    obtain ⟨ρ, hρ, h4⟩ := far_small hO heO
    exact ⟨ρ, hρ, fun y hy => hsub ⟨hy.1, h4 hy.2⟩⟩

end Sup

open Sup

/-- **The comparison on every full ribbon.** -/
theorem rel_compares {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) {z : Curve × Curve} {M : Measure Curve} (h : Rel q z M)
    {B : Ribbon} (hB : B.valid) (ht : tipFull B (kept z)) (h0 : B.entry = z.1.finish) (h1 : B.exit = z.2.finish)
    (ho : B.outer ⊆ half \ kept z) : compares q M B := by
  obtain ⟨ψ, hD, hdis, hac, hca⟩ := h
  obtain ⟨hψ, hcomp, e0, e1⟩ := id hD
  have hih : ψ '' half ⊆ half \ kept z := by
    obtain ⟨p, -, e⟩ := hcomp
    rw [e]; exact connectedComponentIn_subset _ _
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  obtain ⟨hoψ, φ, hφ, hfac⟩ := exists_inner hB ht h0 h1 ho hD
  obtain ⟨hch, hin, -, hfr, ms, m0, m1, mo⟩ := id hB
  have hχi : B.chart '' half = B.outer := hch.1.1.2.2.1.image_eq
  have hmid := N13_1Fin.bare_mid hk
  have hmψ : AEMeasurable (fun c : Curve => c.map ψ) (chordal q .bare) :=
    N14_1.aemeasurable_map_chordal hq.1 N1_3.ordered_bare hψ.cont
  have hmχ : AEMeasurable (fun c : Curve => c.map B.chart) (chordal q .bare) :=
    N14_1.aemeasurable_map_chordal hq.1 N1_3.ordered_bare hch.1.2
  -- the event of confined paths, without the flanks
  set C : Set Curve := {A | A.start = B.entry ∧ A.finish = B.exit ∧ A.openTrace ⊆ B.inner} with hC
  have hbs : BorelSpace Sph := ⟨rfl⟩
  have hCm : MeasurableSet C :=
    ((isClosed_singleton.measurableSet).preimage (N1_1.measurable_run 0)).inter
      (((isClosed_singleton.measurableSet).preimage (N1_1.measurable_run 1)).inter (meas_open ht.1))
  have hCB : ∀ A : Curve, Disjoint A.openTrace (kept z) → (B.confined A ↔ A ∈ C) := by
    intro A hA
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h2 p hp => ?_, fun h2 => h2.trans subset_union_left⟩
    exact (h2 hp).resolve_right fun h3 => disjoint_left.1 hA hp (ht.2.1 h3)
  have hCh : C ⊆ {m | m.openTrace ⊆ half} := fun A hA => hA.2.2.trans fun p hp => (ho (hin hp)).1
  have hfacm : ∀ c, Middle c → (c.map φ).map ψ = c.map B.chart := fun c hc => by
    rw [N17_2Chart.map_map half_compact half_compact hc.1.2.2 hφ.sem.cont hφ.sem.maps hψ.cont]
    exact N17_2Chart.map_congr hc.1.2.2 fun p hp => hfac p hp
  constructor
  · -- support
    intro ε hε
    have hm : MeasurableSet {A : Curve | B.model.fd A < ε} :=
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
    refine ⟨_, hm, subset_rfl, pos_iff_ne_zero.2 fun hz => ?_⟩
    obtain ⟨a1, a2⟩ := hψ.lift_mid ms (by rw [m0, h0, e0]) (by rw [m1, h1, e1]) ((mo.trans hin).trans hoψ)
    set a := B.model.map (InverseOn ψ (closure half))
    obtain ⟨δ, hδ, h2⟩ := map_near hψ.cont a1.1.2.2 hε
    have h3 : (M.restrict {m | m.openTrace ⊆ half}) {A : Curve | B.model.fd A < ε} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hz.le)
    have h4 := ae_of_ae_map hmψ (show ∀ᵐ A ∂inChart ψ (chordal q .bare), ¬ B.model.fd A < ε by
      rw [ae_iff]; simp only [not_not]; exact hca h3)
    have h5 : Supp q .bare := supp_tot hk hk.2 bare_ok (fun s => N13_2Fin.cum_bare s 0) bare_total
    have h6 := h5 a a1 δ hδ
    refine h6 (measure_mono_null (fun c hc => ?_) (ae_iff.1 (h4.and hmid)))
    rintro ⟨h7, h8⟩
    exact h7 (by have := h2 c h8.1.2.2 hc; rwa [a2] at this)
  · -- null events
    have hmap : ∀ c, Middle c → c.map ψ ∈ C → c.openTrace ⊆ φ '' half := by
      intro c hc h2 p hp
      have h3 : ψ p ∈ B.inner := h2.2.2 (by rw [(open_map hψ hc).2.2.2]; exact ⟨p, hp, rfl⟩)
      obtain ⟨w, hw, e⟩ := hχi.ge (hin h3)
      refine ⟨w, hw, hψ.injh (hφ.sem.up hw) (hc.2.2 hp) ?_⟩
      rw [hfac w (subset_closure hw), e]
    have href : ∀ t, MeasurableSet t → ((inChart B.chart (chordal q .bare)) (t ∩ {A | B.confined A}) = 0 ↔
        ∀ᵐ c ∂chordal q .bare, c.map B.chart ∉ t ∩ C) := by
      intro t htm
      have h2 : ∀ᵐ c ∂chordal q .bare, Disjoint (c.map B.chart).openTrace (kept z) := by
        filter_upwards [hmid, dom_fwd hk hφ hmid] with c h3 h4
        rw [← hfacm c h3, (open_map hψ h4).2.2.2]
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩
        exact (hih ⟨p, h4.2.2 hp, rfl⟩).2
      have h3 : ∀ᵐ A ∂inChart B.chart (chordal q .bare), Disjoint A.openTrace (kept z) := by
        have e : {A : Curve | Disjoint A.openTrace (kept z)} = {A : Curve | A.openTrace ⊆ (kept z)ᶜ} := by
          ext A; exact disjoint_comm.trans subset_compl_iff_disjoint_left.symm
        exact (ae_map_iff hmχ (by rw [e]; exact meas_open (kept_closed z).isOpen_compl)).2 h2
      have h4 : (inChart B.chart (chordal q .bare)) (t ∩ {A | B.confined A}) = (inChart B.chart (chordal q .bare)) (t ∩ C) := by
        refine measure_congr ?_
        filter_upwards [h3] with A hA
        exact propext (and_congr_right fun _ => hCB A hA)
      rw [h4]
      have h5 := ae_map_iff (p := fun A : Curve => A ∉ t ∩ C) hmχ (htm.inter hCm).compl
      rw [ae_iff] at h5
      simp only [not_not] at h5
      exact h5
    have hMs : ∀ t, MeasurableSet t → (M (t ∩ {A | B.confined A}) = 0 ↔ ∀ᵐ c ∂chordal q .bare, c.map ψ ∉ t ∩ C) := by
      intro t htm
      have h4 : M (t ∩ {A | B.confined A}) = M (t ∩ C) := by
        refine measure_congr ?_
        filter_upwards [hdis] with A hA
        exact propext (and_congr_right fun _ => hCB A hA)
      have h5 : M (t ∩ C) = (M.restrict {m | m.openTrace ⊆ half}) (t ∩ C) := by
        rw [Measure.restrict_apply (htm.inter hCm), inter_eq_self_of_subset_left (inter_subset_right.trans hCh)]
      have h6 := ae_map_iff (p := fun A : Curve => A ∉ t ∩ C) hmψ (htm.inter hCm).compl
      rw [ae_iff] at h6
      simp only [not_not] at h6
      rw [h4, h5]
      exact ⟨fun h => h6.1 (hca h), fun h => hac (h6.2 h)⟩
    constructor
    · refine Measure.AbsolutelyContinuous.mk fun t htm hz => ?_
      rw [Measure.restrict_apply htm, hMs t htm]
      have h2 : ∀ᵐ c ∂chordal q .bare, c.map B.chart ∉ t ∩ C := (href t htm).1 (by
        rw [← Measure.restrict_apply htm]; exact hz)
      have h3 := dom_back hk hφ (P := fun c => c.map ψ ∉ t ∩ C) (by
        filter_upwards [h2, hmid] with c h4 h5
        rwa [hfacm c h5])
      filter_upwards [h3, hmid] with c h4 h5 h6
      exact h4 (hmap c h5 h6.2) h6
    · refine Measure.AbsolutelyContinuous.mk fun t htm hz => ?_
      show (Measure.restrict (inChart B.chart (chordal q .bare)) {A | B.confined A}) t = 0
      rw [Measure.restrict_apply htm, href t htm]
      have h2 := (hMs t htm).1 (by rw [← Measure.restrict_apply htm]; exact hz)
      filter_upwards [dom_fwd hk hφ (P := fun c => c.map ψ ∉ t ∩ C) h2, hmid] with c h4 h5
      rwa [hfacm c h5] at h4

end IGBlueprint.Lib.N77_3Fin
