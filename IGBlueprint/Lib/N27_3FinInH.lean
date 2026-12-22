import IGBlueprint.Lib.N27_3FinEdge
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N2_4
import IGBlueprint.Lib.N27_1FinAtm
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N15_6

/-!
# Node 27.3: the edge curves of a clear nest stay in the open half-plane

`Clr o N`: the outer cap of the nest contains no mark of the opening except the tip. `model_inH`: then the
curves of the model experiment meet the real line at the origin only. `cont_tm`: continuity of the additive
term of the interior test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N27_1Fin (phys Clear)
open IGBlueprint.Lib.N25_6Fin (dbl prof)

/-- Only the tip is a mark on the base of the outer cap. -/
def Clr (w : Word) (N : Nest) : Prop := ∃ c > 0, Clear w c ∧ ∀ x ∈ N.outer.flat, |x| < c

/-- The curve meets the real line at the origin only. -/
def Up (c : Curve) : Prop := ∀ y ∈ c.trace, ∃ z ∈ insert 0 (H : Set ℂ), y = pt z

/-- One far mark without weight. -/
def farWord (c : ℝ) : Word := .one .right c 0

theorem far_clear (c : ℝ) : Clear (farWord c) c := by
  constructor
  · intro i; exact i.elim0
  · intro i
    have h : ∀ p ∈ (farWord c).right, c ≤ p.1 := fun p hp => by
      have : p = (c, 0) := List.mem_singleton.1 hp
      rw [this]
    exact h _ (List.get_mem (farWord c).right i)

/-- Almost sure properties move along almost everywhere measurable maps of standard Borel spaces. -/
theorem ae_map_ae {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Y}
    (hf : AEMeasurable f μ) {p : Y → Prop} (h : ∀ᵐ ω ∂μ, p (f ω)) : ∀ᵐ y ∂μ.map f, p y := by
  rw [Measure.map_congr hf.ae_eq_mk]
  refine ae_map_of_ae hf.measurable_mk ?_
  filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
  rw [← h2]; exact h1

theorem up_segment {N : Nest} (hN : N.valid) {w : Word} (hA : (⟨w, id, fun _ => 0⟩ : Launch).valid N) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) (hr : c.realTrace = {0}) :
    Up ((⟨w, id, fun _ => 0⟩ : Launch).segment N c) := by
  set d := c.through ((id : SphereMap) '' N.inner.edge.trace) with hd
  have h1 : d.trace ⊆ (id : SphereMap) '' closure (onSphere N.inner.inside) :=
    N4_1.segment_trace_subset hN hA h0 hc
  rw [image_id] at h1
  have hsub : closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) := N4_1.closure_inner_subset hN
  have h2 : (⟨w, id, fun _ => 0⟩ : Launch).segment N c = d := by
    show Curve.ofFun (InverseOn (id : SphereMap) (closure (onSphere N.outer.inside)) ∘ d.run) = d
    have e : Curve.ofFun d.run = d := by
      rw [N17_2Chart.ofFun_eq (p := d.rep) fun u => (N17_2Chart.run_coe d u).symm]
      exact N17_2Chart.ofRaw_rep d
    refine Eq.trans (N23_1Fin.ofFun_congr fun u => ?_) e
    have h3 : d.run u ∈ closure (onSphere N.outer.inside) := hsub (h1 ⟨u, u.2, rfl⟩)
    exact (Classical.epsilon_spec (p := fun x => x ∈ closure (onSphere N.outer.inside) ∧ (id : SphereMap) x = d.run u)
      ⟨_, h3, rfl⟩).2
  rw [h2]
  intro y hy
  have h4 := h1 hy
  have hpole : y ≠ pole := fun h => hN.1.2.2.2.2.2.2.2 (h ▸ h4)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpole
  refine ⟨z, ?_, rfl⟩
  have h5 : 0 ≤ z.im := N25_6Fin.clos_im hN.1 h4
  rcases eq_or_lt_of_le h5 with h6 | h6
  · obtain ⟨t, ht, he⟩ := N4_1.trace_through_subset c _ hy
    have h7 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h6)
    have h8 : z.re ∈ c.realTrace := by
      show realPt z.re ∈ c.trace
      refine ⟨t, ⟨ht.1, ht.2.trans (N4_1.firstTime_mem c _).2⟩, ?_⟩
      rw [he]; show _ = pt _; rw [h7]; rfl
    rw [hr, mem_singleton_iff] at h8
    refine Or.inl ?_
    rw [← h7, h8]; simp
  · exact Or.inr h6

theorem word_ready {o : Opening} (hv : o.valid) {c : ℝ} (hc : 0 < c) (h : Clear o.word c) : o.word.ready :=
  N27_1Fin.Clear.ready (N24_1Fin.word_ordered o (lt_trans (by linarith [hv.2.1]) hv.2.2.1) hv.2.2.2.1 hv.1.1) hc h

theorem model_inH {k : ℝ} (hk : flowing k) {o : Opening} {N : Nest} (hu : o.usable N) (hc : Clr o.word N) :
    ∀ᵐ x ∂(o.model.experiment N k), Up x.1 := by
  obtain ⟨c, hc0, hcl, hfl⟩ := hc
  have hN := hu.2.1
  have hr1 := word_ready hu.1 hc0 hcl
  have hord : (farWord c).ordered := N2_4.ordered_one hc0.le
  have hr2 : (farWord c).ready := N27_1Fin.Clear.ready hord hc0 (far_clear c)
  have hv1 : o.model.valid N := N5_2L.launch_valid_id hN hr1
  have hv2 : (⟨farWord c, id, fun _ => 0⟩ : Launch).valid N := N5_2L.launch_valid_id hN hr2
  have hm : o.model.matchesOn N k ⟨farWord c, id, fun _ => 0⟩ := by
    intro x hx
    have h1 : |x| < c := hfl x (Ioo_subset_Icc_self hx)
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => ?_⟩
    · show x ∈ o.word.marks ↔ x ∈ (farWord c).marks
      rw [hcl.marks h1, (far_clear c).marks h1]
    · show o.word.heights k x = (farWord c).heights k x
      rw [hcl.heights k h1, (far_clear c).heights k h1]
  obtain ⟨heq, -⟩ := (N4_1Final.n4_1 k hk.1).1 N _ _ hN hv1 hv2 hm
  refine heq.1.ae_le ?_
  have hpr : IsProbabilityMeasure (paired k (farWord c)) := by
    have : IsProbabilityMeasure (coupled k (farWord c)) := by
      obtain ⟨e, X, h, ⟨_, ⟨F, B, hP, -⟩, -⟩, hm, hlaw⟩ := N37_3.coupled_spec hk.1 hord
      rw [← hlaw]
      exact (Measure.isProbabilityMeasure_map_iff hm).2 hP
    exact (Measure.isProbabilityMeasure_map_iff (N37_3.aemeasurable_pathPair hk.1 hord)).2 inferInstance
  refine ae_map_ae (N4_1.experiment_aemeasurable hN hv2 hk.1) ?_
  have h3 := ((N23_1Fin.n23_1 ⟨k, 0, 0⟩ ⟨hk.1, by norm_num⟩ (hk.2.trans_le (by norm_num))).2.2.1 .right c
    (Or.inr (by show 0 < (1 : ℝ) * c; linarith))).1
  have h4 : ∀ᵐ x ∂paired k (farWord c), x.1.realTrace = {0} := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => c.realTrace = {0}) ?_
    rw [N15_6.paired_fst hk.1 hord]
    exact h3.mono fun c hc => hc.2 (by show k / 2 - 2 ≤ 0; have := hk.2; linarith)
  filter_upwards [h4, N4_1.ae_paired_geom hk.1 hord] with x h5 h6
  exact up_segment hN hv2 h6.1 h6.2 h5

end IGBlueprint.Lib.N27_3Fin
