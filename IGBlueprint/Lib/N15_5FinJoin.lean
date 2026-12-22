import IGBlueprint.Lib.N3_2Join
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N15_3Side
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N6_4FinFollow

/-!
# Node 15.5: a path read in the single pocket of a free side

* `Open s c`: `c` is a simple half-plane chord off the open ray of the side `s`;
* `join s (c,y)`: the path `y` read in the normalized chart of the pocket of `c` on the side `s`, a Borel
  function of the pair (`measurable_join`), with `join_eq`;
* `holder_join`: on a free side the resampling law is the law of `join s (c,·)`;
* **`join_mirror`**: the reflection of the half-plane exchanges the two sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N3_2

section Join

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A simple chord off the open ray of the side `s`. -/
def Open (s : Side) (c : Curve) : Prop := c.Simple ∧ halfChord c ∧ Disjoint c.realTrace s.ray

def join (s : Side) (x : Curve × Curve) : Curve :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart (wallChart s x.1)) else default

theorem join_eq {s : Side} {c y : Curve} {p : Pocket} (hp : N9_8.ispec c s.sign p)
    (hy : halfChord y) : join s (c, y) = y.map p.chart := by
  simp only [join, ite_eq_left hy.2.2, wall_eq hp]

theorem measurable_join (s : Side) : Measurable (join s) := by
  let E := {x : Curve × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont (wallChart s x.val.1))
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict (join s) = Curve.ofRaw ∘ r := by
      funext x
      change join s x.val = _
      rw [join, ite_eq_left (show x.val.2.trace ⊆ closure half from x.2),
        N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t, x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => wallChart s x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (((measurable_wallChart _).comp measurable_subtype_coe.fst).prodMk hz)
  · have he : Eᶜ.domRestrict (join s) = fun _ => default :=
      funext fun x => ite_eq_right x.2
    rw [he]; exact measurable_const

end Join

variable {s : Side} {c y : Curve} {p : Pocket} {k a b : ℝ}

theorem sign_mem (s : Side) : s.sign ∈ s.ray := by
  change 0 < s.sign * s.sign
  rw [N6_6.sign_mul_self]; norm_num

theorem Open.exists_spec (hc : Open s c) : ∃ p, N9_8.ispec c s.sign p :=
  N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2
    fun h => Set.disjoint_left.1 hc.2.2 h (sign_mem s)

theorem Open.spec (hc : Open s c) : N9_8.ispec c s.sign (incident c s.sign) :=
  N9_8.incident_spec hc.exists_spec

theorem spec_side (hp : N9_8.ispec c s.sign p) : p.side = s :=
  N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by rw [N6_6.sign_mul_self]; norm_num)

/-- **The resampling law on a free side.** -/
theorem holder_join (hk : ordinary k) (ha : -2 < s.select a b) (hb : -2 < s.select b a) {w : Word}
    (hw : ∀ r, 0 ≤ r → w.cum s r = a) (hc : Open s c) {P : Measure Curve}
    (hl : HolderLaw k w s b c P) :
    P = (adjLaw k (s.select a b) (s.select b a)).map (fun y => join s (c, y)) := by
  set p := incident c s.sign with hpdef
  have hp : N9_8.ispec c s.sign p := hc.spec
  have hs := spec_side hp
  have hfl := N14_1.first_last hc.1 hc.2.1.1 hc.2.1.2.1 hp.1 (by rw [hs]; exact hc.2.2)
  have hcomp : (fun y => (p.branch y).map p.chart) =ᵐ[P] id := by
    filter_upwards [hl.2.1] with y hy
    exact N14_1.map_branch hp.1 hfl hc.2.1.1 hc.2.1.2.1 hy.2.1 hy.1.1 hy.1.2.1
      (hy.2.2.2.1 p hp.1 hs)
  obtain ⟨v, hv, h⟩ := hl.2.2.1 p hp.1 hs
  have he := branch_adjacent hk.1 (a := a) (fun r hr => by rw [hs]; exact hw r hr) hv
  rw [hs] at he
  rw [he] at h
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (P.map p.branch) := by
    rw [h.2]
    exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.1.2.2.2.2.1.1.1.2
      (ae_trace hk.1 (ordered_adj _ _))
  have e1 : P = inChart p.chart (adjLaw k (s.select a b) (s.select b a)) := by
    rw [inChart, ← h.2, AEMeasurable.map_map_of_aemeasurable hm h.1]
    exact ((Measure.map_congr hcomp).trans Measure.map_id).symm
  refine e1.trans (Measure.map_congr ?_)
  filter_upwards [good_adjacent hk ha hb] with y hy
  exact (join_eq hp hy.2).symm

/-! ### The reflection -/

theorem mirror_upper {z : ℂ} (hz : z ∈ H) : -conj z ∈ H := by
  have h : 0 < z.im := hz
  change 0 < (-conj z).im
  simpa using h

theorem mirror_ray {t : ℝ} (ht : t ∈ s.opp.ray) : -t ∈ s.ray := by
  change 0 < s.opp.sign * t at ht
  change 0 < s.sign * -t
  rw [N6_6.opp_sign] at ht
  linarith

theorem trace_mirror (c : Curve) : (c.map mirror).trace = mirror '' c.trace :=
  N6_3Fin.map_trace_of continuous_mirror c

theorem mirror_trace_iff {z : Sph} : mirror z ∈ (c.map mirror).trace ↔ z ∈ c.trace := by
  rw [trace_mirror]
  constructor
  · rintro ⟨x, hx, e⟩
    exact N15_3S.mirror_injective e ▸ hx
  · exact fun h => ⟨z, h, rfl⟩

theorem mem_mirror_iff {z : Sph} : z ∈ (c.map mirror).trace ↔ mirror z ∈ c.trace := by
  rw [← mirror_trace_iff (c := c) (z := mirror z), N1_1.mirror_mirror]

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem fit_mirror {f : SphereMap} (h : Fit c s f) :
    Fit (c.map mirror) s.opp (mirror ∘ f ∘ mirror) := by
  have hi : InjOn (mirror ∘ f ∘ mirror) (closure half) :=
    fun _ hx _ hy he => N15_3S.mirror_injective (h.inj (mapsTo_mirror hx)
      (mapsTo_mirror hy) (N15_3S.mirror_injective he))
  refine ⟨?_, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let u : ℂ → ℂ := fun z => -conj (localCoord f (-conj z))
    have hd : DifferentiableOn ℂ u H := by
      intro z hz
      have hu := h.upper (mirror_upper hz)
      have he := h.ext.1.2.2.2.2 _ (N6_6.pt_mem_half (mirror_upper hz))
        (by rw [hu.2]; exact OnePoint.coe_ne_infty _)
      have h1 : DifferentiableAt ℂ (fun w : ℂ => localCoord f (-w)) (conj z) :=
        DifferentiableAt.comp (g := localCoord f) (conj z) he differentiableAt_id.neg
      have h2 : DifferentiableAt ℂ (conj ∘ (fun w : ℂ => localCoord f (-w)) ∘ conj) z :=
        differentiableAt_conj_conj_iff.2 h1
      exact h2.neg.differentiableWithinAt
    refine ext_of_upper hd ?_ (continuous_mirror.comp_continuousOn
      (h.ext.2.comp continuous_mirror.continuousOn mapsTo_mirror)) hi
    intro z hz
    have hu := h.upper (mirror_upper hz)
    rw [Function.comp_apply, Function.comp_apply, N1_1.mirror_pt]
    exact (congrArg mirror hu.2).trans (N1_1.mirror_pt _)
  · rintro _ ⟨w, hw, rfl⟩
    have a := h.inside (mem_image_of_mem _ ((N5_4.mirror_mem_half_iff w).2 hw))
    exact ⟨(N5_4.mirror_mem_half_iff _).2 a.1, fun hx => a.2 (mirror_trace_iff.mp hx)⟩
  · intro x hx
    rw [Function.comp_apply, Function.comp_apply, N5_4.mirror_realPt]
    have a := h.shore _ (mirror_ray hx)
    exact ⟨fun hz => a.1 ((N5_4.mirror_mem_half_iff _).1 hz),
      fun hz => a.2 (mirror_trace_iff.mp hz)⟩
  · intro x hx
    rw [Function.comp_apply, Function.comp_apply, N5_4.mirror_realPt, mirror_trace_iff]
    exact h.opposite _ (mirror_ray hx)
  · rw [Function.comp_apply, Function.comp_apply, N5_4.mirror_realPt, neg_zero,
      mirror_trace_iff]
    exact h.entry
  · rw [Function.comp_apply, Function.comp_apply, N1_1.mirror_pole, mirror_trace_iff]
    exact h.exit
  · rw [Function.comp_apply, Function.comp_apply, N5_4.mirror_realPt, N6_6.opp_sign, neg_neg,
      h.mark, N5_4.mirror_realPt]

theorem half_mirror (hy : halfChord y) : halfChord (y.map mirror) := by
  refine ⟨(N6_3Fin.map_start_of continuous_mirror y).trans ?_,
    (N6_3Fin.map_finish_of continuous_mirror y).trans ?_, ?_⟩
  · rw [show y.start = pt 0 from hy.1, N5_4.mirror_pt_zero]
  · rw [show y.finish = pole from hy.2.1, N1_1.mirror_pole]
  · rw [trace_mirror]
    exact (mapsTo_mirror.mono_left hy.2.2).image_subset

theorem Open.mirror (hc : Open s c) : Open s.opp (c.map mirror) := by
  refine ⟨N6_4Fin.simple_map_on hc.1 hc.2.1.2.2 continuous_mirror.continuousOn
    N15_3S.mirror_injective.injOn, half_mirror hc.2.1, Set.disjoint_left.2 fun t ht hr => ?_⟩
  refine Set.disjoint_left.1 hc.2.2 ?_ (mirror_ray hr)
  change realPt (-t) ∈ c.trace
  rw [← N5_4.mirror_realPt]
  exact mem_mirror_iff.1 ht

/-- **The reflection exchanges the two sides.** -/
theorem join_mirror (hc : Open s c) (hy : halfChord y) :
    (join s (c, y)).map mirror = join s.opp (c.map mirror, y.map mirror) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hp := hc.spec.1.2.2.2.2.1.1.1.2
  have hq := hc.mirror.spec.1.2.2.2.2.1.1.1.2
  rw [join_eq hc.spec hy, join_eq hc.mirror.spec (half_mirror hy),
    N17_2Chart.map_map hK isCompact_univ hy.2.2 hp (mapsTo_univ _ _) continuous_mirror.continuousOn,
    N17_2Chart.map_map hK hK hy.2.2 continuous_mirror.continuousOn mapsTo_mirror hq]
  refine N17_2Chart.map_congr hy.2.2 ?_
  intro z hz
  have e := (wallChart_and_fit hc.mirror.spec).2.unique (fit_mirror (wallChart_and_fit hc.spec).2)
    (mapsTo_mirror hz)
  simp only [Function.comp_apply, N1_1.mirror_mirror] at e
  exact e.symm

end IGBlueprint.Lib.N15_5Fin
