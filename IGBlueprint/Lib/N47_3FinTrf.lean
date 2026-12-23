import IGBlueprint.Lib.N47_3FinFst

/-!
# Node 47.3: the first visit of a stopped tip, at the tip of a slit

`slit_first`: the chord from the tip of the slit of an available candidate visits every interior stopped tip of a strict plan which starts there, and
up to this visit it is the chord of the new tip. This is `first_fixed`, read at the tip (`inv_transferL`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {K : ℝ} {V : BoundaryPlan}

/-- What node 42.2 says about one stage of a run. -/
def Tip (K : ℝ) (b : Steps) (g : HField) (x : Outward) : Prop :=
  (N47_2Fin.tipChord x K).finish = pole ∧ (N47_2Fin.tipChord x K).trace ⊆ closure half ∧
    First (crd K b g) (x.state.past.map exchange) ((N47_2Fin.tipChord x K).map (exchange ∘ x.state.chart ∘ exchange))

/-- A curve, cut off if it leaves the closed half-plane. -/
def clip (c : Curve) : Curve := if c.trace ⊆ closure half then c else Curve.const (pt 0)

theorem measurable_clip : Measurable clip := Measurable.ite N12_1Fin.measurableSet_sub measurable_id measurable_const

theorem clip_sub (c : Curve) : (clip c).trace ⊆ closure half := by
  unfold clip
  split_ifs with h
  · exact h
  · intro x hx; rw [N47_2Fin.Pie.const_eq hx]; exact N1_1.pt_mem_cl (by simp)

theorem last_append {l r : WordLog} (hr : l.length < (l ++ r).length) : (l ++ r).getLast? = r.getLast? := by
  have : r ≠ [] := fun h => by rw [h, List.append_nil] at hr; exact lt_irrefl _ hr
  rw [List.getLast?_append_of_ne_nil _ this]

theorem after_strict (hV : V.strict) (l : WordLog) : (after V l).strict := ⟨after_valid hV.1 l, fun i hi => by
  obtain ⟨j, hj, rfl⟩ := mem_after hi; exact hV.2 j hj⟩

theorem strict_abs (hV : V.strict) : ∀ i ∈ V, |i.θ| ≤ π / 2 := fun i hi => abs_le.2 ⟨(hV.2 i hi).1.le, (hV.2 i hi).2.le⟩

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward}

theorem aem_ite {X : Type} [MeasurableSpace X] {p : Ω → Prop} [DecidablePred p] (hp : NullMeasurableSet {ω | p ω} Q) {f g : Ω → X}
    (hf : AEMeasurable f Q) (hg : AEMeasurable g Q) : AEMeasurable (fun ω => if p ω then f ω else g ω) Q := by
  classical
  obtain ⟨t, -, ht, hte⟩ := hp.exists_measurable_superset_ae_eq
  refine ⟨fun ω => if ω ∈ t then hf.mk f ω else hg.mk g ω, Measurable.ite ht hf.measurable_mk hg.measurable_mk, ?_⟩
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, hte.mem_iff] with ω e1 e2 e3
  rw [e1, e2]
  exact if_congr e3.symm rfl rfl

theorem aem_word (hK : 4 < K) (h : MO c Q) : AEMeasurable (fun ω => (c ω).tipWord K) Q := by
  have h1 := (N47_2Fin.Wal.measurable_inner hK).comp_aemeasurable (h.w.prodMk h.last)
  refine h1.congr (Eventually.of_forall fun ω => ?_)
  show (tipSteps (dual K) (c ω).state.w (c ω).state.last).innerWord K = ((c ω).stepMean (dual K)).innerWord K
  rw [stepMean_eq]

/-- The chord of the tip, with the field of a live state. -/
def tcg (K : ℝ) (x : Outward) : Curve := jointGraph ((K, x.tipWord K), signedIn (dual K) (gfld x))

theorem tcg_live {x : Outward} (h : x.state.done = false) : tcg K x = N47_2Fin.tipChord x K := by
  unfold tcg; rw [gfld_live h]; rfl

theorem aem_tcg (hK : 4 < K) (h : MO c Q) : AEMeasurable (fun ω => tcg K (c ω)) Q :=
  N47_2Fin.Wal.jointGraph_spec.1.comp_aemeasurable
    ((aemeasurable_const.prodMk (aem_word hK h)).prodMk ((N48_1Fin.meas_in _).comp_aemeasurable h.fld))

theorem null_tip (h : MO c Q) : NullMeasurableSet {ω | (c ω).insideTip} Q :=
  ((N43_3Fin.measurable_finish.comp_aemeasurable h.past).prodMk h.log).nullMeasurableSet_preimage meas_tipSet

theorem null_ended (h : MO c Q) : NullMeasurableSet {ω | (c ω).ended V} Q := by
  have h1 : NullMeasurableSet {ω | (c ω).state.done = true} Q := h.done.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : NullMeasurableSet {ω | V.length ≤ (c ω).index} Q := h.idx.nullMeasurableSet_preimage measurableSet_Ici
  exact h1.union h2

/-- The condition on two states is measurable. -/
theorem null_first {y : Ω → Outward} (hK : 4 < K) (h : MO c Q) (hy : MO y Q) (hp : ∀ᵐ ω ∂Q, (y ω).state.past.trace ⊆ closure half)
    (hc : ∀ᵐ ω ∂Q, (y ω).state.done = false → ContinuousOn (y ω).state.chart (closure half) ∧ MapsTo (y ω).state.chart (closure half) (closure half)) :
    NullMeasurableSet {ω | (tcg K (y ω)).finish = pole ∧ (tcg K (y ω)).trace ⊆ closure half ∧
      First (tcg K (c ω)) ((y ω).state.past.map exchange)
        ((clip (tcg K (y ω))).map (if (y ω).state.done = false then exchange ∘ (y ω).state.chart ∘ exchange else id))} Q := by
  have h1 := aem_tcg hK hy
  have h2 := aem_tcg hK h
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hexm := N17_2Raw.mapsTo_exchange
  have h3 : AEMeasurable (fun ω => (y ω).state.past.map exchange) Q :=
    aemeasurable_mapCurve (Eventually.of_forall fun _ => hex) (fun _ _ => aemeasurable_const) hy.past hp
  have h4 : AEMeasurable (fun ω => (clip (tcg K (y ω))).map (if (y ω).state.done = false then exchange ∘ (y ω).state.chart ∘ exchange else id)) Q := by
    refine aemeasurable_mapCurve ?_ (fun p hp => ?_) (measurable_clip.comp_aemeasurable h1) (Eventually.of_forall fun _ => clip_sub _)
    · filter_upwards [hc] with ω e1
      split_ifs with e2
      · exact hex.comp ((e1 e2).1.comp hex hexm) fun z hz => (e1 e2).2 (hexm hz)
      · exact continuousOn_id
    · have e1 : NullMeasurableSet {ω | (y ω).state.done = false} Q := hy.done.nullMeasurableSet_preimage (measurableSet_singleton false)
      have e2 := (N17_2Rev.continuous_exchange.measurable).comp_aemeasurable (hy.chart (exchange p) (hexm hp))
      refine (aem_ite e1 e2 (aemeasurable_const (b := p))).congr (Eventually.of_forall fun ω => ?_)
      show (if (y ω).state.done = false then _ else p) = (if (y ω).state.done = false then _ else id) p
      split_ifs <;> rfl
  refine (h1.nullMeasurableSet_preimage ((N43_3Fin.measurable_finish (measurableSet_singleton pole)))).inter
    ((h1.nullMeasurableSet_preimage N12_1Fin.measurableSet_sub).inter ?_)
  exact (h2.prodMk (h3.prodMk h4)).nullMeasurableSet_preimage measurable_first

end Meas

/-- A condition on the live samples, from one which is measurable under the restricted measure. -/
theorem null_live {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L S : Set Ω} {p : Ω → Prop} (hL : NullMeasurableSet L P)
    (hS : NullMeasurableSet S (P.restrict L)) (h : ∀ᵐ ω ∂P, ω ∈ L → (ω ∈ S ↔ p ω)) : NullMeasurableSet {ω | ω ∈ L → p ω} P := by
  obtain ⟨t, -, ht, hte⟩ := hS.exists_measurable_superset_ae_eq
  have h2 : ∀ᵐ ω ∂P, ω ∈ L → (ω ∈ t ↔ ω ∈ S) := (ae_restrict_iff'₀ hL).1 hte.mem_iff
  refine (hL.compl.union ht.nullMeasurableSet).congr ?_
  filter_upwards [h2, h] with ω e1 e2
  refine propext ?_
  show (ω ∈ Lᶜ ∨ ω ∈ t) ↔ (ω ∈ L → p ω)
  by_cases e : ω ∈ L
  · exact ⟨fun e3 _ => (e2 e).1 ((e1 e).1 (e3.resolve_left fun e4 => e4 e)), fun e3 => Or.inr ((e1 e).2 ((e2 e).2 (e3 e)))⟩
  · exact ⟨fun _ e3 => absurd e3 e, fun _ => Or.inl e⟩

theorem inside_pre {l : WordLog} {x : Outward} : (pre l x).insideTip ∧ l.length < (l ++ x.log).length ↔ x.insideTip := by
  unfold Outward.insideTip pre
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [last_append h3] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, e, h2, h3⟩
    have h4 : l.length < (l ++ x.log).length := by
      rw [List.length_append]
      have : x.log ≠ [] := fun h => by rw [h] at h2; simp at h2
      have := List.length_pos_iff.2 this
      omega
    exact ⟨⟨h1, e, by rw [last_append h4]; exact h2, h3⟩, h4⟩

theorem live_of_inside {k : ℝ} {b : Steps} {v : BoundaryPlan} {x : Outward} (h : St k b v x) (hi : x.insideTip) : x.state.done = false := by
  by_contra hn
  have h1 := h.dead (by simpa using hn)
  have h2 : x.state.past.finish ∈ half := hi.1
  rw [h1] at h2
  obtain ⟨z, -, hz⟩ := h2
  exact OnePoint.coe_ne_infty _ hz

/-- **The first visits in the field of the slit.** -/
theorem law_first (h42 : Open42_2) (hK : 4 < K) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) (hV : V.strict) (m : ℕ) :
    ∀ᵐ h ∂(cb d K w).law, let c := Outward.result (dual K) (cb d K w) d.plan h
      c.state.done = false → let x := runOf (dual K) (after V c.log) c m
        x.ended (after V c.log) → x.insideTip → Tip K (c.stepMean (dual K)) c.state.h x := by
  have hk := dual_flowing hK
  have hb := cb_valid d K w
  have hP' : IsProbabilityMeasure ((d.profile K w).moved d.x).law := prob_law hk hb
  have hP : IsProbabilityMeasure (cb d K w).law := hP'
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permits hK hw hd
  have hGV := slit_permitsV hK hw hd hV.1 (strict_abs hV)
  have hr := inv_runL hk hV.1 hI hGV m
  have hE := inv_live hI
  set P := (cb d K w).law with hPd
  set c : HField → Outward := fun h => Outward.result (dual K) (cb d K w) d.plan h with hc
  refine inv_transferL (c := c) (G := fun b' => b'.permits (dual K) tipPlan)
    (q := fun l b' g => (Outward.atStage (dual K) b' (after V l) g m).ended (after V l) → (Outward.atStage (dual K) b' (after V l) g m).insideTip →
      Tip K b' g (Outward.atStage (dual K) b' (after V l) g m)) hk.1 hI hG (fun l b' hb' hp => ?_) ?_
  · filter_upwards [first_fixed h42 hK hb' (N47_2Fin.Wal.inner_legal hK hb' hp) (after_strict hV l)] with g hg he hi
    have h1 : Outward.result (dual K) b' (after V l) g = Outward.atStage (dual K) b' (after V l) g m :=
      (atStage_ended (Nat.sInf_le he) (Nat.sInf_mem (s := {n | (Outward.atStage (dual K) b' (after V l) g n).ended (after V l)}) ⟨m, he⟩)).symm
    simp only [h1] at hg
    exact hg hi
  · -- measurability
    set Q := P.restrict {ω | (c ω).state.done = false} with hQ
    have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
    have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
    have hy : MO (fun ω => runL (dual K) V (c ω) m) Q := hr.1
    have hst : ∀ᵐ ω ∂Q, St (dual K) ((c ω).stepMean (dual K)) V (runL (dual K) V (c ω) m) := by
      filter_upwards [hac.ae_le hr.2, hlive] with ω e1 e2 using st_pre (st_after.1 (e1 e2).1)
    have hcQ : MO c Q := hI.mo.mono hac
    have hlen : NullMeasurableSet {ω | (c ω).log.length < (runL (dual K) V (c ω) m).log.length} Q :=
      (nullMeasurableSet_lt (measurable_length.comp_aemeasurable hcQ.log) (measurable_length.comp_aemeasurable hy.log))
    have hS := null_first hK hcQ hy (hst.mono fun ω h => h.tame.sub) (hst.mono fun ω h hd => ⟨(h.live hd).1.geo.cont, (h.live hd).1.geo.maps⟩)
    have hS' := (((null_ended (V := V) hy).inter ((null_tip hy).inter hlen)).compl).union hS
    refine null_live hE hS' ?_
    filter_upwards [hr.2] with ω hω hl
    replace hl : (c ω).state.done = false := hl
    have hst := (hω hl).1
    set x := runOf (dual K) (after V (c ω).log) (c ω) m with hx
    have hxy : runL (dual K) V (c ω) m = pre (c ω).log x := rfl
    have hT : (runL (dual K) V (c ω) m).ended V ∧ (runL (dual K) V (c ω) m).insideTip ∧
        (c ω).log.length < (runL (dual K) V (c ω) m).log.length ↔ x.ended (after V (c ω).log) ∧ x.insideTip := by
      rw [hxy, pre_ended]
      exact and_congr_right fun _ => inside_pre
    have hF : x.insideTip → (((tcg K (runL (dual K) V (c ω) m)).finish = pole ∧ (tcg K (runL (dual K) V (c ω) m)).trace ⊆ closure half ∧
      First (tcg K (c ω)) ((runL (dual K) V (c ω) m).state.past.map exchange)
        ((clip (tcg K (runL (dual K) V (c ω) m))).map (if (runL (dual K) V (c ω) m).state.done = false then
          exchange ∘ (runL (dual K) V (c ω) m).state.chart ∘ exchange else id))) ↔ Tip K ((c ω).stepMean (dual K)) (c ω).state.h x) := fun hi => by
      have hxl : x.state.done = false := live_of_inside hst hi
      have e1 : tcg K (runL (dual K) V (c ω) m) = N47_2Fin.tipChord x K := tcg_live (x := runL (dual K) V (c ω) m) hxl
      have e2 : tcg K (c ω) = crd K ((c ω).stepMean (dual K)) (c ω).state.h := tcg_live hl
      rw [e1, e2, ite_eq_left (show (runL (dual K) V (c ω) m).state.done = false from hxl)]
      unfold Tip
      refine and_congr_right fun _ => and_congr_right fun h3 => ?_
      rw [show clip (N47_2Fin.tipChord x K) = N47_2Fin.tipChord x K from ite_eq_left h3]
      exact Iff.rfl
    constructor
    · rintro (h1 | h1) h2 h3
      · exact absurd (hT.2 ⟨h2, h3⟩) h1
      · exact (hF h3).1 h1
    · intro h1
      by_cases h2 : x.ended (after V (c ω).log) ∧ x.insideTip
      · exact Or.inr ((hF h2.2).2 (h1 h2.1 h2.2))
      · exact Or.inl fun h3 => h2 (hT.1 h3)

/-- **The first visits at the tip of the slit of an available candidate.** -/
theorem slit_first (h42 : Open42_2) (hK : 4 < K) {w : Word} (hw : w.branching K) {d : Candidate} (hd : d.valid K w) (hV : V.strict) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ m, (runOf (dual K) (after V (d.slit K w g).log) (d.slit K w g) m).ended (after V (d.slit K w g).log) →
      (runOf (dual K) (after V (d.slit K w g).log) (d.slit K w g) m).insideTip →
        Tip K ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h (runOf (dual K) (after V (d.slit K w g).log) (d.slit K w g) m) := by
  have h1 := ae_all_iff.2 fun m => law_first h42 hK hw hd hV m
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha m
  exact a1 m (live_of_available (K := K) (w := w) a2 ha)

end IGBlueprint.Lib.N47_3Fin
