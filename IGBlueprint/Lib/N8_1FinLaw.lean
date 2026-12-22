import IGBlueprint.Lib.N8_1FinSum
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 8.1: from node 7.3 to the double pass

`Base`: what is used of node 7.3 (`base_of`); it gives the measurability of the double pass (`dbl_of`).
The wall seen from the pocket of a middle path is the wall moved by a homeomorphism (`inSide_eq_mv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N7_3Fin (Side1 realPt_mem sign_sq side1_incident)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The statement of node 7.3. -/
def H73 : Prop := ∀ (k : ℝ) (s : Side) (u : Wall), ordinary k → u.valid →
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)

/-! ### Reading a curve in a chart -/

/-- The image of a curve of the closed half-plane. -/
def imgB (x : BankMap × Curve) : Curve :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart x.1) else default

theorem measurable_imgB : Measurable imgB := by
  let E := {x : BankMap × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont x.val.1)
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict imgB = Curve.ofRaw ∘ r := by
      funext x
      change imgB x.val = _
      rw [imgB, ite_eq_left (show x.val.2.trace ⊆ closure half from x.2),
        N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t, x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (measurable_subtype_coe.fst.prodMk hz)
  · have he : Eᶜ.domRestrict imgB = fun _ => default := funext fun x => ite_eq_right x.2
    rw [he]
    exact measurable_const

/-! ### Walls seen from a pocket -/

theorem abs_side {s : Side} {y : ℝ} (h : 0 ≤ s.sign * y) : |y| = s.sign * y := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul] at h ⊢
    exact abs_of_nonpos (neg_nonneg.1 h)
  · simp only [Side.sign, one_mul] at h ⊢
    exact abs_of_nonneg h

/-- **The wall seen from the pocket of a middle path.** -/
theorem inSide_eq_mv {c : Curve} (hc : Middle c) (s : Side) : ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
    ∀ u : Wall, u.valid → u.inSide (incident c s.sign) = mvU T u := by
  have h1 := N9_3Fin.middle_side1 hc s.opp
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at h1
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  rw [e] at hΘ
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  refine ⟨reO s Θ.symm, by rw [reO_apply, mul_zero, h0', mul_zero], fun u hu => ?_⟩
  unfold Wall.inSide mvU mvM
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 : 0 < m.1 := ((N7_3Fin.valid_iff u).1 hu).2 m hm
  have h2 : 0 ≤ s.sign * (s.sign * m.1) := by rw [← mul_assoc, sign_sq, one_mul]; exact hm0.le
  have h3 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (sign_mv0 h0' s _).2 h2
  refine Prod.ext ?_ rfl
  show |(incident c s.sign).realInv ((incident c s.sign).side.sign * m.1)| = reO s Θ.symm m.1
  rw [h1.side, e, reO_apply, ← abs_side h3]
  congr 1
  unfold Pocket.realInv
  have h4 : (incident c s.sign).chart (realPt (Θ.symm (s.sign * m.1))) = realPt (s.sign * m.1) := by
    rw [hΘ _ h3, Θ.apply_symm_apply]
  rw [← h4, N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
  rfl

theorem mov_mvU_comp {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {u : Wall} {v : ℕ → Wall} (h : Mov u v) :
    Mov (mvU T u) fun n => mvU T (v n) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨mvU_valid h0 h1, ?_, fun i => ?_⟩
  · filter_upwards [h2] with n hn
    refine ⟨mvU_valid h0 hn.1, hn.2.1, ?_⟩
    have := hn.2.2
    simp only [mvU, mvM, List.map_map] at this ⊢
    exact this
  · have key : ∀ l : List (ℝ × ℝ), ((mvM T l).getD i (0, 0)).1 = T (l.getD i (0, 0)).1 := by
      intro l
      unfold mvM
      rcases lt_or_ge i l.length with hi | hi
      · simp [List.getD_eq_getElem?_getD, hi]
      · simp [List.getD_eq_getElem?_getD, hi, h0]
    show Tendsto (fun n => ((mvM T (v n).steps).getD i (0, 0)).1) atTop
      (𝓝 ((mvM T u.steps).getD i (0, 0)).1)
    simp only [key]
    exact (T.continuous.tendsto _).comp (h3 i)

/-! ### The double pass -/

variable {k : ℝ} {s : Side} {u : Wall}

/-- The part of node 7.3 that is used: the two passes end with chords, and their fields are fresh. -/
structure Base (k : ℝ) (s : Side) (u : Wall) : Prop where
  valid : u.valid
  smp : Sampler sampleStage
  prob : IsProbabilityMeasure ((passWord k s u).field k)
  good : ∀ᵐ h ∂(passWord k s u).field k, ((upPass k s u h).terminates ∧
    halfChord (upPass k s u h).arc ∧ (upPass k s u h).arc.Simple ∧ Disjoint (upPass k s u h).arc.trace s.opp.physicalRay) ∧
    (upPass k s u h).down.terminates ∧ halfChord (upPass k s u h).down.arc
  up : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u)
  dn : Pass.fresh ((passWord k s u).field k) k (fun h => (upPass k s u h).endHistory)
    (fun h => (upPass k s u h).down)

theorem base_of (H : H73) (hk : ordinary k) (hu : u.valid) : Base k s u := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := H k s u hk hu
  exact ⟨hu, h1, h2, h3.mono fun h hh => ⟨⟨hh.1.1, hh.1.2.1, hh.1.2.2.1, hh.1.2.2.2.1⟩, hh.2.1.1,
    hh.2.1.2.1⟩, h4, h5⟩

/-- Almost surely the arcs stay in the closed half-plane, and the second arc is read measurably. -/
theorem down_facts (H : Base k s u) :
    ∀ᵐ h ∂(passWord k s u).field k, (bothPasses k s u h).1.trace ⊆ closure half ∧
      (bothPasses k s u h).2.trace ⊆ closure half ∧
      (bothPasses k s u h).2 = imgB (N3_2.wallChart s.opp (upPass k s u h).arc,
        (upPass k s u h).down.arc.map exchange) := by
  filter_upwards [H.good] with h hh
  obtain ⟨⟨-, h4, h5, h6⟩, -, h7⟩ := hh
  obtain ⟨hsp, h8'⟩ := side1_incident (s := s) ⟨h4.1, h4.2.2, h6⟩ h5 h4.2.1
  have h8 := h8'.emb
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have h9 : ContinuousOn ((upPass k s u h).retained.chart ∘ exchange) (closure half) :=
    h8.cont.comp hex N17_2Raw.mapsTo_exchange
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h10 : ((upPass k s u h).down.arc.map exchange).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts h7.2.2 hex).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact N17_2Raw.mapsTo_exchange (h7.2.2 hp)
  refine ⟨h4.2.2, ?_, ?_⟩
  · show ((upPass k s u h).down.arc.map _).trace ⊆ _
    rw [(N7_3Fin.map_facts h7.2.2 h9).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact h8.maps (N17_2Raw.mapsTo_exchange (h7.2.2 hp))
  · unfold imgB
    rw [ite_eq_left h10, N17_2Chart.map_congr h10 (N3_2.wallChart_and_fit hsp).1,
      N17_2Chart.map_map hK hK h7.2.2 hex N17_2Raw.mapsTo_exchange h8.cont]
    rfl

theorem dbl_of (H : Base k s u) : Dbl k s u := by
  obtain ⟨hu, h1, h2, h3, h4, h5⟩ := id H
  refine ⟨hu, h1, h2, h3.mono fun h hh => ⟨hh.1.1, hh.2.1⟩, h4, h5, ?_⟩
  have a1 : AEMeasurable (fun h => (upPass k s u h).arc) ((passWord k s u).field k) :=
    measurable_arcH.comp_aemeasurable (measurable_fst.comp_aemeasurable
      (measurable_snd.comp_aemeasurable h4.2.1))
  have a2 : AEMeasurable (fun h => (upPass k s u h).down.arc) ((passWord k s u).field k) :=
    measurable_arcH.comp_aemeasurable (measurable_fst.comp_aemeasurable
      (measurable_snd.comp_aemeasurable h5.2.1))
  have a3 : AEMeasurable (fun h => imgB (N3_2.wallChart s.opp (upPass k s u h).arc,
      (upPass k s u h).down.arc.map exchange)) ((passWord k s u).field k) :=
    measurable_imgB.comp_aemeasurable (((N3_2.measurable_wallChart _).comp_aemeasurable a1).prodMk
      ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.comp_aemeasurable a2))
  refine a1.prodMk (a3.congr ?_)
  filter_upwards [down_facts H] with h hh using hh.2.2.symm

end IGBlueprint.Lib.N8_1Fin
