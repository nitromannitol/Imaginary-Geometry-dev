import IGBlueprint.Lib.N78_MugCod
import IGBlueprint.Lib.N78_MucAsm
import IGBlueprint.Lib.N78_TrlFinObs

/-!
# Node 78.1: the entrance of the last chamber, on codes

`Ent s w q`: a chamber of the held path `w.2` reaches the outer edge, and its entrance is over `q`. **`ent_ana`**: this is a projection of a Borel set.
`region_meas`: that the region of the observation lies in the unit disk is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mwe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk lk_ex Rd rd_ex Ze ze_ex read_ana Lgp lgp_std lgp_ev lk_meas ln_lin ln_fam zz)
open IGBlueprint.Lib.N78_Mug (lpt lpt_meas)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {I : AnnularCut} {A : Curve} {s : Bool} {Ω : Type} [MeasurableSpace Ω]

/-- A chamber reaches the outer edge, and its entrance is over `q`. -/
def Ent (s : Bool) (I : AnnularCut) (A : Curve) (q : Sph) : Prop :=
  ∃ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty ∧ I.logPoint (value D.enter) = q

theorem lpt_edge {L : Lgp} (hL : Rd I L) (hm : 0 < I.modulus) {v : ℂ} (hv : v.re ∈ Icc 0 I.modulus) : lpt L I.modulus v = I.logPoint v := by
  have h1 : v.re / I.modulus ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hm.le, (div_le_one hm).2 hv.2⟩
  unfold lpt
  rw [hL]
  congr 1
  unfold zz
  rw [projIcc_of_mem _ h1]
  refine Complex.ext ?_ ?_
  · simp [div_mul_cancel₀ _ hm.ne']
  · simp

/-- The entrance is in the closed strip. -/
theorem enter_strip {A' : Curve} (hI : I.marked) (o : I.ordered (if s then (A, A') else (A', A))) {D : Chamber} (hD : D ∈ I.disks A s) :
    (value D.enter).re ∈ Icc 0 I.modulus := by
  have h1 := (N79_1Rul.Nea.ends_closure hD.2.1).1
  have h2 : D.enter ≠ pole := fun e => far_pole hI o hD (e ▸ h1)
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h2
  have h3 : D.U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
    obtain ⟨z0, -, hU⟩ := hD.1
    rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h4 : pt v ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
    have := closure_mono h3 h1; rwa [← hv] at this
  have h5 : v ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := N79_1RulHld.pt_emb.isInducing.closure_eq_preimage_closure_image _ ▸ h4
  have h6 : v.re ∈ Icc 0 I.modulus :=
    closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 I.modulus}) (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage Complex.continuous_re) h5
  rw [← hv]; exact h6

abbrev Cde1 := (Lgp × IGBlueprint.Piece.PhiC) × ((Pth × (ℝ × ℝ)) × Maps)

/-- The clauses on codes. -/
def EntB (s : Bool) (I : AnnularCut) (A : Curve) (q : Sph) (c : Cde1) : Prop :=
  let m := I.modulus; let β := c.2.1.1; let b := bk s I A c.2.1.2.1 c.2.1.2.2; let f := c.2.2
  (Lk β A ∧ (s = false → Bas I β c.2.1.2.1 c.2.1.2.2)) ∧ Chb m b.1 b.2 (g1 s β) (g2 s β) f ∧ (f o1 ≠ pole ∧ (value (f o1)).re = m) ∧
    lpt c.1.1 m (value (f o0)) = q

theorem entB_iff (hI : I.marked) (o : HeldPath I A s) (q : Sph) :
    (∃ c : Cde1, (Rd I c.1.1 ∧ Ze I c.1.2) ∧ EntB s I A q c) ↔ Ent s I A q := by
  have o0' := o
  obtain ⟨A', o⟩ := o
  have hm := hI.2.2.2.1
  constructor
  · rintro ⟨⟨⟨L, ζ⟩, ⟨β, u, v⟩, f⟩, ⟨hL, -⟩, ⟨hβ, hb⟩, h1, h2, h3⟩
    have hf : Cht I A s f := (chb_iff (pieces_code hI hβ o0' hb) (ln_lin _ _) (ln_lin _ _) (gap_code (I := I) hβ s) f).2 h1
    refine ⟨ch f, hf.1, ?_, ?_⟩
    · rw [← not_disjoint_iff_nonempty_inter]
      exact fun k => (off_iff hI o hf.1).1 k (edge_mem.2 h2)
    · exact (lpt_edge hL hm (enter_strip hI o hf.1)).symm.trans h3
  · rintro ⟨D, hD, h1, h2⟩
    obtain ⟨β, hβ⟩ : ∃ β, Lk β A := by
      have hnp := Root782.ordered_no_pole _ _ o
      cases s
      · exact lk_ex (o.1 true).1 hnp.2
      · exact lk_ex (o.1 false).1 hnp.1
    have hbas : s = false → Bas I β (I.nearestBase A .right) (I.nearestBase A .left) := fun hs => by
      subst hs
      exact (bas_iff hI.2.2.2.2.2.2.1 hβ (o.1 true).2.1).2 ⟨rfl, rfl⟩
    obtain ⟨L, hL⟩ := rd_ex hI
    obtain ⟨Z, hZ⟩ := ze_ex hI
    obtain ⟨f, rfl, -, hf⟩ := cht_ex hD
    refine ⟨((L, Z), (β, _, _), f), ⟨hL, hZ⟩, ⟨hβ, hbas⟩,
      (chb_iff (pieces_code hI hβ o0' hbas) (ln_lin _ _) (ln_lin _ _) (gap_code (I := I) hβ s) f).1 hf, edge_mem.1 ?_, ?_⟩
    · by_contra k
      exact not_disjoint_iff_nonempty_inter.2 h1 ((off_iff hI o hD).2 k)
    · exact (lpt_edge hL hm (enter_strip hI o hD)).trans h2

theorem entB_meas (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {q : Ω → Sph} (hq : Measurable q)
    {c : Ω → Cde1} (hc : Measurable c) : Measurable fun ω => EntB s (I ω) (A ω) (q ω) (c ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hβ : Measurable fun ω => (c ω).2.1.1 := hc.snd.fst.fst
  have hf : Measurable fun ω => (c ω).2.2 := hc.snd.snd
  have hb := bk_meas s hI hA hc.snd.fst.snd.fst hc.snd.fst.snd.snd
  have a1 := P (lk_meas hβ hA)
  have a2 := P (bas_meas hI hβ hc.snd.fst.snd.fst hc.snd.fst.snd.snd)
  have a3 := P (chb_meas hm hb.fst hb.snd (ln_fam hβ (if s then 0 else -1)) (ln_fam hβ (if s then 1 else 0)) hf)
  have a4 := P (edge_meas hm (at_m hf o1))
  have a5 := P (measurableSet_eq_fun (lpt_meas hc.fst.fst hm (value_meas.comp (at_m hf o0))) hq)
  exact (a1.and (.imp measurable_const a2)).and (a3.and (a4.and a5))

/-- **The entrance of the last chamber has an analytic graph.** -/
theorem ent_ana (s : Bool) : Ana fun z : (AnnularCut × Curve) × Sph => (z.1.1.marked ∧ HeldPath z.1.1 z.1.2 s) ∧ Ent s z.1.1 z.1.2 z.2 := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := lgp_std
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have h1 : Ana fun w : ((AnnularCut × Curve) × Sph) × Cde1 => w.1.1.1.marked ∧ Rd w.1.1.1 w.2.1.1 ∧ Ze w.1.1.1 w.2.1.2 :=
    (read_ana N78_Muc.marked_an).comp (f := fun w : ((AnnularCut × Curve) × Sph) × Cde1 => (w.1.1.1, w.2.1.1, w.2.1.2)) (by fun_prop)
  have h2 := (held_ana s).comp (f := fun w : ((AnnularCut × Curve) × Sph) × Cde1 => w.1.1) (by fun_prop)
  have h3 : Ana fun w : ((AnnularCut × Curve) × Sph) × Cde1 => EntB s w.1.1.1 w.1.1.2 w.1.2 w.2 :=
    .of_meas (entB_meas s (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine (h1.and (h2.and h3)).ex.congr fun z => ?_
  constructor
  · rintro ⟨c, ⟨a, b⟩, ⟨-, d⟩, e⟩
    exact ⟨⟨a, d⟩, (entB_iff a d _).1 ⟨c, b, e⟩⟩
  · rintro ⟨⟨a, d⟩, e⟩
    obtain ⟨c, b, e⟩ := (entB_iff a d _).2 e
    exact ⟨c, ⟨a, b⟩, ⟨a.2.2.2.1, d⟩, e⟩

/-! ### The region in the disk -/

theorem region_iff (M : OuterObservation) : M.region ⊆ pt '' ball 0 1 ↔ ∀ n, 1 < ‖TopologicalSpace.denseSeq ℂ n‖ → pt (TopologicalSpace.denseSeq ℂ n) ∉ M.region := by
  have ho : IsOpen M.region := (E3.isOpen_off _ _).connectedComponentIn
  constructor
  · rintro h n hn hr
    obtain ⟨z, hz, e⟩ := h hr
    rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hz
    exact lt_asymm hn hz
  · intro h p hp
    by_contra hn
    have key : ({p : Sph | ∃ z : ℂ, 1 < ‖z‖ ∧ pt z = p} ∩ M.region).Nonempty := by
      have h1 : p ∈ closure {p : Sph | ∃ z : ℂ, 1 < ‖z‖ ∧ pt z = p} := by
        have h2 : closure {z : ℂ | 1 < ‖z‖} = {z : ℂ | 1 ≤ ‖z‖} := by
          have := closure_compl (s := closedBall (0 : ℂ) 1)
          rw [interior_closedBall _ one_ne_zero] at this
          convert this using 2 <;> ext z <;> simp
        induction p using OnePoint.rec with
        | infty =>
          have h3 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
            rw [Metric.cobounded_eq_cocompact]; exact OnePoint.tendsto_coe_infty.mono_left (by rw [Filter.coclosedCompact_eq_cocompact])
          refine mem_closure_of_tendsto h3 ?_
          filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with z hz
          exact ⟨z, hz, rfl⟩
        | coe z =>
          have h3 : z ∈ closure {z : ℂ | 1 < ‖z‖} := by
            rw [h2]
            by_contra k
            exact hn ⟨z, mem_ball_zero_iff.2 (not_le.1 k), rfl⟩
          have := image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨z, h3, rfl⟩
          exact this
      obtain ⟨q, a, b⟩ := mem_closure_iff.1 h1 _ ho hp
      exact ⟨q, b, a⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hr⟩ := key
    obtain ⟨n, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
      ((isOpen_lt continuous_const continuous_norm).inter (ho.preimage OnePoint.continuous_coe)) ⟨z, hz, hr⟩
    exact h n h1 h2

theorem region_meas : MeasurableSet {M : OuterObservation | M.region ⊆ pt '' ball 0 1} := by
  have h0 : Measurable fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) := comap_measurable _
  have h1 : Measurable fun M : OuterObservation => M.paths := h0.fst
  have h2 : ∀ q : Sph, MeasurableSet {M : OuterObservation | q ∈ M.region} := fun q =>
    (measurable_id.prodMk measurable_const) (E3.meas_memComp h1.fst h1.snd (pt 0))
  have e : {M : OuterObservation | M.region ⊆ pt '' ball 0 1} =
      {M | ∀ n, 1 < ‖TopologicalSpace.denseSeq ℂ n‖ → pt (TopologicalSpace.denseSeq ℂ n) ∉ M.region} := ext fun M => region_iff M
  rw [e]
  exact measurableSet_setOfPred.2 (.forall fun n => .imp measurable_const (measurableSet_setOfPred.1 (h2 _)).not)

end IGBlueprint.Lib.N78_Mwe
